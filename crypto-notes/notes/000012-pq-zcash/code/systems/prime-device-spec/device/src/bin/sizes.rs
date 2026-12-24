//! Bytes, caps, dates and the device's memory.
use prime_device::account::*;
use prime_device::device::Reply;
use prime_device::host::*;
use prime_device::kem::Kem;
use prime_device::memo::{self, EPOCH};
use prime_device::scheme::HashSigner;
use prime_device::screen::*;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::notes::Note;
use prime_ledger::params::{BLOCK_BYTES, DEEP};
use prime_ledger::wire::{block_bytes, body_bytes, record_bytes, tx_bytes};
use prime_ledger::word::{int, ELAST, ZERO};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Arc;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        PEAK.fetch_max(LIVE.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        System.alloc(l)
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size(), Relaxed);
        System.dealloc(p, l)
    }
}

#[global_allocator]
static HEAP: Counting = Counting;

/// A panel that keeps no screen. It starts the count at the heading, after the account test, and ends it at consent.
#[derive(Default)]
struct Meter {
    base: usize,
    peak: usize,
    lines: usize,
}

impl Panel for Meter {
    fn show(&mut self, item: Shown) {
        self.lines += matches!(item, Shown::Line(_)) as usize;
        if matches!(item, Shown::Heading { .. }) {
            self.base = LIVE.load(Relaxed);
            PEAK.store(self.base, Relaxed);
        }
    }

    fn consent(&mut self) -> bool {
        self.peak = PEAK.load(Relaxed) - self.base;
        false
    }
}

fn note(export: &Export, v: u64, i: u64) -> Owned {
    let index = change_index(&int(i));
    Owned { note: Note { pk: export.account.keys(&index).pk, v, rcm: int(i), psi: ZERO }, index }
}

/// The reference payment in each ML-KEM set, approved and mined, and the longest memo that fits a block.
fn payments() {
    for kem in Kem::ALL {
        let fw = firmware(vec![Arc::new(HashSigner::full())], version(1, kem, 10, false));
        let alice = Person::new(&fw, 1, CHECKED);
        let a = alice.export().unwrap();
        let (mut net, coins) = funded(&fw, &a, 2);
        let mut wallet = Wallet::new(&fw, vec![a.clone()], 0, 1);
        for coin in coins {
            pay(&mut net, &alice, &mut wallet, Order { coins: vec![coin], ..Default::default() }).unwrap();
        }
        wallet.sync(&net).unwrap();
        let address = wallet.issue(0, 1).1;
        let pays = vec![Pay { address: address.clone(), v: 150_000_000, text: vec![] }];
        let mut plan = wallet.plan(&net, 0, Order { pays, ..Default::default() }).unwrap().seal();
        let request = Cable::approval(None, &plan.request(0, 0, false, false)).request_len();
        alice.sign(&mut plan).unwrap();
        let tx = plan.prove(&net, None).unwrap();
        net.mine(&int(1), &[tx.clone()]).unwrap();
        let (v, body) = (fw.branches[0].memo, body_bytes(tx.bundle.as_ref()).len());
        print!(
            "{}: address {} (encoded {}), entry {}, ",
            kem.name(),
            address.body.len(),
            address.encode(NETWORK).len(),
            v.entry_len(16)
        );
        print!(
            "memo {}, payment {body}, action with entry {}, request {request}, ",
            tx.body().unwrap().effects.memo.len(),
            96 + v.entry_len(16)
        );
        let fits = |c: &usize| {
            let mut big = tx.clone();
            let b = &mut big.bundle.as_mut().unwrap().body;
            (b.effects.rks, b.pairs, b.effects.memo) =
                (vec![ZERO; c + 5], vec![[ZERO; 2]; c + 5], vec![0; v.memo_len(*c, 16)]);
            block_bytes(&[net.validator.coinbase(int(1), &[]), big]).len() <= BLOCK_BYTES
        };
        let most = (1000..2000).take_while(fits).last().unwrap();
        println!("most entries in a block {most} ({} actions)", most + 5);
    }
}

fn replies() {
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (net, coins) = funded(&fw, &a, 1);
    let order = Order { coins, ..Default::default() };
    let mut plan = Draft::checked(NETWORK, &fw.branches[0], &a, &order, (net.tip(), 10), [0; 16]).unwrap().seal();
    let (replies, calls) = prime_signer::count_calls(|| alice.approve(&plan.request(0, 0, false, false)).unwrap().1);
    let len = |r: &Reply| match r {
        Reply::Signature(s) | Reply::Coin { signature: s, .. } => s.len(),
        _ => 0,
    };
    println!(
        "shielding a coin: signatures {} + {} = {}",
        len(&replies[0]),
        len(&replies[1]),
        len(&replies[0]) + len(&replies[1])
    );
    plan.take(0, 0, &a.coin_key, replies);
    let tx = plan.prove(&net, None).unwrap();
    println!(
        "its record {}, its transaction without the proof {}",
        record_bytes(&tx.inputs[0]).len(),
        tx_bytes(&plan.tx).len()
    );
    println!("hash calls of the shielded signer in this approval: {calls}");
}

fn caps() {
    let fw = standard();
    let a = Person::new(&fw, 1, CHECKED).export().unwrap();
    let v = fw.branches[0].memo;
    let pay = Pay { address: a.account.address(v.keys, &[0; 16]), v: SMALL, text: vec![] };
    let spends: Vec<_> = (0..MAX_INPUTS as u64).map(|i| note(&a, 1, i)).collect();
    let mut order = Order { spends, pays: vec![pay.clone()], text_len: 512, ..Default::default() };
    print!("fee units for 50 notes, one payee and 512 bytes of text: {}", order.units(&v));
    order.coins.push(CoinIn::own(&a, 0, ZERO, 1, ZERO));
    println!(", with a coin {}", order.units(&v));
    let units =
        |p: usize| Order { spends: vec![note(&a, 1, 0)], pays: vec![pay.clone(); p], ..Default::default() }.units(&v);
    let most = (1..).take_while(|p| units(*p) <= CAP[0]).last().unwrap();
    println!("payees of one note under the cap: {most}, or {} base units in small outputs", most as u64 * SMALL);
    let most = |coin| (1..).take_while(|n| memo::count(*n, coin) <= memo::MAX_ENTRIES).last().unwrap();
    println!("most actions under M1: {}, with a coin {}", most(false), most(true));
}

fn dates() {
    let days = |blocks: u64| blocks as f64 * 75.0 / 86400.0;
    let end = ((ELAST + 1) * EPOCH - 1 - memo::LIFE) as u32;
    let tips = || (0..3 * EPOCH as u32).chain(end - 3 * EPOCH as u32..=end);
    for folded in [false, true] {
        let v = version(1, Kem::MlKem768, 10, folded);
        let differs = |hold, t: u32| host_emax(t, hold, !folded as u64) != v.emax(t + 40);
        let (equal, raised) = (tips().filter(|t| differs(10, *t)), (4096..8192).filter(|t| differs(20, *t)));
        print!("folded {folded}: rule 12 and M2 differ at {} tips of the first and last three epochs, ", equal.count());
        println!("and at {} tips of an epoch if the host takes a hold of 20", raised.count());
    }
    let longest =
        |lag: u64, j: u64| (EPOCH..2 * EPOCH).map(|t| (host_emax(t as u32, lag, j) + 2) * EPOCH - 1 - t).max().unwrap();
    println!("wait of limit R: {} blocks", memo::LIFE + DEEP as u64);
    println!(
        "farthest last height with no expiry: {:.1} days at j = 1, {:.1} at j = 2 and a lag of 99",
        days(longest(10, 1)),
        days(longest(99, 2))
    );
}

fn memory() {
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let keys = fw.branches[0].memo.keys;
    println!("payees, coins, replayed, bytes of the request, lines, peak heap between heading and consent");
    for (payees, coins, replay) in
        [(1, 0, false), (10, 0, false), (1468, 0, false), (1, 128, false), (1, 128, true), (1, 10_000, true)]
    {
        let pay = |i: u128| Pay { address: a.account.address(keys, &(i % 8).to_le_bytes()), v: 1, text: vec![] };
        let order = Order {
            spends: vec![note(&a, 1 << 40, 0)],
            coins: (0..coins).map(|i| CoinIn::own(&a, 0, int(i), 1, int(i))).collect(),
            pays: (0..payees).map(pay).collect(),
            ..Default::default()
        };
        let plan = Draft::checked(NETWORK, &fw.branches[0], &a, &order, (200, 10), [0; 16]).unwrap().seal();
        let (mut cable, mut meter) = (Cable::approval(None, &plan.request(0, 0, replay, false)), Meter::default());
        assert_eq!(alice.device.approve(&alice.entered, &mut cable, &mut meter).unwrap_err().0, "V4.consent");
        println!("{payees} {coins} {replay} {} {} {}", cable.request_len(), meter.lines, meter.peak);
    }
}

fn main() {
    payments();
    replies();
    caps();
    dates();
    memory();
}

//! Benchmark rows: bytes, rounds and processor time of key generation, pools, blocks and lists, each signature checked
//! by stock verifiers. Bytes hold whole blocks and pools. Among three, up to 23 of a pool's kits stay unused. The row
//! store-pool gives the most memory that pools and free attempts took at a party.
//! cargo bench -p ogive --bench rows [-- quick | T-of-N ...]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

#[path = "../tests/common/held.rs"]
mod held;

use common::keys::keygen;
use common::{KEPT, Run};
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench, stock};
use held::held;
use ogive::{Form, Keeper, Pieces, Plan};

/// The most attempts of a block. Blocks of 64 send under 1% less and take nearly twice the memory.
const BLOCK: usize = 24;
/// The attempts of a pool of two pairs, and the size of a pool for one signature.
const PAIRS: u16 = 4096;
const SMALL: u16 = 16;

/// The form, the row, T, N, and the places of a list, of its first stage and of later ones, and its slots.
const CASES: [(Form, u8, usize, usize, [usize; 4]); 20] = [
    (Form::Three, 1, 2, 3, [24, 8, 4, 0]),
    (Form::Three, 4, 2, 3, [16, 5, 2, 0]),
    (Form::Three, 7, 2, 3, [24, 8, 4, 0]),
    (Form::Three, 10, 2, 3, [16, 5, 2, 0]),
    (Form::Three, 2, 3, 4, [24, 8, 8, 0]),
    (Form::Three, 5, 3, 4, [16, 6, 2, 0]),
    (Form::Three, 8, 3, 4, [24, 8, 7, 0]),
    (Form::Three, 11, 3, 4, [16, 5, 4, 0]),
    (Form::Three, 3, 3, 5, [24, 9, 7, 0]),
    (Form::Three, 6, 3, 5, [16, 6, 3, 0]),
    (Form::Three, 9, 3, 5, [24, 9, 6, 0]),
    (Form::Three, 12, 3, 5, [16, 6, 3, 0]),
    (Form::Pairs, 13, 3, 4, [16, 10, 2, 0]),
    (Form::Pairs, 14, 3, 4, [12, 4, 2, 0]),
    (Form::Pairs, 15, 3, 4, [16, 7, 2, 0]),
    (Form::Pairs, 16, 3, 4, [12, 4, 2, 0]),
    (Form::Slots, 13, 3, 4, [7, 1, 1, 4]),
    (Form::Slots, 14, 3, 4, [5, 1, 1, 3]),
    (Form::Slots, 15, 3, 4, [7, 1, 1, 4]),
    (Form::Slots, 16, 3, 4, [5, 1, 1, 3]),
];

/// What a run notes beside the meter: the rounds and the number of pools and of blocks, the signatures, the waits for
/// more stock, and the most bytes that a party held in pools and free attempts.
#[derive(Default)]
struct Notes {
    pools: (f64, u64),
    blocks: (f64, u64),
    signed: u64,
    waits: u64,
    held: usize,
}
/// A run with its meter and notes.
struct Bench {
    meter: Meter,
    run: Run,
    notes: Notes,
    three: bool,
    kits: u16,
}
impl Bench {
    fn new(form: Form, row: u8, t: usize, n: usize, kits: u16, seeds: Seeds) -> Bench {
        let (three, mut meter) = (form == Form::Three, Meter::new(n));
        let (team, set) = if three { (0, 7) } else { (3, 15) };
        let w = keygen(&mut meter, form, row, t as u8, n, team, seeds).unwrap();
        let run = Run::new(&mut meter, w, set, seeds).unwrap();
        Bench { meter, run, notes: Notes::default(), three, kits }
    }
    fn rounds(&self) -> f64 {
        (self.meter.of(Phase::Offline).rounds + self.meter.of(Phase::Online).rounds) as f64
    }
    fn pool(&mut self, attempts: u16) {
        let before = self.rounds();
        self.run.pool(&mut self.meter, attempts, self.kits).unwrap();
        self.notes.pools = (self.notes.pools.0 + self.rounds() - before, self.notes.pools.1 + 1);
    }
    fn stock(&mut self, size: usize) {
        let before = self.rounds();
        self.run.stock(&mut self.meter, size).unwrap();
        self.notes.blocks = (self.notes.blocks.0 + self.rounds() - before, self.notes.blocks.1 + 1);
        let (pools, kits) = (self.run.pools.len().min(KEPT), if self.three { self.kits } else { 0 });
        let free = self.run.ks.iter().map(Keeper::free).max().unwrap();
        self.notes.held = self.notes.held.max(held(self.three, pools, pools * usize::from(kits), free));
    }
    fn sign(&mut self, plan: Plan, msg: &[u8]) -> Option<Vec<u8>> {
        let sig = self.run.sign(&mut self.meter, plan, b"", msg).unwrap();
        self.notes.signed += u64::from(sig.is_some());
        sig
    }
    /// What a waiting message needs: a pool if the newest one has no kit or, with none free, no attempt left, and a
    /// block of up to size attempts if none is free. All of it counts as online.
    fn refill(&mut self, pool: u16, size: usize) -> (usize, usize) {
        self.run.waits = true;
        self.notes.waits += 1;
        let ((attempts, kits), empty) = (self.run.left(), self.run.c.free() == 0);
        let spent = (self.three && kits == 0) || (empty && attempts == 0);
        if spent {
            self.pool(pool);
        }
        let size = if empty { size.min(self.run.left().0) } else { 0 };
        if empty {
            self.stock(size);
        }
        (usize::from(spent), size)
    }
    /// Signs count messages or, among three signers, runs until count pools are short of kits. A block is made ahead
    /// when fewer attempts are free than one list has places, or two lists with slots, since these fail more often. It
    /// is smaller near the end, at the rate seen so far. A message whose stock runs out waits for more, and stays
    /// unsigned only if the kits of the last pool are used up.
    fn signs(&mut self, plan: Plan, count: usize) -> (Vec<u8>, Vec<u8>) {
        let (three, kits) = (self.three, self.kits);
        let (mut made, mut pools, mut last) = (0, 1, None);
        let pool = if three { kits } else { PAIRS };
        self.pool(pool);
        for m in 0.. {
            let short = three && self.run.left().1 < plan.first + 2 * plan.later;
            if (short && pools == count) || (!three && m == count) {
                break;
            }
            if short {
                self.pool(kits);
                pools += 1;
            }
            let free = self.run.c.free();
            if free < plan.places * if plan.slots > 0 { 2 } else { 1 } {
                let kits_left = usize::from(kits) * (count - pools) + self.run.left().1;
                let (done, left) =
                    if three { (usize::from(kits) * count - kits_left, kits_left) } else { (m, count - m) };
                let need = if m < 8 { BLOCK } else { (made - free) * left / done };
                let size = need.saturating_sub(free).clamp(4, BLOCK).min(self.run.left().0);
                if size > 0 && (need > free || free < plan.first + plan.later) {
                    self.stock(size);
                    made += size;
                }
            }
            let msg = format!("message {m}").into_bytes();
            let mut sig = self.sign(plan, &msg);
            while sig.is_none() && (!three || self.run.left().1 > 0 || pools < count) {
                let more = self.refill(pool, plan.places);
                (pools, made) = (pools + more.0, made + more.1);
                sig = self.sign(plan, &msg);
            }
            self.run.waits = false;
            last = sig.map(|sig| (msg, sig)).or(last);
        }
        last.unwrap()
    }
    /// One signature on small pools and blocks of size attempts. The first pool and block are made ahead.
    fn signs_once(mut self, plan: Plan, size: usize) -> Bench {
        self.pool(SMALL);
        self.stock(size);
        while self.sign(plan, b"message").is_none() {
            self.refill(SMALL, size);
        }
        self
    }
}

/// The rows of the harness, with the rounds of a pool and of a block apart. A list with slots can be spent before all
/// its places are tested, so this form has no row accept.
fn report(setting: &Setting, form: Form, runs: Vec<Bench>) {
    let each = |of: fn(&Bench) -> (f64, u64)| runs.iter().map(of).collect::<Vec<_>>();
    let own = [
        ("rounds-pool", "count", each(|x| x.notes.pools)),
        ("rounds-offline", "count", each(|x| x.notes.blocks)),
        ("attempts-used", "count", each(|x| (x.run.spent as f64, x.notes.signed))),
        ("waits", "count", each(|x| (x.notes.waits as f64, x.notes.signed))),
        ("store-pool", "B", each(|x| (x.notes.held as f64, 1))),
    ];
    let meters: Vec<_> = runs.into_iter().map(|x| x.meter).collect();
    let shown = |r: &&Row| r.what != "rounds-offline" && (r.what != "accept" || form != Form::Slots);
    bench::rows("ogive", setting, &meters).iter().filter(shown).for_each(Row::print);
    for (what, unit, values) in own {
        Row::mean("ogive", setting, what, unit, &values).print();
    }
}

fn main() {
    let quick = bench::quick();
    for (form, row, t, n, [places, first, later, slots]) in CASES {
        if bench::cells(&[(t, n)]).is_empty() || (quick && row != 1) {
            continue;
        }
        let r = ogive::Row::find(row).unwrap();
        let words = ["three signers", "two pairs", "two pairs with slots"];
        let mut setting = Setting::new(t, n, 1).with_text("form", words[form as usize]);
        if r.pieces() == Pieces::Gaussian {
            setting = setting.with_text("pieces", "Gaussian");
        }
        if r.on_grid() {
            setting = setting.with_text("images", "grid");
        }
        let (repeats, kits, count) =
            if quick { (1, 64, 1) } else { (3, 1024, if form == Form::Three { 2 } else { 300 }) };
        let (mut runs, mut last) = (Vec::new(), None);
        for repeat in 0..repeats {
            let mut x = Bench::new(form, row, t, n, kits, Seeds::Run(repeat));
            let signed = x.signs(Plan { places, first, later, slots }, count);
            last = Some((x.run.c.group().public_key().to_vec(), signed));
            runs.push(x);
        }
        let size = places.min(first + 2 + slots + 1);
        let small = setting
            .clone()
            .with_text("stock", "for one signature")
            .with("pool", SMALL.into())
            .with("block", size);
        let pool = if form == Form::Three { kits } else { PAIRS };
        let setting = setting.with("pool", pool.into()).with("block", BLOCK);
        report(&setting, form, runs);
        if r.on_grid() {
            let plan = Plan { places, first, later: 2, slots };
            let once = |repeat: u64| {
                Bench::new(form, row, t, n, SMALL, Seeds::Run(100 + repeat)).signs_once(plan, size)
            };
            report(&small, form, (0..50).map(once).collect());
        }
        let (pk, (msg, sig)) = last.unwrap();
        Row::exact("ogive", &setting, "verify-bytes", sig.len(), "B").print();
        Row::time("ogive", &setting, "verify-time", || stock::ml_dsa(&pk, b"", &msg, &sig)).print();
    }
}

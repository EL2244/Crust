//! The lesser attacks on the device rules, with and without the rules that answer them, and the limits of the memo
//! standard and of opaque memos.
use prime_device::account::*;
use prime_device::device::*;
use prime_device::host::*;
use prime_device::kem::Kem;
use prime_device::lies::Scene;
use prime_device::memo::{Coins, EPOCH};
use prime_device::net::{Net, SUBSIDY};
use prime_device::owner::*;
use prime_device::scheme::HashSigner;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::check::{active, without};
use prime_ledger::notes::Note;
use prime_ledger::params::BLOCK_BYTES;
use prime_ledger::proof::BLOCK_PROOF;
use prime_ledger::tx::{Output, Tx};
use prime_ledger::wire::{record_bytes, tx_bytes};
use prime_ledger::word::int;
use std::sync::Arc;

fn both(rule: &'static str, f: impl Fn() -> String) {
    println!("without {rule}: {}\nwith {rule}: {}", without(&[rule], &f), f());
}

fn dust() {
    println!("## credit in dust");
    let fw = standard();
    let (alice, bob) = (Person::new(&fw, 1, CHECKED), Person::new(&fw, 2, CHECKED));
    let (a, b) = (alice.export().unwrap(), bob.export().unwrap());
    let (mut net, coins) = funded(&fw, &a, 2);
    let owner = b.account.owner(b.policy.as_ref().unwrap(), &int(0));
    let order = Order { coins, outputs: vec![Output { owner, value: 50_000 }; 2000], ..Default::default() };
    let mut plan = Draft::transparent(NETWORK, &fw.branches[0], &a, &order, net.tip()).seal();
    alice.sign(&mut plan).unwrap();
    net.mine(&int(1), &[plan.tx.clone()]).unwrap();
    let bare = |outputs| tx_bytes(&Tx { outputs, ..Tx::default() }).len();
    let record = record_bytes(&plan.tx.inputs[0]).len();
    let per_block = (BLOCK_BYTES - BLOCK_PROOF - 64) / (record + 72);
    print!("2,000 coins take {} bytes to pay, ", bare(plan.tx.outputs.clone()) - bare(vec![]));
    println!("and {} bytes of records or {} blocks to spend", 2000 * record, 2000usize.div_ceil(per_block));
    let held = restore_coins(&b, &net, false);
    both("G6.net", || {
        format!("{} coins count for {}", held.len(), held.iter().map(|c| coin_credit(c.record.amount)).sum::<u64>())
    });
    both("G6.net", || format!("10,000 notes of one unit count for {}", 10_000 * note_credit(UNIT)));
}

fn vendors(s: &Scene) {
    println!("## two vendors, two derivations");
    let mut other = s.fw.clone();
    other.suites[CHECKED].name = "prime-1 Checked".into();
    let backup = Person::new(&s.fw, 1, CHECKED).backup;
    for fw in [&s.fw, &other] {
        let p = Person { device: Device::restore(fw.clone(), &backup, noise(2)), ..Person::new(fw, 1, CHECKED) };
        let mut wallet = Wallet::new(fw, vec![p.export().unwrap()], 0, 1);
        wallet.sync(&s.net).unwrap();
        println!(
            "a restore that encodes the suite as {:?} finds {}",
            fw.suites[CHECKED].name,
            wallet.balance(&s.net, 0)
        );
    }
}

fn marked(s: &Scene) {
    println!("## marked change");
    let mut alice = Person::new(&s.fw, 1, CHECKED);
    alice.entered.mark_change = true;
    let owner = s.alice.account.owner(s.alice.policy.as_ref().unwrap(), &marked_index(&s.coins[0].id));
    let outputs = vec![Output { owner, value: 2 * SUBSIDY - 12 * UNIT }];
    let order = Order { coins: s.coins.clone(), outputs, ..Default::default() };
    let draft = Draft::transparent(NETWORK, &s.fw.branches[0], &s.alice, &order, s.net.tip());
    let (mut plan, mut net) = (Draft { marked: 0, ..draft }.seal(), s.net.clone());
    alice.sign(&mut plan).unwrap();
    net.mine(&int(1), &[plan.tx]).unwrap();
    for archive in [false, true] {
        println!(
            "a restore with an archive of bodies {archive}: finds {} coins",
            restore_coins(&s.alice, &net, archive).len()
        );
    }
}

/// Two debts of one amount to one address.
fn twins(s: &Scene, together: bool) -> String {
    let (alice, mut net) = (Person::new(&s.fw, 1, CHECKED), s.net.clone());
    let (mut wallet, mut book) = (Wallet::new(&s.fw, vec![s.alice.clone()], 0, 1), Book::default());
    let debt = Pay { address: s.bob.account.address(s.fw.branches[0].memo.keys, &[1; 16]), v: 1_000_000, text: vec![] };
    let mut settle = |net: &mut Net, book: &mut Book, debts: &[usize]| {
        let order = Order { pays: vec![debt.clone(); debts.len()], ..Default::default() };
        book.note(debts, &pay(net, &alice, &mut wallet, order).unwrap());
        net.wait(100);
    };
    for debts in if together { vec![vec![0, 1]] } else { vec![vec![0], vec![1]] } {
        settle(&mut net, &mut book, &debts);
    }
    if book.may_start_afresh(1, &net) {
        settle(&mut net, &mut book, &[1]);
    }
    let mut bob = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 2);
    bob.sync(&net).unwrap();
    format!("Bob is owed 2000000 and receives {}", bob.balance(&net, 0))
}

/// A branch raises the hold to 20 at epoch 1, and Alice pays near the start of epoch 2.
fn hold() -> String {
    let mut fw = standard();
    let number = if active("V1.update-memo") { 2 } else { 1 };
    let old = fw.branches[0].clone();
    let memo = if number == 2 { version(2, Kem::MlKem768, 20, false) } else { old.memo };
    fw.branches.push(Branch { id: 2, memo, ..old });
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let mut net = Net::new(NETWORK, &[(0, 1, 1, 10), (EPOCH as u32, 2, 1, 20)], fw.schemes.clone());
    let coins = fund(&mut net, &a, 1);
    net.wait(2 * EPOCH as u32 + 15 - net.tip());
    let at = (net.tip(), net.hold(net.tip()) as u64);
    let order = Order { coins, ..Default::default() };
    let mut plan = Draft::checked(NETWORK, &fw.branches[1], &a, &order, at, [1; 16]).unwrap().seal();
    format!("memo version {number}, an honest plan at tip {}: {:?}", at.0, alice.sign(&mut plan).map(|_| "approved"))
}

/// Alice pays 59 outputs of `SMALL` from her single account to the shared one, or to her second single account.
fn small(s: &Scene, shared: bool, restored: &[usize]) -> String {
    let (alice, mut other, mut net) = (Person::new(&s.fw, 1, CHECKED), Person::new(&s.fw, 1, CHECKED), s.net.clone());
    if shared {
        other.join(&s.copy);
    } else {
        other.entered.index = 1;
    }
    let exports = [s.alice.clone(), other.export().unwrap()];
    let mut wallet = Wallet::new(&s.fw, exports.to_vec(), 0, 1);
    let pays = (0..59).map(|_| Pay { address: wallet.issue(1, 1).1, v: SMALL, text: vec![] }).collect();
    pay(&mut net, &alice, &mut wallet, Order { spends: s.notes[..1].into(), pays, ..Default::default() }).unwrap();
    let mut after = Wallet::new(&s.fw, restored.iter().map(|i| exports[*i].clone()).collect(), 0, 1);
    after.sync(&net).unwrap();
    format!("{} uncredited", after.uncredited())
}

fn malicious(s: &Scene) {
    println!("## what a malicious host can still do with checked memos");
    let (alice, branch, tip) = (Person::new(&s.fw, 1, CHECKED), &s.fw.branches[0], s.net.tip());
    let to = Pay { address: s.bob.account.address(branch.memo.keys, &[1; 16]), v: 1_000_000, text: vec![] };
    let plan = |note: usize, v, tip| {
        let order = Order { spends: vec![s.notes[note]], pays: vec![Pay { v, ..to.clone() }], ..Default::default() };
        Draft::checked(NETWORK, branch, &s.alice, &order, (tip, 10), [1; 16]).unwrap()
    };
    let (mut a, mut b) = (plan(0, 1_000_000, tip).seal(), plan(1, 3_000_000, tip).seal());
    let approved = alice.sign(&mut a).is_ok() && alice.sign(&mut b).is_ok();
    let memo = |p: &Plan| p.tx.body().unwrap().effects.memo.clone();
    let xor = |from: usize| (0..7).rev().fold(0u64, |n, i| n << 8 | (memo(&a)[from + i] ^ memo(&b)[from + i]) as u64);
    let equal = memo(&a)[33..33 + 1088] == memo(&b)[33..33 + 1088];
    print!("one z in two plans: approved {approved}; equal ciphertexts {equal}; ");
    println!("the memos show the xor of the changes {} and of the payments {}", xor(20), xor(33 + 1088 + 50));
    let mut far = plan(0, 1_000_000, tip + 1_000_000).seal();
    println!("a distant date: the last height {:?} shows, at tip {tip}", alice.sign(&mut far).unwrap().last());
    let order = Order { spends: s.notes.clone(), ..Default::default() };
    let mut spoiled = Draft::checked(NETWORK, branch, &s.alice, &order, (tip, 10), [2; 16]).unwrap();
    if let Some(DraftBundle { memo: DraftMemo::Checked { entries, .. }, .. }) = &mut spoiled.bundle {
        entries[0].bytes.fill(0);
        entries[0].piece = prime_device::request::Piece::Filler(entries[0].bytes.clone());
    }
    let mut spoiled = spoiled.seal();
    let screens = alice.sign(&mut spoiled).unwrap();
    println!("a filler of zeros: {}", judge(&s.net, &spoiled, &screens, &[]));
    let mut parked = Person::new(&s.fw, 2, CHECKED);
    parked.entered.index = 7;
    let address = parked.export().unwrap().account.address(branch.memo.keys, &[1; 16]);
    let (mut net, mut wallet) = (s.net.clone(), Wallet::new(&s.fw, vec![s.alice.clone()], 0, 1));
    pay(&mut net, &alice, &mut wallet, Order { pays: vec![Pay { address, ..to.clone() }], ..Default::default() })
        .unwrap();
    let mut bob = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 2);
    bob.sync(&net).unwrap();
    println!("a receipt under Bob's account 7: a wallet that scans account 0 finds {}", bob.balance(&net, 0));
}

/// The host withholds an approval, and offers a retry.
fn retries(s: &Scene) {
    println!("## a withheld approval");
    let (alice, branch) = (Person::new(&s.fw, 1, CHECKED), &s.fw.branches[0]);
    let to = Pay { address: s.bob.account.address(branch.memo.keys, &[1; 16]), v: 1_000_000, text: vec![] };
    let approve = |note: usize, z| {
        let order = Order { spends: vec![s.notes[note]], pays: vec![to.clone()], ..Default::default() };
        let mut plan = Draft::checked(NETWORK, branch, &s.alice, &order, (s.net.tip(), 10), z).unwrap().seal();
        (alice.sign(&mut plan).unwrap(), plan)
    };
    let first = approve(0, [1; 16]);
    let mut book = Book::default();
    book.note(&[0], &first.0);
    for note in [0, 1] {
        let (retry, mut net) = (approve(note, [2; 16]), s.net.clone());
        let mut mine = |p: &Plan| p.prove(&net, None).and_then(|tx| net.mine(&int(1), &[tx]));
        let mined = [mine(&retry.1), mine(&first.1)];
        println!(
            "a retry on note {note}: O5 lets it pass {}; if approved, retry and first are {mined:?}",
            book.same_name(0, &retry.0)
        );
    }
    let (mut net, last) = (s.net.clone(), first.0.last().unwrap());
    net.wait(last - net.tip());
    println!("after the last height: {:?}", first.1.prove(&net, None).and_then(|tx| net.mine(&int(1), &[tx])));
    net.wait(99);
    let early = book.may_start_afresh(0, &net);
    net.wait(1);
    println!(
        "R allows a fresh start 99 blocks past the last height {early}, and 100 blocks past it {}",
        book.may_start_afresh(0, &net)
    );
    let far = Order { spends: vec![s.notes[0]], pays: vec![to.clone()], ..Default::default() };
    let mut far = Draft::checked(NETWORK, branch, &s.alice, &far, (s.net.tip() + 4000, 10), [3; 16]).unwrap().seal();
    let (mut book, mut net, other) = (Book::default(), s.net.clone(), approve(0, [4; 16]));
    book.note(&[0], &alice.sign(&mut far).unwrap());
    book.note(&[1], &other.0);
    net.mine(&int(1), &[other.1.prove(&net, None).unwrap()]).unwrap();
    let early = book.may_start_afresh(0, &net);
    net.wait(100);
    println!(
        "another debt spends the named note: R allows a fresh start at once {early}, and 100 blocks later {}",
        book.may_start_afresh(0, &net)
    );
}

fn shapes(s: &Scene) {
    println!("## actions of plans with s notes and p payees (rows s = 1 to 4, columns p = 1 to 6)");
    let to = Pay { address: s.bob.account.address(s.fw.branches[0].memo.keys, &[1; 16]), v: 1, text: vec![] };
    for spends in 1..=4 {
        let order = |p| Order { spends: vec![s.notes[0]; spends], pays: vec![to.clone(); p], ..Default::default() };
        println!("{:?}", (1..=6).map(|p| order(p).shape(&s.fw.branches[0].memo).1).collect::<Vec<_>>());
    }
}

fn escaping(s: &Scene) -> String {
    let branch = &s.fw.branches[0];
    let text = b"\"\nfee number +20000\n\x1b[8m".to_vec();
    let pays = vec![Pay { address: s.bob.account.address(branch.memo.keys, &[1; 16]), v: 1, text }];
    let order = Order { spends: s.notes.clone(), pays, text_len: 32, ..Default::default() };
    let mut plan = Draft::checked(NETWORK, branch, &s.alice, &order, (s.net.tip(), 10), [1; 16]).unwrap().seal();
    let shown = Person::new(&s.fw, 1, CHECKED).sign(&mut plan).unwrap().text();
    format!(
        "{} rows of the screen begin with \"fee number\"",
        shown.lines().filter(|l| l.starts_with("fee number")).count()
    )
}

fn lone_note() {
    println!("## a lone note");
    let fw = firmware(vec![Arc::new(HashSigner::full())], version(1, Kem::MlKem768, 10, false));
    let (alice, b) = (Person::new(&fw, 1, CHECKED), Person::new(&fw, 2, CHECKED).export().unwrap());
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 1);
    let mut bob = Wallet::new(&fw, vec![b], 0, 2);
    let pays = vec![Pay { address: bob.issue(0, 1).1, v: 2 * UNIT - 1, text: vec![] }];
    pay(&mut net, &alice, &mut Wallet::new(&fw, vec![a], 0, 1), Order { coins, pays, ..Default::default() }).unwrap();
    bob.sync(&net).unwrap();
    let spend = bob.plan(&net, 0, Order::default()).map(|_| "planned");
    println!("Bob credits {}, and a plan to spend it: {spend:?}", bob.balance(&net, 0));
}

/// Mallory founded accounts with Alice and with Bob under the label that those two then use again.
fn reused_label(s: &Scene) {
    let [alice, bob, mallory] = [1, 2, 3].map(|p| Person::new(&s.fw, p, CHECKED));
    let label = s.copy.label;
    let seen = [&alice, &bob].map(|p| copy(&label, 2, vec![p.found(&label), mallory.found(&label)]).seats.remove(0));
    let guess = copy(&label, 2, seen.into()).viewing_root(NETWORK, &s.alice.suite, s.alice.alg);
    let mut member = alice;
    member.join(&s.copy);
    println!(
        "## a reused label\nan outsider computes the viewing root: {}",
        guess == member.export().unwrap().account.vr
    );
}

/// With folded change, a reader of Bob's file pays him 1 base unit under a record that understates the cap.
fn planted() {
    let s = Scene::new(true);
    let (scheme, mut net, z) = (&*s.fw.schemes[0], s.net.clone(), [1; 16]);
    let order = Order { coins: vec![s.mallory_coin.clone()], ..Default::default() };
    let mut draft = Draft::checked(NETWORK, &s.fw.branches[0], &s.bob, &order, (net.tip(), 10), z).unwrap();
    let signer = Throwaway::new(scheme, &mut Random::new(1));
    draft.parties = vec![signer.export.clone()];
    let b = draft.bundle.as_mut().unwrap();
    (b.fee.w, b.fee.feemax) = (2 * SMALL, 2 * SMALL);
    if let DraftMemo::Checked { head, .. } = &mut b.memo {
        *head = Coins::new(&s.bob.account, z).head(1, b.fee.w, 0);
    }
    let mut plan = draft.seal();
    signer.sign(scheme, &mut plan, 0);
    prime_ledger::wallet::sign_input(&mut plan.tx, 0, &[(0, &s.mallory_key)]);
    net.mine(&int(1), &[plan.prove(&net, Some(2 * SMALL - 1)).unwrap()]).unwrap();
    net.wait(10);
    let mut bob = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 1);
    bob.sync(&net).unwrap();
    println!("## planted dust, with folded change\nBob credits {}", bob.balance(&net, 0));
}

fn opaque(s: &Scene) {
    println!("## what a malicious host can do with opaque memos");
    let order = Order { spends: s.opaque_notes.clone(), ..Default::default() };
    let mut g = Random::new(1);
    let mut draft = Draft::opaque(NETWORK, &s.fw.branches[0], &s.opaque, &order, s.net.tip(), b"", &mut g).unwrap();
    let b = draft.bundle.as_mut().unwrap();
    let change = b.items.pop().unwrap();
    for _ in 0..100 {
        let note = Note { v: change.note.v / 100, rcm: g.word(), ..change.note };
        b.items.push(Item { note, ..change.clone() });
    }
    let mut plan = draft.seal();
    let screens = Person::new(&s.fw, 1, OPAQUE).sign(&mut plan).unwrap();
    let mut net = s.net.clone();
    net.mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();
    net.wait(10);
    let mut restored = Wallet::new(&s.fw, vec![s.opaque.clone()], 0, 1);
    restored.sync(&net).unwrap();
    println!(
        "change in 100 notes: the screen says {}; a restore finds {}",
        screens.shown[2],
        restored.balance(&net, 0)
    );
}

fn main() {
    let s = Scene::new(false);
    dust();
    vendors(&s);
    marked(&s);
    println!("## twin debts, paid by two transactions");
    both("R.one-transaction", || twins(&s, false));
    println!("## twin debts, paid by one transaction");
    both("R.one-transaction", || twins(&s, true));
    println!("## a raised hold");
    both("V1.update-memo", hold);
    println!("## a text that imitates the screen");
    both("V4.escape", || escaping(&s));
    retries(&s);
    println!("## 59 outputs of 5,000");
    println!("to a second single account: {}", small(&s, false, &[0, 1]));
    println!("to a shared account: {}", small(&s, true, &[0, 1]));
    println!("to a second single account, restored alone: {}", small(&s, false, &[1]));
    lone_note();
    planted();
    shapes(&s);
    malicious(&s);
    opaque(&s);
    reused_label(&s);
}

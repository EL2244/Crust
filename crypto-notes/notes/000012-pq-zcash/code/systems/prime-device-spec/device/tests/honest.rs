//! Honest payments are approved, shown truly, mined and found.
use prime_device::account::*;
use prime_device::host::*;
use prime_device::kem::Kem;
use prime_device::net::SUBSIDY;
use prime_device::scheme::*;
use prime_device::screen::*;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::tx::Output;
use prime_ledger::word::int;
use std::sync::Arc;

fn to(address: &Address, v: u64, text: &str) -> Pay {
    Pay { address: address.clone(), v, text: text.into() }
}

#[test]
fn shield_pay_and_restore_in_every_memo_version() {
    for (kem, folded) in Kem::ALL.into_iter().flat_map(|k| [(k, false), (k, true)]) {
        let fw = firmware(vec![Arc::new(HashSigner::full())], version(1, kem, 10, folded));
        let (alice, bob) = (Person::new(&fw, 1, CHECKED), Person::new(&fw, 2, CHECKED));
        let (a, b) = (alice.export().unwrap(), bob.export().unwrap());
        let (mut net, coins) = funded(&fw, &a, 2);
        let (mut wa, mut wb) = (Wallet::new(&fw, vec![a.clone()], 0, 1), Wallet::new(&fw, vec![b.clone()], 0, 2));
        for coin in coins {
            pay(&mut net, &alice, &mut wa, Order { coins: vec![coin], ..Default::default() }).unwrap();
        }
        wa.sync(&net).unwrap();
        let start = wa.balance(&net, 0);
        assert_eq!(start, 2 * (SUBSIDY - 7 * UNIT));

        let (j, address) = wb.issue(0, 1);
        let fp = address.fingerprint(NETWORK);
        assert!(bob.address(false, &j).unwrap().shown.contains(&Shown::Address { kind: address.kind, fp, j: None }));
        let order = Order { pays: vec![to(&address, 150_000_000, "rent")], ..Default::default() };
        let mut plan = wa.plan(&net, 0, order).unwrap().seal();
        let screens = alice.sign(&mut plan).unwrap();
        assert_eq!(judge(&net, &plan, &screens, &[&b]), "mined, screen true");
        assert_eq!(screens.lines().len(), 1);
        assert_eq!((screens.lines()[0].fp, screens.fee()), (fp, Some(2 * UNIT as i128)));
        assert_eq!(screens.last(), Some(net.tip() + 40));
        let tx = wa.send(&net, plan).unwrap();
        assert!(matches!(wa.retry(&net, 2), Retry::Again(_)));
        net.mine(&[1; 4], &[tx]).unwrap();
        assert_eq!(wa.retry(&net, 2), Retry::Done);
        net.wait(4096);

        let pays = (0..6).map(|i| to(&wa.issue(0, 1).1, 1_000_000 + i, "refund")).collect();
        pay(&mut net, &bob, &mut wb, Order { pays, text_len: 100, ..Default::default() }).unwrap();
        wa.sync(&net).unwrap();
        wb.sync(&net).unwrap();
        assert_eq!(wa.balance(&net, 0), start - 150_000_000 - 2 * UNIT + 6_000_015);
        assert_eq!(wb.file.history.len(), 6);

        let again =
            Person { device: prime_device::device::Device::restore(fw.clone(), &alice.backup, noise(9)), ..alice };
        let mut restored = Wallet::new(&fw, vec![again.export().unwrap()], 0, 3);
        restored.sync(&net).unwrap();
        assert_eq!(restored.balance(&net, 0), wa.balance(&net, 0));
        assert_eq!(restored.file.history[0].1.v, 150_000_000);
    }
}

#[test]
fn coins_held_or_replayed_with_marked_change() {
    let fw = standard();
    let mut alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (net, coins) = funded(&fw, &a, 3);
    let change = a.account.owner(a.policy.as_ref().unwrap(), &marked_index(&coins[0].id));
    let outputs =
        vec![Output { owner: int(5), value: SUBSIDY }, Output { owner: change, value: 2 * SUBSIDY - 17 * UNIT }];
    let mut draft =
        Draft::transparent(NETWORK, &fw.branches[0], &a, &Order { coins, outputs, ..Default::default() }, net.tip());
    draft.marked = 1;
    alice.entered.mark_change = true;
    alice.entered.name_all = true;
    for replay in [false, true] {
        let mut plan = draft.clone().seal();
        let (screens, replies) = alice.approve(&plan.request(0, 0, replay, false)).unwrap();
        plan.take(0, 0, &a.coin_key, replies);
        assert_eq!(judge(&net, &plan, &screens, &[]), "mined, screen true");
        assert_eq!((screens.names().len(), screens.lines()[1].marked), (3, true));
    }
}

#[test]
fn a_fork_undoes_credit() {
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 1);
    let mut wallet = Wallet::new(&fw, vec![a], 0, 1);
    pay(&mut net, &alice, &mut wallet, Order { coins, ..Default::default() }).unwrap();
    wallet.sync(&net).unwrap();
    assert!(wallet.balance(&net, 0) > 0);
    net.undo(12);
    net.mine(&[2; 4], &[]).unwrap();
    net.wait(20);
    wallet.sync(&net).unwrap();
    assert_eq!(wallet.balance(&net, 0), 0);
}

#[test]
fn any_version_of_an_approval_is_found() {
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 1);
    net.wait(4096 - 20 - net.tip());
    let mut wallet = Wallet::new(&fw, vec![a], 0, 1);
    let mut plan = wallet.plan(&net, 0, Order { coins, ..Default::default() }).unwrap().seal();
    alice.sign(&mut plan).unwrap();
    net.wait(35);
    net.mine(&int(1), &[plan.prove(&net, Some(7 * UNIT - 1)).unwrap()]).unwrap();
    assert_eq!(net.blocks[net.tip() as usize].txs[1].anchor_epoch, 1);
    let at = net.tip() as usize;
    Arc::make_mut(&mut net.blocks[at]).txs[1].anchor_epoch = 0; // the wallet finds the epoch itself
    net.wait(10);
    wallet.sync(&net).unwrap();
    assert_eq!(wallet.balance(&net, 0), SUBSIDY - 7 * UNIT + 1);
}

#[test]
fn an_anchor_of_the_last_epoch_is_found_after_a_late_restore() {
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 1);
    net.wait(4096 - 1 - net.tip());
    let order = Order { coins, ..Default::default() };
    let mut plan = Wallet::new(&fw, vec![a.clone()], 0, 1).plan(&net, 0, order).unwrap().seal();
    alice.sign(&mut plan).unwrap();
    net.mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();
    assert_eq!((net.tip(), net.blocks[4096].txs[1].anchor_epoch), (4096, 0));
    net.wait(110);
    for birthday in [0, 4196] {
        let mut wallet = Wallet::new(&fw, vec![a.clone()], birthday, 1);
        wallet.sync(&net).unwrap();
        assert_eq!(wallet.balance(&net, 0), SUBSIDY - 7 * UNIT);
    }
}

#[test]
fn an_empty_wallet_refuses_to_pay() {
    let fw = standard();
    let a = Person::new(&fw, 1, CHECKED).export().unwrap();
    let (net, _) = funded(&fw, &a, 0);
    let mut wallet = Wallet::new(&fw, vec![a], 0, 1);
    let pays = vec![to(&wallet.issue(0, 1).1, 1, ""); 9];
    assert_eq!(wallet.plan(&net, 0, Order { pays, ..Default::default() }).unwrap_err().0, "12.short");
}

#[test]
fn evidence_leads_to_the_entries_of_the_chain() {
    use prime_ledger::word::integer_key;
    use prime_rows::{gadgets::hx, history::shut};
    let fw = standard();
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 2);
    let mut wallet = Wallet::new(&fw, vec![a.clone()], 0, 1);
    for coin in coins {
        pay(&mut net, &alice, &mut wallet, Order { coins: vec![coin], ..Default::default() }).unwrap();
        net.wait(4096);
    }
    net.wait(4096);
    wallet.sync(&net).unwrap();
    let mut late = Wallet::new(&fw, vec![a], 4096 + 105, 1);
    late.sync(&net).unwrap();
    assert_eq!(
        [&wallet, &late].map(|w| w.file.notes.iter().map(|n| n.evidence.len()).collect::<Vec<_>>()),
        [vec![4, 3], vec![3]]
    );
    for (i, g) in wallet.file.notes.iter().chain(&late.file.notes).flat_map(|n| n.evidence.iter().enumerate()) {
        let up = |x: [u64; 4], (right, y): &(u64, [u64; 4])| {
            if *right == 1 {
                hx("yf", &[y, &x])
            } else {
                hx("yf", &[&x, y])
            }
        };
        let root = g.up.iter().fold(hx("yl", &[&g.z[0], &g.z[1]]), up);
        assert_eq!(shut(&g.lo, g.e, &root, &g.fin), net.entry(g.e + 1));
        assert_eq!(g.x == g.z[0], i == 0);
        assert!(integer_key(&g.z[0]) <= integer_key(&g.x) && integer_key(&g.x) < integer_key(&g.z[1]));
    }
}

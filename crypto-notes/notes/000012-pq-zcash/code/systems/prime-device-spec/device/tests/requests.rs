//! Edited and malformed requests, on the smaller signer.
use prime_device::account::*;
use prime_device::device::*;
use prime_device::host::*;
use prime_device::scheme::*;
use prime_device::screen::*;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::check::without;
use prime_ledger::notes::Note;
use prime_ledger::tx::Output;
use prime_ledger::word::int;
use rayon::prelude::*;
use std::sync::Arc;

fn small() -> Firmware {
    firmware(vec![Arc::new(HashSigner::small(Build::Specified))], standard().branches[0].memo)
}

fn ask(p: &Person, mut cable: Cable) -> (Result<(), &'static str>, Vec<Shown>, Vec<Reply>) {
    let mut screens = Screens::new();
    let result = p.device.approve(&p.entered, &mut cable, &mut screens).map_err(|e| e.0);
    (result, screens.shown, cable.replies)
}

fn order(p: &Person, coins: u64) -> (Export, Order) {
    let (e, keys) = (p.export().unwrap(), p.device.firmware.branches[0].memo.keys);
    let note = |i| {
        let index = change_index(&int(i));
        Owned { note: Note { pk: e.account.keys(&index).pk, v: 500_000, rcm: int(i), psi: int(i) }, index }
    };
    let pay = |i: u8| Pay { address: e.account.address(keys, &[i; 16]), v: 1000 * i as u64, text: vec![i; 3] };
    let order = Order {
        spends: vec![note(1), note(2)],
        coins: (0..coins).map(|i| CoinIn::own(&e, 0, int(10 + i), 70_000, int(i))).collect(),
        pays: vec![pay(1), pay(2)],
        outputs: vec![Output { owner: int(5), value: 9 }],
        text_len: 0,
    };
    (e, order)
}

/// Requests of every kind: checked, replayed, shared, opaque, joint and without a bundle.
fn requests() -> Vec<(Person, Cable)> {
    let (fw, mut all) = (small(), vec![]);
    let branch = &fw.branches[0];
    for (coins, replay, shared) in [(2, false, false), (2, true, false), (0, false, true)] {
        let mut p = Person::new(&fw, 1, CHECKED);
        if shared {
            p.join(&copy(&int(1), 2, [1, 2].map(|i| Person::new(&fw, i, CHECKED).found(&int(1))).into()));
        }
        let (e, order) = order(&p, coins);
        let plan = Draft::checked(NETWORK, branch, &e, &order, (200, 10), [1; 16]).unwrap().seal();
        let cable = Cable::approval(p.copy.as_ref(), &plan.request(0, 1, replay, false));
        all.push((p, cable));
    }
    for joint in [false, true] {
        let mut p = Person::new(&fw, 1, OPAQUE);
        let (e, order) = order(&p, 1);
        let mut draft = Draft::opaque(NETWORK, branch, &e, &order, 200, b"memo", &mut Random::new(1)).unwrap();
        if joint {
            p.entered.joint = true;
            draft.parties.push(Person::new(&fw, 2, OPAQUE).export().unwrap());
            let items = &mut draft.bundle.as_mut().unwrap().items;
            (items[0].party, items[2].party) = (1, 1);
        }
        let cable = Cable::approval(None, &draft.seal().request(0, 0, false, true));
        all.push((p, cable));
    }
    let mut p = Person::new(&fw, 1, CHECKED);
    p.entered.mark_change = true;
    let (e, mut order) = order(&p, 2);
    order
        .outputs
        .push(Output { owner: e.account.owner(e.policy.as_ref().unwrap(), &marked_index(&int(10))), value: 7 });
    let draft = Draft { marked: 1, ..Draft::transparent(NETWORK, branch, &e, &order, 200) };
    all.push((p, Cable::approval(None, &draft.seal().request(0, 0, false, false))));
    all
}

/// Changes one bit of each byte of request number `kind` in turn. A refusal before consent must send nothing, and a
/// request that draws the same signature must draw the same screens, apart from the input named.
fn one_screen(kind: usize) -> bool {
    let unnamed = |shown: Vec<Shown>| shown.into_iter().filter(|s| !matches!(s, Shown::Name(_))).collect::<Vec<_>>();
    let (p, cable) = requests().remove(kind);
    let (result, shown, replies) = ask(&p, cable.edited(|_| ()));
    assert_eq!(result, Ok(()));
    let shown = unnamed(shown);
    (0..cable.request_len()).all(|at| {
        let (result, other, got) = ask(&p, cable.edited(|b| b[at] ^= 1 << (at % 8)));
        assert!(result.is_ok() || result == Err("V6.link") || got.is_empty(), "byte {at}");
        got.first() != replies.first() || unnamed(other) == shown
    })
}

#[test]
fn one_signature_has_one_screen() {
    assert!((0..6).into_par_iter().all(one_screen));
    let deleted = [("M5.path", 0), ("V6.rk", 3), ("V6.fcw", 3), ("V6.rk", 4)];
    assert!(!deleted.into_par_iter().any(|(rule, kind)| without(&[rule], || one_screen(kind))));
}

#[test]
fn a_request_cut_short_is_refused() {
    (0..6).into_par_iter().for_each(|kind| {
        let (p, cable) = requests().remove(kind);
        let whole = ask(&p, cable.edited(|_| ())).2.len();
        for len in (0..cable.request_len()).rev().step_by(7) {
            let (result, _, got) = ask(&p, cable.edited(|b| b.truncate(len)));
            assert!(result.is_err() && got.len() < whole, "length {len}");
        }
    });
}

/// The refusals without which the device could not go on, so that no run deletes them.
#[test]
fn what_cannot_be_read_is_refused() {
    let fw = small();
    let mut p = Person::new(&fw, 1, CHECKED);
    let (e, many) = order(&p, 129);
    let plan = Draft::checked(NETWORK, &fw.branches[0], &e, &many, (200, 10), [1; 16]).unwrap().seal();
    assert_eq!(p.approve(&plan.request(0, 0, false, false)).err().unwrap().0, "malformed");
    let mut request = plan.request(0, 0, true, false);
    request.head.memo_len += 1;
    assert_eq!(p.approve(&request).err().unwrap().0, "malformed");
    let address = many.pays[0].address.encode(NETWORK);
    assert_eq!(Address::decode(&address[..address.len() - 1], NETWORK).unwrap_err().0, "address.length");
    assert_eq!(Address::decode(&[9; 37], NETWORK).unwrap_err().0, "malformed");
    for (suite, scheme, rule) in [(3, 0, "V1.suite"), (0, 1, "V1.scheme")] {
        let other = Person { entered: Entered { suite, scheme, ..p.entered }, ..Person::new(&fw, 1, CHECKED) };
        assert_eq!(other.export().unwrap_err().0, rule);
    }
    let seats = |n| (1..=n).map(|i| Person::new(&fw, i, CHECKED).found(&int(1))).collect();
    p.join(&copy(&int(1), 1, seats(16)));
    assert!(p.load().is_ok());
    p.join(&copy(&int(1), 1, seats(17)));
    assert_eq!(p.load().err().unwrap().0, "V3.seats");

    let alice = Person::new(&fw, 1, CHECKED);
    let (mut net, coins) = funded(&fw, &e, 1);
    let mut wallet = Wallet::new(&fw, vec![e], 0, 1);
    pay(&mut net, &alice, &mut wallet, Order { coins, ..Default::default() }).unwrap();
    wallet.branches[0].id = 2;
    assert_eq!(wallet.sync(&net).unwrap_err().0, "10.branch");
}

//! Shared accounts and the annexes, with honest hosts.
use prime_device::host::*;
use prime_device::lies::Scene;
use prime_device::net::SUBSIDY;
use prime_device::screen::*;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::tx::Output;
use prime_ledger::word::{int, ELAST};

fn members(s: &Scene, suite: usize) -> Vec<Person> {
    let mut all: Vec<_> = (11..14).map(|i| Person::new(&s.fw, i, suite)).collect();
    let copy = copy(&int(1), 2, all.iter().map(|p| p.found(&int(1))).collect());
    all.iter_mut().for_each(|p| p.join(&copy));
    all
}

#[test]
fn two_of_three_pay_with_checked_memos() {
    let s = Scene::new(false);
    let (group, mut net) = (members(&s, CHECKED), s.net.clone());
    let shared = group[0].export().unwrap();
    assert_eq!(shared.account, group[2].export().unwrap().account);
    let mut wallet = Wallet::new(&s.fw, vec![shared], 0, 1);
    let (j, address) = wallet.issue(0, 1);
    assert_eq!(group[0].address(false, &j).unwrap().shown[1], group[1].address(false, &j).unwrap().shown[1]);
    let order = Order { pays: vec![Pay { address, v: SUBSIDY, text: vec![] }], ..Default::default() };
    pay(&mut net, &Person::new(&s.fw, 1, CHECKED), &mut Wallet::new(&s.fw, vec![s.alice.clone()], 0, 2), order)
        .unwrap();
    wallet.sync(&net).unwrap();
    let address = s.bob.account.address(s.fw.branches[0].memo.keys, &[1; 16]);
    let order = Order { pays: vec![Pay { address, v: 1_000_000, text: vec![] }], ..Default::default() };
    let mut plan = wallet.plan(&net, 0, order).unwrap().seal();
    let mut screens = vec![];
    for seat in [0, 2] {
        let (shown, replies) = group[seat].approve(&plan.request(0, 0, false, false)).unwrap();
        assert!(plan.prove(&net, None).is_err());
        plan.take(0, seat as u8, &[], replies);
        screens.push(shown);
    }
    assert!(matches!(screens[0].names()[0], Name::Full(_)) && screens[0].names() == screens[1].names());
    assert_eq!(judge(&net, &plan, &screens[0], &[&s.bob]), "mined, screen true");
}

#[test]
fn coins_of_several_keys() {
    let s = Scene::new(false);
    let (group, mut net) = (members(&s, KEYS), s.net.clone());
    let shared = group[0].export().unwrap();
    let coins = fund(&mut net, &shared, 1);
    let order =
        Order { coins, outputs: vec![Output { owner: int(5), value: SUBSIDY - 12 * UNIT }], ..Default::default() };
    let mut plan = Draft::transparent(NETWORK, &s.fw.branches[0], &shared, &order, net.tip()).seal();
    let mut last = None;
    for p in &group[1..] {
        let (screens, replies) = p.approve(&plan.request(0, 0, false, false)).unwrap();
        plan.take(0, 0, &p.export().unwrap().coin_key, replies);
        last = Some(screens);
    }
    let screens = last.unwrap();
    assert!(screens.shown.contains(&Shown::Lock(0)));
    assert_eq!(prime_ledger::wire::record_bytes(&plan.tx.inputs[0]).len(), 34_354);
    assert_eq!(judge(&net, &plan, &screens, &[]), "mined, screen true");
}

#[test]
fn a_joint_payment_and_an_undated_one() {
    let s = Scene::new(false);
    let (mut alice, mut carol) = (Person::new(&s.fw, 1, OPAQUE), Person::new(&s.fw, 21, OPAQUE));
    let (c, branch, mut net, mut g) = (carol.export().unwrap(), &s.fw.branches[0], s.net.clone(), Random::new(1));
    let order = Order { coins: fund(&mut net, &c, 1), ..Default::default() };
    let mut plan = Draft::opaque(NETWORK, branch, &c, &order, net.tip(), b"", &mut g).unwrap().seal();
    carol.sign(&mut plan).unwrap();
    net.mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();
    net.wait(10);
    let y = &plan.draft.bundle.as_ref().unwrap().items[0];
    let Role::Own { index, .. } = y.role else { unreachable!() };
    let note = prime_ledger::notes::Note { psi: plan.tx.txid(), ..y.note };

    let address = s.bob.account.bare_address(branch.memo.keys, &[1; 16]);
    let pays = vec![Pay { address, v: s.opaque_notes[0].note.v, text: vec![] }];
    let order = Order { spends: s.opaque_notes.clone(), pays, ..Default::default() };
    let mut draft = Draft::opaque(NETWORK, branch, &s.opaque, &order, net.tip(), b"", &mut g).unwrap();
    draft.parties.push(c);
    let b = draft.bundle.as_mut().unwrap();
    b.items.push(Item { party: 1, note, theta: g.word(), role: Role::Spend { index } });
    b.items.iter_mut().find(|y| matches!(y.role, Role::Paid { .. })).unwrap().note.v += note.v;
    let mut plan = draft.clone().seal();
    assert!(alice.approve(&plan.request(0, 0, false, true)).is_err());
    (alice.entered.joint, carol.entered.joint) = (true, true);
    let mut rests = vec![];
    for (party, p) in [&alice, &carol].into_iter().enumerate() {
        let (screens, replies) = p.approve(&plan.request(party, 0, false, true)).unwrap();
        rests.extend(screens.shown.iter().filter_map(|s| {
            if let Shown::Joint { rest, .. } = s {
                Some(*rest)
            } else {
                None
            }
        }));
        plan.take(party, 0, &[], replies);
    }
    assert_eq!(rests, [-(note.v as i128), note.v as i128]);
    net.clone().mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();

    let mut draft = Draft::opaque(NETWORK, branch, &s.opaque, &order, net.tip(), b"", &mut g).unwrap();
    (draft.expiry, draft.bundle.as_mut().unwrap().fee.emax) = (0, ELAST);
    (alice.entered.joint, alice.entered.undated) = (false, true);
    let mut plan = draft.seal();
    assert!(alice.sign(&mut plan).unwrap().shown.contains(&Shown::Last(None)));
    net.wait(3 * 4096);
    net.mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();
}

#[test]
fn a_plan_under_throwaway_keys_leaves_its_remainder_to_rule_8() {
    let s = Scene::new(false);
    let (scheme, mut net) = (&*s.fw.schemes[0], s.net.clone());
    let order = Order { coins: vec![s.mallory_coin.clone()], ..Default::default() };
    let mut draft = Draft::checked(NETWORK, &s.fw.branches[0], &s.bob, &order, (net.tip(), 10), [1; 16]).unwrap();
    let signer = Throwaway::new(scheme, &mut Random::new(1));
    draft.parties = vec![signer.export.clone()];
    let mut plan = draft.seal();
    signer.sign(scheme, &mut plan, 0);
    prime_ledger::wallet::sign_input(&mut plan.tx, 0, &[(0, &s.mallory_key)]);
    net.mine(&int(1), &[plan.prove(&net, None).unwrap()]).unwrap();
    net.wait(10);
    let mut wallet = Wallet::new(&s.fw, vec![s.bob.clone()], 0, 1);
    wallet.sync(&net).unwrap();
    assert_eq!((wallet.balance(&net, 0), wallet.file.history.len()), (SUBSIDY - 7 * UNIT, 0));
}

#[test]
fn the_smaller_signer_serves_too() {
    use prime_device::scheme::{Build, HashSigner};
    let scheme = HashSigner::small(Build::Specified);
    let fw = firmware(vec![std::sync::Arc::new(scheme)], standard().branches[0].memo);
    let alice = Person::new(&fw, 1, CHECKED);
    let a = alice.export().unwrap();
    let (mut net, coins) = funded(&fw, &a, 1);
    pay(&mut net, &alice, &mut Wallet::new(&fw, vec![a], 0, 1), Order { coins, ..Default::default() }).unwrap();
}

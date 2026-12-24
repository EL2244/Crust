//! Altered announcements, batches, seeds, fields and sealed bytes cause no panic and no other message.
mod common;
use common::{SALT, View};
use harness::hostile::{Watch, campaign, campaign_for};
use harness::meter::present;
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use harness::{Meter, Phase, To};
use own_key_timelock::*;

#[global_allocator]
static WATCH: Watch = Watch;

fn entry(bytes: Vec<u8>) -> Option<Entry> {
    let (key, digest) = bytes.split_at_checked(KEM_BYTES)?;
    Some(Entry { key: key.try_into().ok()?, digest: digest.try_into().ok()? })
}

/// The meter carries the final announcements, the fields of votes and, to each reader, the sealed bytes.
fn run(meter: &mut Meter, rule: Rule, seeds: Seeds) -> Result<(), &'static str> {
    let v = View::new(seeds, rule, 4, 5, &[]);
    let (everyone, mut none) = ([0, 1, 2, 3], [(); 4]);
    meter.begin(Phase::Offline);
    let posts = meter.round(&everyone, &mut none, To::All(&[]), |j, _, _| {
        v.announced[j].map(|e| [&e.key[..], &e.digest].concat()).ok_or(())
    });
    let announced: Vec<_> = present(posts).into_iter().map(|p| p.and_then(entry)).collect();
    let table = Table::for_rule(&v.epoch, 5, &SALT, &announced).ok_or("no table")?;
    let message = ct::open(seeds.get("message", 0, 0));
    let bytes = seal(&table, b"label", &message, &seeds.get("seal", 0, 0));
    meter.begin(Phase::Online);
    let fields = meter.round(&everyone, &mut none, To::All(&[]), |j, _, _| {
        table.field(j, &v.releases[j]).map(|f| f.to_vec()).ok_or(())
    });
    let given: Vec<Option<[u8; 32]>> = present(fields).into_iter().map(|f| f?.try_into().ok()).collect();
    let verdicts = meter.deliver(&everyone, &mut none, To::All(&bytes), |j, _, got| {
        let reading = if j % 2 == 0 { Reading::Plain } else { Reading::Deciding };
        Ok::<_, ()>((open(&table, b"label", &given, got, reading), got == bytes))
    });
    judged(present(verdicts), message)
}

/// Each verdict comes with the word whether its reader got the true bytes.
fn judged(verdicts: Vec<Option<(Verdict, bool)>>, message: [u8; 32]) -> Result<(), &'static str> {
    let mut all = true;
    for verdict in verdicts {
        match verdict {
            Some((Verdict::Accept(m), true)) => assert_eq!(m, message),
            Some((Verdict::Accept(_), false)) => panic!("altered bytes were accepted"),
            Some((Verdict::Refuse, true)) => panic!("true bytes were refused"),
            _ => all = false,
        }
    }
    if all { Ok(()) } else { Err("a reader has no message") }
}

/// Gives each post that arrived to a stage, where it must count just if it is the one that its party made.
fn count(
    got: Vec<Option<Vec<u8>>>,
    made: &[Option<Vec<u8>>],
    mut take: impl FnMut(usize, &[u8], &[u8]) -> bool,
) {
    for (j, post) in got.iter().enumerate() {
        let Some(post) = post else { continue };
        let (items, sig) = post.split_at(post.len().saturating_sub(3309));
        assert_eq!(take(j, items, sig), made[j].as_ref() == Some(post));
    }
}

/// The same through a board. The meter carries the signed batches, the seed, the fields and the sealed bytes.
fn run_on_a_board(meter: &mut Meter, rule: Rule, seeds: Seeds) -> Result<(), &'static str> {
    let (everyone, mut none) = ([0, 1, 2, 3], [(); 4]);
    let signers = everyone.map(|j| Signer::from_seed(Set::MlDsa65, &seeds.get("vote", j, 0)));
    let roots: [[u8; 32]; 4] = everyone.map(|j| seeds.get("root", j, 0));
    let keys = signers.each_ref().map(Signer::public_key);
    let post = |j: usize, b: Batch| [&b.items[..], &signers[j].sign(BATCH_CONTEXT, &b.message)].concat();
    let at = |height, j: usize| Place { height, index: j as u64 };
    let cutoffs = Cutoffs { plan: 0, digests: 1, salt: 2, keys: 3 };
    let mut first =
        Digests::new(&[1; 32], 2, rule, mldsa::Set::MlDsa65, &keys, &[5, 7], cutoffs, &[8; 48]).unwrap();
    meter.begin(Phase::Offline);
    let made = everyone.map(|j| first.batch(j, &roots[j]).map(|b| post(j, b)));
    let got = meter.round(&everyone, &mut none, To::All(&[]), |j, _, _| made[j].clone().ok_or(()));
    count(present(got), &made, |j, items, sig| first.take(j, at(1, j), items, sig));
    let seed = meter.round(&[0], &mut none, To::All(&[]), |_, _, _| Ok::<_, ()>(SALT.to_vec()));
    let mut second = first.close(&present(seed)[0].take().unwrap_or_default());
    let made = everyone.map(|j| match second.batch(j, &roots[j]) {
        Ok(batch) => Some(post(j, batch)),
        Err(why) => (why != NoKeys::NotDue).then(|| panic!("a sound root was refused")),
    });
    let got = meter.round(&everyone, &mut none, To::All(&[]), |j, _, _| made[j].clone().ok_or(()));
    count(present(got), &made, |j, items, sig| second.take(j, at(3, j), items, sig));
    let board = second.close();
    let made = everyone.map(|j| board.field(j, &roots[j], Vote::Finalize, 2, 7).expect("an honest field"));
    let message = ct::open(seeds.get("message", 0, 0));
    let table = board.table(2, 7).ok_or("no table")?;
    let bytes = table.seal(b"label", &message, &seeds.get("seal", 0, 0), 2).expect("the lowest threshold");
    meter.begin(Phase::Online);
    let fields = meter.round(&everyone, &mut none, To::All(&[]), |j, _, _| Ok::<_, ()>(made[j].to_vec()));
    let given: Vec<Option<[u8; 32]>> = present(fields).into_iter().map(|f| f?.try_into().ok()).collect();
    for (j, field) in given.iter().enumerate().filter_map(|(j, f)| Some((j, (*f)?))) {
        assert_eq!(board.check(j, Vote::Finalize, 2, 7, &field), field == made[j]);
        assert!(field == made[j] || !board.meets(j, Vote::Finalize, 2, 7, &field), "an honest key is blamed");
    }
    let verdicts = meter.deliver(&everyone, &mut none, To::All(&bytes), |j, _, got| {
        let reading = if j % 2 == 0 { Reading::Plain } else { Reading::Deciding };
        Ok::<_, ()>((board.open(2, 7, b"label", &given, got, reading).unwrap(), got == bytes))
    });
    judged(present(verdicts), message)
}

/// Party 0 is corrupt: it signs the items that arrive in place of its own, and shows the release of its root.
fn run_beside_a_corrupt_signer(meter: &mut Meter, rule: Rule, seeds: Seeds) -> Result<(), &'static str> {
    let (everyone, mut none, views) = ([0, 1, 2, 3], [(); 4], [5, 7]);
    let signers = everyone.map(|j| Signer::from_seed(Set::MlDsa65, &seeds.get("vote", j, 0)));
    let roots: [[u8; 32]; 4] = everyone.map(|j| seeds.get("root", j, 0));
    let keys = signers.each_ref().map(Signer::public_key);
    let mut x = mldsa::Xof::labelled(b"own-key-timelock/committee");
    [1952u64, 0, 1, 1, 2].iter().for_each(|n| x.absorb_string(&n.to_le_bytes()));
    [&[][..], &keys[0], &keys[1], &keys[2], &keys[3]].iter().for_each(|k| x.absorb_string(k));
    let epoch = Epoch { chain: [1; 32], number: 2, committee: x.digest64(), n: 4, rule };
    let shown = views.map(|u| release(&roots[0], &epoch.context(u), 0));
    let signed = |j: usize, salt, items: &[u8]| {
        epoch.batch(j, &views, salt, items).map(|message| signers[j].sign(BATCH_CONTEXT, &message))
    };
    let mut unchanged = true;
    let mut carried = |items: Vec<u8>| {
        let got = meter.round(&[0], &mut none, To::All(&[]), |_, _, _| Ok::<_, ()>(items.clone()));
        let got = present(got)[0].take().unwrap_or_default();
        unchanged &= got == items;
        got
    };
    let at = |height, j: usize| Place { height, index: j as u64 };
    let cutoffs = Cutoffs { plan: 0, digests: 1, salt: 1, keys: 2 };
    let mut first =
        Digests::new(&[1; 32], 2, rule, mldsa::Set::MlDsa65, &keys, &views, cutoffs, &[]).unwrap();
    for j in everyone {
        let items = first.batch(j, &roots[j]).unwrap().items;
        let items = if j == 0 { carried(items) } else { items };
        let sig = signed(j, None, &items);
        assert_eq!(first.take(j, at(1, j), &items, sig.as_deref().unwrap_or_default()), items.len() == 64);
    }
    let mut second = first.close(&[]);
    for j in everyone {
        let own = || (0..2).flat_map(|a| key_of(&epoch.context(views[a]), &[0; 32], 0, &shown[a])).collect();
        let items = if j == 0 { carried(own()) } else { second.batch(j, &roots[j]).unwrap().items };
        let sig = signed(j, Some([0; 32]), &items);
        let counts = second.take(j, at(2, j), &items, sig.as_deref().unwrap_or_default());
        assert_eq!(counts, items.len() == 2 * KEM_BYTES);
    }
    let (board, message, mut whole) = (second.close(), ct::open(seeds.get("message", 0, 0)), true);
    for (view, r) in views.into_iter().zip(shown) {
        let field = |j| board.field(j, &roots[j], Vote::Finalize, 2, view).expect("an honest field");
        let given = [r, field(1), field(2), field(3)].map(Some);
        assert!((1..4).all(|j| board.check(j, Vote::Finalize, 2, view, &field(j))));
        whole &= board.check(0, Vote::Finalize, 2, view, &r);
        let table = board.table(2, view).expect("three honest keys give a table");
        let bytes = table.seal(b"label", &message, &seeds.get("seal", 0, view), 2).unwrap();
        for reading in [Reading::Plain, Reading::Deciding] {
            assert_eq!(table.open(b"label", &given, &bytes, reading), Verdict::Accept(message));
        }
    }
    assert_eq!(whole, unchanged);
    if whole { Ok(()) } else { Err("the corrupt party has no valid field") }
}

#[test]
fn a_corrupt_signer_costs_its_own_slot_alone() {
    for rule in [Rule::InView, Rule::Late] {
        let run = |meter: &mut Meter, seeds| run_beside_a_corrupt_signer(meter, rule, seeds);
        campaign_for(5, || Meter::new(4), run).assert_clean();
    }
}

#[test]
fn a_board_refuses_or_bears_each_change() {
    for rule in [Rule::InView, Rule::Late] {
        campaign(|| Meter::new(4), |meter, seeds| run_on_a_board(meter, rule, seeds)).assert_clean();
    }
}

#[test]
fn both_rules_refuse_or_bear_each_change() {
    campaign(|| Meter::new(4), |meter, seeds| run(meter, Rule::InView, seeds)).assert_clean();
    campaign(|| Meter::new(4), |meter, seeds| run(meter, Rule::Late, seeds)).assert_clean();
}

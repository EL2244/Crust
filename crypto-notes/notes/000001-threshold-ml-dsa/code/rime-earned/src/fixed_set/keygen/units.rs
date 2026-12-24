//! Checks that only a corrupt party, or a changed row, can reach.
#![allow(missing_docs)]
use super::*;
use crate::fixed_set::{describe, identity_key};
use crate::units::OnRow;

/// The piece of a load under the fault that hooks::strike names after the draws: number 3 on, as in spoil.
pub(crate) fn spoiled(mut x: recover::Piece) -> recover::Piece {
    usize::from(crate::hooks::strikes()).checked_sub(3).map(|n| x.spoil(n));
    x
}
/// The first draw of a load under the fault that hooks::strike names: a low bit of its first (1) or last value (2).
pub(crate) fn struck(mut x: Wiped<Vec<SignedPoly>>) -> Wiped<Vec<SignedPoly>> {
    let (n, last) = (crate::hooks::strikes(), x.0.len() - 1);
    x.0[0][0] ^= i32::from(n == 1);
    x.0[last][255] ^= 512 * i32::from(n == 2);
    x
}
/// The first own key of a load under fault number 20, after the test of its identifier.
pub(crate) fn struck_key(mut key: Wiped<Key>) -> Wiped<Key> {
    key.0[7] ^= u8::from(crate::hooks::strikes() == 20);
    key
}
/// What follows a sample whose first sum of hits is raised above the number of samples: whether it is another draw.
pub fn fails(search: Search) -> Result<bool, Abort> {
    let mut tally = search.part(0, search.samples());
    tally.hits.0[0] += search.samples() + 1000;
    search.finish(vec![tally]).map(|next| matches!(next, Next::Check(_)))
}
/// Three runs and their relay, after round 1, with the messages of round 2.
fn second_round(row: &Row) -> (Relay, Vec<KeyGen>, Vec<Vec<u8>>) {
    let seeds = [[1u8; 32], [2; 32], [3; 32]];
    let keys: Vec<_> = seeds.iter().map(|s| identity_key(s).unwrap()).collect();
    let d = describe(row, b"unit", &keys);
    let mut relay = Relay::new(&d).unwrap();
    let (runs, first): (Vec<_>, Vec<_>) =
        seeds.iter().map(|s| KeyGen::start(s, &d, &[9; 32]).unwrap().release()).unzip();
    let (runs, messages) = forward(runs, &relay.round(&first).unwrap());
    (relay, runs, messages)
}
/// One honest step of each run, with the key check run whole.
fn forward(runs: Vec<KeyGen>, replies: &[Vec<u8>]) -> (Vec<KeyGen>, Vec<Vec<u8>>) {
    let step = |(run, reply): (KeyGen, &Vec<u8>)| {
        let mut next = run.reply(reply).unwrap();
        loop {
            match next {
                Next::Round(next) => return next.release(),
                Next::Check(s) => {
                    let tally = s.part(0, s.samples());
                    next = s.finish(vec![tally]).unwrap();
                }
                Next::Certified(_) => panic!("a round follows"),
            }
        }
    };
    runs.into_iter().zip(replies).map(step).unzip()
}

fn a_signed_entry_with_a_false_key_or_coin_names_its_signer(row: Row) {
    for l in 0..3 {
        let signed = |change: fn(&mut [u8])| {
            let (mut relay, mut runs, mut messages) = second_round(&row);
            let mut entry = messages[l][..KEM + 32].to_vec();
            change(&mut entry);
            let to_sign = runs[l].run.signed(l as Party + 1, &entry);
            let sig = identity_sign(&[l as u8 + 1; 32], b"round", &to_sign, &[0; 32]).unwrap();
            messages[l] = join(&entry, &sig);
            assert!(relay.takes(l as Party + 1, &messages[l]));
            [relay.round(&messages).err(), runs.remove((l + 1) % 3).reply(&concat(&messages)).err()]
        };
        assert_eq!(signed(|_| ()), [None; 2]);
        assert_eq!(signed(|e| e[..2].fill(255)), [Some(Abort::Party(l as Party + 1)); 2]);
        assert_eq!(signed(|e| e[KEM] ^= 1), [Some(Abort::Party(l as Party + 1)); 2]);
    }
    // Of two such signers the lesser is named.
    let (mut relay, runs, mut messages) = second_round(&row);
    for l in [1, 2] {
        let mut entry = messages[l][..KEM + 32].to_vec();
        entry[KEM] ^= 1;
        let to_sign = runs[l].run.signed(l as Party + 1, &entry);
        messages[l] = join(&entry, &identity_sign(&[l as u8 + 1; 32], b"round", &to_sign, &[0; 32]).unwrap());
    }
    assert_eq!(relay.round(&messages).err(), Some(Abort::Party(2)));
}

/// Changes one value that the guard reads, as a fault in memory would, and says whether the run holds it yet.
fn slip(k: &mut KeyGen, which: usize) -> bool {
    let last = |x: &mut [u8]| x.last_mut().map(|b| *b ^= 1).is_some();
    match which {
        0 => last(&mut k.seed.0[..]),
        1 => last(&mut k.root.0[..]),
        2 => last(&mut k.role.0[..]),
        3 => last(&mut k.dz.0[..]),
        4 => last(&mut k.lower.0),
        5 => last(&mut k.upper.0),
        6 => last(std::slice::from_mut(&mut k.kept)),
        7 => last(&mut k.first.0),
        8 => last(&mut k.mine.0),
        9 => last(&mut k.run.d.pid),
        10 => last(&mut k.run.rho),
        11 => last(&mut k.run.sid),
        12 => last(&mut k.run.views[0]),
        13 => last(k.run.views.last_mut().unwrap()),
        14 => std::mem::replace(&mut k.i, 1) != 1,
        15 => std::mem::replace(&mut k.run.round, 1) != 1,
        _ => std::mem::replace(&mut k.run.d.row.nc, 0) != 0,
    }
}
fn a_fault_in_a_run_that_waits_is_seen(row: Row) {
    for which in 0..17 {
        let seeds = [[1u8; 32], [2; 32], [3; 32]];
        let keys: Vec<_> = seeds.iter().map(|s| identity_key(s).unwrap()).collect();
        let d = describe(&row, b"unit", &keys);
        // Party 2 before each of the four replies, whole and cut short.
        for (round, cut) in (1..5).flat_map(|r| [(r, 0), (r, 1)]) {
            let mut relay = Relay::new(&d).unwrap();
            let (mut runs, mut sent): (Vec<_>, Vec<_>) =
                seeds.iter().map(|s| KeyGen::start(s, &d, &[9; 32]).unwrap().release()).unzip();
            for _ in 1..round {
                (runs, sent) = forward(runs, &relay.round(&sent).unwrap());
            }
            let (reply, mut run) = (relay.round(&sent).unwrap().remove(1), runs.remove(1));
            let due = if slip(&mut run, which) {
                Some(Abort::Fault)
            } else {
                (cut == 1).then_some(Abort::Malformed)
            };
            assert_eq!(run.reply(&reply[cut..]).err(), due, "{which} {round} {cut}");
        }
        // The same while it waits for the sample of its check, with tallies that cover it and with none.
        for whole in [true, false] {
            let (_, mut runs, messages) = second_round(&row);
            let Ok(Next::Check(mut s)) = runs.remove(1).reply(&concat(&messages)) else { panic!("a check") };
            let tallies = if whole { vec![s.part(0, s.samples())] } else { Vec::new() };
            let due =
                if slip(&mut s.run, which) { Some(Abort::Fault) } else { (!whole).then_some(Abort::Refused) };
            assert_eq!(s.finish(tallies).err(), due, "{which} {whole}");
        }
    }
}

/// The guard reads each list from its first byte on. Party 1 holds two keys with higher parties from round 3 on, and
/// party 3 two with lower ones from round 4 on.
fn a_fault_in_the_first_byte_of_a_list_is_seen(row: Row) {
    for (place, which, late) in (0..30).map(|x| (x % 3, x / 3 % 5, x >= 15)) {
        let (mut relay, runs, messages) = second_round(&row);
        let (mut runs, mut sent) = forward(runs, &relay.round(&messages).unwrap());
        if late {
            (runs, sent) = forward(runs, &relay.round(&sent).unwrap());
        }
        let (mut k, reply) = (runs.remove(place), relay.round(&sent).unwrap().remove(place));
        let lists = [&mut k.lower.0, &mut k.upper.0, &mut k.first.0, &mut k.mine.0];
        let struck = lists.into_iter().nth(which).and_then(|x| x.first_mut()).map(|b| *b ^= 1).is_some();
        assert_eq!(struck, [late && place > 0, place < 2, true, true, false][which]);
        assert_eq!(k.reply(&reply).err(), struck.then_some(Abort::Fault), "{place} {which} {late}");
    }
}

fn the_search_ends_after_64_draws(row: Row) {
    let ends = |nr: Option<u64>| {
        let (_, mut runs, messages) = second_round(&row);
        let mut run = runs.remove(0);
        run.run.d.row.nr = nr.unwrap_or(run.run.d.row.nr);
        run.guard = run.waiting();
        run.reply(&concat(&messages)).err()
    };
    assert_eq!(ends(None), None);
    assert_eq!(ends(Some(0)), Some(Abort::Fault));
    let mut run = second_round(&row).1.remove(0);
    assert!(run.next_draw(&[5; 32], 0).1.is_some());
    run.run.d.row.nr = 0;
    let (last, found) = run.next_draw(&[5; 32], 0);
    assert!(last == 63 && found.is_none());
}

fn a_draw_that_fails_its_sample_is_followed_by_another_that_takes_no_old_tally(row: Row) {
    let search = |first: Option<u64>| {
        let (_, mut runs, messages) = second_round(&row);
        let mut run = runs.remove(0);
        // With the lowest level at 0 and no hit allowed there, each draw fails its sample.
        (run.run.d.row.counts[0], run.run.d.row.lv) = (first.unwrap_or(1 << 40), first.unwrap_or(row.lv));
        run.guard = run.waiting();
        match run.reply(&concat(&messages)) {
            Ok(Next::Check(s)) => *s,
            _ => panic!("the check follows"),
        }
    };
    let next = |s: Search| {
        let tally = s.part(0, s.samples());
        s.finish(vec![tally])
    };
    let s = search(Some(0));
    let (r, old) = (s.r, s.part(0, s.samples()));
    let Ok(Next::Check(again)) = next(s) else { panic!("another draw follows") };
    assert!(again.r > r);
    assert_eq!(again.finish(vec![old]).err(), Some(Abort::Refused));
    // The search ends with the last draw.
    let mut at = Ok(Next::Check(Box::new(search(Some(0)))));
    while let Ok(Next::Check(s)) = at {
        assert!(s.r < piece::TRIES);
        at = next(*s);
    }
    assert_eq!(at.err(), Some(Abort::Fault));
    // The twin: some draw passes where the level allows all hits.
    let mut at = Ok(Next::Check(Box::new(search(None))));
    while let Ok(Next::Check(s)) = at {
        at = next(*s);
    }
    assert!(matches!(at, Ok(Next::Round(..))));
}

fn an_image_with_a_value_of_q_or_more_ends_the_run(row: Row) {
    let opened = |value: u8, a: usize| {
        let (mut relay, runs, messages) = second_round(&row);
        let (mut runs, mut third) = forward(runs, &relay.round(&messages).unwrap());
        // The hidden image ends the entry, and the private messages follow.
        let pad = runs[a].run.image_pad(a as Party + 1, &runs[a].opening().0);
        let end = third[a].len() - KEM * (2 - a);
        for back in 1..4 {
            third[a][end - back] = pad.0[pad.0.len() - back] ^ value;
        }
        runs[a].mine = Wiped::new(third[a][..end].to_vec());
        runs[a].guard = runs[a].waiting();
        let (mut runs, fourth) = forward(runs, &relay.round(&third).unwrap());
        (relay.takes(a as Party + 1, &fourth[a]), runs.remove(0).reply(&concat(&fourth)).err())
    };
    for a in [1, 2] {
        assert_eq!(opened(0, a), (true, None));
        assert_eq!(opened(255, a), (false, Some(Abort::Nobody)));
    }
}

fn load_tests_each_part_of_the_secret(row: Row) {
    let (mut relay, runs, messages) = second_round(&row);
    let (runs, third) = forward(runs, &relay.round(&messages).unwrap());
    let (runs, fourth) = forward(runs, &relay.round(&third).unwrap());
    for mut run in runs {
        run.take(&concat(&fourth)).unwrap();
        let load = |at: usize, by: u8| {
            let (m, mut secret) =
                (Made::new(&run.run.d, run.run.view(), &run.run.public).unwrap(), run.secret());
            secret.0[at] ^= by;
            recover::load(m, run.i, &secret.0).err()
        };
        assert_eq!(load(0, 0), None);
        // The root, both pair keys, the seed of the piece, another draw, and a draw beyond the last. A lower party
        // lists the identifier of its pair key, so it can fail this test, which comes after the second draw.
        for (at, by) in [(0, 1), (32, 1), (64, 1), (96, 1), (128, 1), (128, 64)] {
            let below = (32..32 * usize::from(run.i)).contains(&at);
            assert_eq!(load(at, by), Some(if below { Abort::Nobody } else { Abort::Fault }), "byte {at}");
            for n in 1..9 {
                crate::hooks::strike(n);
                assert_eq!(load(at, by), Some(Abort::Fault), "byte {at}");
            }
            crate::hooks::strike(0);
        }
    }
}

fn load_refuses_a_draw_beyond_the_last_whose_image_is_listed(row: Row) {
    let (mut relay, runs, messages) = second_round(&row);
    let (runs, third) = forward(runs, &relay.round(&messages).unwrap());
    let (mut runs, fourth) = forward(runs, &relay.round(&third).unwrap());
    let mut run = runs.remove(1);
    run.take(&concat(&fourth)).unwrap();
    for (r, want) in [(63, None), (64, Some(Abort::Fault))] {
        let (mut m, mut secret) =
            (Made::new(&run.run.d, run.run.view(), &run.run.public).unwrap(), run.secret());
        let set = piece::others(3, 2);
        let key = piece::piece_key(&row, &secret.0[96..128], &m.sid, &set);
        let image =
            piece::image(&m.g.a, &piece::draw(&row, &piece::shape(&row), &key.0, &m.sid, &set, r).unwrap().0);
        for l in 0..row.k2() {
            m.g.images[1][l] = mldsa::encode::unpack(&image.0, 736 * l, 23);
        }
        secret.0[128] = r;
        assert_eq!(recover::load(m, 2, &secret.0).err(), want);
    }
}

/// Party 1 lists a false identifier for its pair with party 2, which then names no fault of its own. On data that it
/// has certified, the same test finds one.
fn a_false_identifier_from_below_is_a_fault_at_the_recovery_alone(row: Row) {
    for change in [0, 1] {
        let (mut relay, runs, messages) = second_round(&row);
        let (mut runs, mut third) = forward(runs, &relay.round(&messages).unwrap());
        third[0][3 * 64] ^= change;
        runs[0].mine = Wiped::new(third[0][..third[0].len() - 2 * KEM].to_vec());
        runs[0].guard = runs[0].waiting();
        let (mut runs, fourth) = forward(runs, &relay.round(&third).unwrap());
        let replies = relay.round(&fourth).unwrap();
        let sign = |(run, reply): (&mut KeyGen, &Vec<u8>)| {
            run.take(reply).unwrap();
            let gid = key_name(&run.run.d.pid, run.run.view(), &run.run.public);
            let boxed = recover::close_box(&run.seed.0, &gid, run.i, &run.secret().0);
            let sig = identity_sign(&run.seed.0, b"certify", &certified(&gid, run.i, &boxed), &[0; 32]);
            join(&boxed, &sig.unwrap())
        };
        let signed: Vec<_> = runs.iter_mut().zip(&replies).map(sign).collect();
        assert_eq!(runs[1].certify().err(), (change == 1).then_some(Abort::Nobody));
        let (d, data) = (runs[1].run.d.bytes.clone(), relay.finish(&signed).unwrap());
        assert_eq!(recover::recover(&[2; 32], &d, &data).err(), (change == 1).then_some(Abort::Fault));
        assert!(recover::recover(&[3; 32], &d, &data).is_ok());
    }
}

/// A limit: parties 1 and 2 repeat their fresh bytes, and party 3 changes its own identifier in round 3.
fn a_replay_can_give_one_piece_a_second_name(row: Row) {
    let play = |change: u8| {
        let (mut relay, runs, messages) = second_round(&row);
        let (mut runs, mut third) = forward(runs, &relay.round(&messages).unwrap());
        third[2][0] ^= change;
        runs[2].mine = Wiped::new(third[2].clone());
        runs[2].guard = runs[2].waiting();
        let (mut runs, fourth) = forward(runs, &relay.round(&third).unwrap());
        let (run, reply) = (runs.remove(0), concat(&fourth));
        let (sid, seed) = (run.run.sid, run.piece_seed().0.to_vec());
        let Ok(Next::Certified(done)) = run.reply(&reply) else { panic!("the run certifies") };
        (sid, seed, done.release()[..32].to_vec())
    };
    let (first, again, changed) = (play(0), play(0), play(1));
    assert!(first == again && first.0 == changed.0 && first.1 == changed.1 && first.2 != changed.2);
}

fn the_rest_is_the_piece_and_the_answer_is_its_first_part_rounded_down(row: Row) {
    let (mut relay, runs, messages) = second_round(&row);
    let (runs, third) = forward(runs, &relay.round(&messages).unwrap());
    let (mut runs, fourth) = forward(runs, &relay.round(&third).unwrap());
    let mut run = runs.remove(2);
    run.take(&concat(&fourth)).unwrap();
    let m = Made::new(&run.run.d, run.run.view(), &run.run.public).unwrap();
    let s = recover::load(m, 3, &run.secret().0).unwrap();
    let x = s.form(7).unwrap();
    assert!(x.rest.0.len() == row.both() && x.answer.0.len() == row.l1());
    assert!((0..row.l1()).all(|l| x.answer.0[l].map(i64::from) == x.rest.0[l].map(|v| v.div_euclid(1024))));
    for (part, r) in [(&x.rest.0[..row.l1()], row.x1), (&x.rest.0[row.l1()..], row.x2)] {
        let mean = part.concat().iter().map(|&v| (v * v) as f64).sum::<f64>() / (256 * part.len()) as f64;
        assert!((mean / r as f64 - 1.0).abs() < 0.15);
    }
}

fn a_box_opens_under_its_seed_key_and_party_alone(_row: Row) {
    let (secret, seed, gid) = ([9; 129], [1; 32], [2; 64]);
    let boxed = recover::close_box(&seed, &gid, 2, &secret);
    let open =
        |seed: &Key, gid: &Digest, i, b: &[u8]| recover::open_box(seed, gid, i, b).map(|x| x.0.to_vec());
    assert!(open(&seed, &gid, 2, &boxed) == Ok(secret.to_vec()) && boxed[..129] != secret);
    assert!(open(&[3; 32], &gid, 2, &boxed).is_err() && open(&seed, &[3; 64], 2, &boxed).is_err());
    assert_eq!(open(&seed, &gid, 1, &boxed), Err(Abort::Fault));
    for at in [0, 128, 129, 192] {
        let mut other = boxed.clone();
        other[at] ^= 1;
        assert_eq!(open(&seed, &gid, 2, &other), Err(Abort::Fault));
    }
}

fn two_draws_differ_at_one_place_or_at_two(row: Row) {
    let a = vec![[0; 256]; row.l1()];
    assert!(recover::equal(&a, &a));
    for second in [0, 1] {
        let mut b = a.clone();
        (b[0][0], b[1][9]) = (1, second);
        assert!(!recover::equal(&a, &b));
    }
}

pub const ALL: &[(&str, OnRow)] = &[
    ("two_draws_differ_at_one_place_or_at_two", two_draws_differ_at_one_place_or_at_two),
    ("a_box_opens_under_its_seed_key_and_party_alone", a_box_opens_under_its_seed_key_and_party_alone),
    (
        "a_signed_entry_with_a_false_key_or_coin_names_its_signer",
        a_signed_entry_with_a_false_key_or_coin_names_its_signer,
    ),
    ("a_fault_in_a_run_that_waits_is_seen", a_fault_in_a_run_that_waits_is_seen),
    ("a_fault_in_the_first_byte_of_a_list_is_seen", a_fault_in_the_first_byte_of_a_list_is_seen),
    ("the_search_ends_after_64_draws", the_search_ends_after_64_draws),
    (
        "a_draw_that_fails_its_sample_is_followed_by_another_that_takes_no_old_tally",
        a_draw_that_fails_its_sample_is_followed_by_another_that_takes_no_old_tally,
    ),
    ("an_image_with_a_value_of_q_or_more_ends_the_run", an_image_with_a_value_of_q_or_more_ends_the_run),
    ("load_tests_each_part_of_the_secret", load_tests_each_part_of_the_secret),
    (
        "load_refuses_a_draw_beyond_the_last_whose_image_is_listed",
        load_refuses_a_draw_beyond_the_last_whose_image_is_listed,
    ),
    (
        "a_false_identifier_from_below_is_a_fault_at_the_recovery_alone",
        a_false_identifier_from_below_is_a_fault_at_the_recovery_alone,
    ),
    ("a_replay_can_give_one_piece_a_second_name", a_replay_can_give_one_piece_a_second_name),
    (
        "the_rest_is_the_piece_and_the_answer_is_its_first_part_rounded_down",
        the_rest_is_the_piece_and_the_answer_is_its_first_part_rounded_down,
    ),
];

/// The secrets of a run between two rounds, with those that the round in hand formed and dropped.
pub fn secrets(k: &KeyGen) -> crate::session::units::Named {
    let set = k.row().set;
    let mut out = vec![("run", k.root.0.to_vec()), ("role", k.role.0.to_vec())];
    out.push(("identity seed", hk(b"identity").part(&k.seed.0[..]).secret::<32>().0.to_vec()));
    out.extend([("root", k.own_root().0.to_vec()), ("seed of the piece", k.piece_seed().0.to_vec())]);
    out.push(("own key", recover::own_key(set, &k.own_root().0[..]).0.to_vec()));
    out.push(("coin of a signature", k.draw(b"sig").secret::<32>().0.to_vec()));
    out.extend([&k.lower.0, &k.upper.0].iter().flat_map(|x| x.chunks(32)).map(|x| ("pair key", x.to_vec())));
    if k.run.round >= 2 {
        out.push(("dz", k.dz.0.to_vec()));
    }
    if k.run.round == 3 {
        let key = piece::piece_key(k.row(), &k.piece_seed().0[..], &k.run.sid, &k.set());
        out.push(("key of the piece", key.0.to_vec()));
        for j in k.i + 1..k.run.d.t() + 1 {
            let ek = &k.run.entry(2, j)[..KEM];
            let coins: Wiped<Key> = k.draw(b"m").word(j).part(ek).secret();
            let (ct, key) = ext::encaps(ek, &coins.0);
            let ps = pair_secret(&key.0, &k.run.views[2], k.i, j, &ct);
            out.extend([("coins", coins.0.to_vec()), ("shared key", key.0.to_vec())]);
            out.push(("given", hk(b"give").part(&ps.0[..]).secret::<64>().0.to_vec()));
            out.push(("secret of a pair", ps.0.to_vec()));
        }
    }
    out
}
/// The secrets of the certification, on a twin of the run that takes the last reply: the coin of the signature and
/// the pad of the box.
pub fn last_secrets(mut k: KeyGen, reply: &[u8]) -> crate::session::units::Named {
    k.take(reply).unwrap();
    let gid = Made::new(&k.run.d, k.run.view(), &k.run.public).unwrap().g.gid;
    let (secret, coin) = (k.secret(), k.draw(b"sig").secret::<32>());
    let pad = recover::close_box(&k.seed.0, &gid, k.i, &secret.0);
    let pad = pad.iter().zip(&secret.0[..32]).map(|(a, b)| a ^ b).collect();
    vec![("coin of a signature", coin.0.to_vec()), ("pad of the box", pad)]
}

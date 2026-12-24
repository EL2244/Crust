//! Key generation under repeated bytes, copied runs and restarts. A copy is a new process on the old bytes and the
//! recorded replies. A good party starts on new bytes, or runs once: where a play starts it twice on equal bytes, it
//! gets equal replies in both runs, or its first messages past round 1 are dropped unread.
use attacks_pingo::keys::*;
use attacks_pingo::{expect, forges, say};
use harness::seed::fixed;
use pingo::bound::Form;
use pingo::hash::number;
use pingo::{Abort, keygen, params};
use rayon::prelude::*;

const FORMS: [Option<Form>; 3] = [None, Some(Form::Bound), Some(Form::Late)];

fn small(form: Option<Form>) -> (Setting, Vec<Bytes>) {
    let hosts = hosts("repeats", 5);
    (Setting::new(params::row(5, 5, 3).unwrap(), form, &hosts), hosts)
}

/// A run with these cheaters at the first places.
fn beside(s: &Setting, hosts: &[Bytes], c: &[Cheater], fresh: &dyn Fn(usize) -> Bytes, lie: Lie) -> Tape {
    let seat =
        |i: usize| c.get(i).map_or(Seat::Honest(hosts[i], fresh(i)), |c| Seat::Corrupt(Box::new(c.clone())));
    run(s, (0..hosts.len()).map(seat).collect(), lie)
}

#[test]
fn all_repeat_and_nobody_is_corrupt() {
    cases(&FORMS, |&form| {
        let (s, hosts) = small(form);
        let key = |good| faithful(&s, &hosts, &[], &|i| [u8::from(i == good); 64]).kid(0);
        let same = [key(5) == key(5), key(5) == key(4)];
        let [all, one] = same.map(yes);
        let line =
            format!("{}, the same key again: if all repeat {all}, if party 4 has new bytes {one}", s.name());
        (line, same == [true, false])
    });
}

/// Party 0 is corrupt and has seen a whole run. In the second run it keeps its coin and seeds, and so the name, and
/// gives what cancels the recorded contributions of the others.
#[test]
fn a_planted_key() {
    cases(&both(&FORMS), |&(form, all)| {
        let (s, hosts) = small(form);
        let one = faithful(&s, &hosts, &[0], &|_| [0; 64]);
        let (r, own) = (Record::read(one.record(0)), own_key("planted"));
        let seen = opened(&r.sid, &one.replies[2][0], &one.replies[3][0]);
        let mut c = Cheater::new(&s, 0, &hosts[0], &[0; 64]);
        c.gives = Gives::Bytes(cancel(&seen[1..], &keygen::image_of(&r.rho, &own).concat()));
        let two = beside(&s, &hosts, &[c], &|i| [u8::from(i == 4 && !all); 64], &mut |_, _, _| true);
        let forged = two.certified(&s, 1).map(|g| forges(&g.public.pk, &first(&own)));
        let named = s.verify(&one.kid(1), two.record(1), two.certificate()).err();
        let who = if all { "all honest parties repeat" } else { "party 4 has new bytes" };
        let [made, forgery, taken] = [forged.is_some(), forged == Some(true), named.is_none()].map(yes);
        let line = format!(
            "{}, {who}: certified {made}; a forgery {forgery}; taken under the first kid {taken}",
            s.name()
        );
        (line, forged == Some(all) && named == Some(Abort::Refused))
    });
}

/// The least number from 1 on that passes.
fn least(passes: impl Fn(u64) -> bool + Sync) -> u64 {
    let found = (1..u32::MAX).into_par_iter().by_exponential_blocks().find_first(|&x| passes(x.into()));
    found.unwrap().into()
}

/// Whether the first bits / 2 bits of rho and of the salt are zero.
fn zeros(rho: &[u8], salt: &[u8], bits: u32) -> bool {
    [rho, salt].iter().all(|x| u32::from_le_bytes(x[..4].try_into().unwrap()).trailing_zeros() >= bits / 2)
}

/// Party 0 is corrupt. Copies from after round 1 answer round 2 on a first name, which opens the coins. The cheater
/// then tries coins of its own until the toss on the new name suits it, and the parties run on this name. Each bit
/// of rho or of the salt doubles the tries.
#[test]
fn a_cheater_picks_matrix_and_salt() {
    cases(&both(&FORMS), |&(form, all)| {
        let (s, hosts) = small(form);
        let mut c = Cheater::new(&s, 0, &hosts[0], &[0; 64]);
        let one = beside(&s, &hosts, &[c.clone()], &|_| [0; 64], &mut |at, _, sent| {
            if !all && at == At::Sent(2) {
                sent[4].fill(0);
            }
            at != At::Reply(2)
        });
        let (cms, coins) = (&one.replies[0][0][64..320], &one.replies[1][0][64..320]);
        let cm = |i, coin: &[u8]| hash("key-coin", &[&s.did, &number(i), coin]).digest64();
        let shown =
            (1..5).filter(|&i| cm(i, &coins[64 * i - 64..64 * i]) == cms[64 * i - 64..64 * i]).count();
        let coin = |search: u64, x: u64| hash("try", &[&search.to_le_bytes(), &x.to_le_bytes()]).digest64();
        let suits = |coin: [u8; 64], bits| {
            let sid = hash("key-view", &[&s.did, &cm(0, &coin), cms]).digest64();
            let toss = hash("key-toss", &[&sid, &coin, coins]).digest64();
            zeros(&toss[..32], &toss[32..], bits)
        };
        let tries = |search, bits| least(|x| suits(coin(search, x), bits));
        let mean = |bits, count| (1..count + 1).map(|k| tries(k, bits)).sum::<u64>() / count;
        let (x, means) = (tries(0, 18), all.then(|| [mean(6, 256), mean(12, 64)]));
        c.coin = coin(0, x);
        let two = beside(&s, &hosts, &[c], &|_| [0; 64], &mut |_, _, _| true);
        let r = Record::read(two.record(1));
        let fixed = two.certified(&s, 1).map(|_| zeros(&r.rho, &r.salt, 18));
        let who = if all { "all honest parties are copied" } else { "party 4 is good" };
        let more =
            means.map_or(String::new(), |[a, b]| format!("; tries in the mean {a} for 6 bits, {b} for 12"));
        let (name, made, set) = (s.name(), yes(fixed.is_some()), yes(fixed == Some(true)));
        let line = format!(
            "{name}, {who}: {shown} of 4 coins show; {x} tries; certified {made}; 18 bits set {set}{more}"
        );
        let near = means.is_none_or(|[a, b]| (48..80).contains(&a) && (2700..5500).contains(&b));
        (line, fixed == Some(all) && (shown == 4) == all && near)
    });
}

/// 5 of 7 with five active. Parties 0 and 1 are corrupt and hold the first seed beside party 2 alone. Once the coins
/// have opened, the dealer picks another seed under the salt and hands it to a copy of party 2. The others run once.
/// In the control party 2 runs once too and has taken the first parcel, so the seed that was found cannot be handed on.
#[test]
fn a_dealer_picks_a_seed_after_the_salt() {
    cases(&both(&FORMS), |&(form, hit)| {
        let hosts = hosts("late seed", 7);
        let s = Setting::new(params::row(5, 7, 5).unwrap(), form, &hosts);
        let mut c = [0, 1].map(|i| Cheater::new(&s, i, &hosts[i], &[0; 64]));
        let one = beside(&s, &hosts, &c, &|_| [0; 64], &mut |at, _, _| at != At::Reply(2));
        let sid = s.sid(&one.replies[0][0]);
        let salt = s.toss(&sid, &one.replies[1][0]).1;
        let suits = |seed| s.sum(&sid, &salt, &[(7, seed)].into())[..12].iter().all(|&x| x > 0);
        let x = least(|x| suits(fixed("seed", x)));
        if hit {
            c[0].held.insert(7, fixed("seed", x));
        }
        let two = beside(&s, &hosts, &c, &|_| [0; 64], &mut |_, _, _| true);
        let mut good = if hit { 3..7 } else { 2..7 };
        assert!(good.all(|j| one.replies[0][j] == two.replies[0][j]), "the good parties run once");
        let picked = two.certified(&s, 2).map(|_| suits(s.read(&two.stored[2])[&7]));
        let who = if hit { "party 2 is copied" } else { "party 2 is good and keeps its first seed" };
        let (name, made, chosen) = (s.name(), yes(picked.is_some()), yes(picked == Some(true)));
        let line = format!(
            "{name}, {who}: {x} seeds tried; certified {made}; 12 signs of the piece chosen {chosen}"
        );
        (line, picked == Some(hit))
    });
}

/// Nobody is corrupt, and all bytes are new. The coordinator ends each run whose matrix, or whose t, does not suit it.
/// The count takes in the few runs that the key check ends.
#[test]
#[ignore = "about three minutes on four cores"]
fn restarts_set_bits_of_the_key() {
    let (s, hosts) = small(None);
    let runs = |search: u64, bits: u32, on_t: bool| {
        let found = (1..).find_map(|x: u64| {
            let seats =
                hosts.iter().map(|h| Seat::Honest(*h, fixed("restart", (search << 32) + x))).collect();
            let t = run(&s, seats, &mut |at, t, replies| {
                let sid = || s.sid(&t.replies[0][0]);
                let record = |sds| s.record(&sid(), &s.toss(&sid(), &t.replies[1][0]), &t.replies[2][0], sds);
                match at {
                    At::Reply(2) if !on_t => s.toss(&sid(), &replies[0]).0[0].trailing_zeros() >= bits,
                    At::Reply(4) if on_t => Record::read(&record(&replies[0])).t[0].trailing_zeros() >= bits,
                    _ => true,
                }
            });
            t.certified(&s, 0).map(|_| (x, Record::read(t.record(0))))
        });
        let (x, r) = found.unwrap();
        expect(if on_t { r.t[0].trailing_zeros() } else { r.rho[0].trailing_zeros() } >= bits);
        x
    };
    for (row, bits, count, on_t) in [(0, 2, 40, false), (1, 5, 12, false), (2, 2, 32, true)] {
        let all: u64 = (0..count).into_par_iter().map(|k| runs(100 * row + k, bits, on_t)).sum();
        let (what, mean) = (if on_t { "t" } else { "rho" }, all as f64 / count as f64);
        say!("{bits} bits of {what} set in {count} certified keys, after {mean:.1} runs in the mean");
        expect((0.65..1.5).contains(&(mean / f64::from(1 << bits))));
    }
}

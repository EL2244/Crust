//! Own seeds of key generation that leak, repeat or follow from a known source. V is the honest party that the
//! adversary aims at, L the other honest party and C the corrupt one, which runs the network and cannot sign for L.
//! A party that starts again on its old seed and clock also stands for a copy of its state.
use attacks_nunatak::group::{Host, ROLES, batch, session};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::runs::{Opened, Run, Sent, Setting, Start, Whole, piece};
use attacks_nunatak::wire::{self, Pairs};
use attacks_nunatak::{judge, pair_keys, report};
use harness::seed::Seeds;
use nunatak::keygen::{self, Keygen, S1_LEN, Share};
use nunatak::{Abort, Roles};

const NUMBERINGS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

fn generation() -> Setting {
    Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/seeds"))
}

fn signs(share: &Share, pairs: &Pairs) -> bool {
    judge::signs(share.pk(), &pairs.key()[..S1_LEN])
}

fn count(name: &str, wins: impl Iterator<Item = bool>, expected: &str) {
    let wins: Vec<bool> = wins.collect();
    report(name, &format!("{} of {}", wins.iter().filter(|&&w| w).count(), wins.len()), expected);
}

#[test]
fn an_own_seed_gives_the_secrets_of_the_share() {
    let s = generation();
    let Opened { heard, run, sent, .. } = s.opened([(1, 1); 3]);
    let (shares, record) = run.recorded(sent);
    let whole = |p: usize, draw: u64| {
        let pairs = heard.pairs_of(&[(p, s.own(p, draw))]);
        let held = |j: usize| [&shares[p].s1()[j][..], &shares[p].s2()[j]].concat();
        let sealed = |j: usize| keygen::seal(&shares[p].salts()[j], &shares[p].s1()[j], &shares[p].s2()[j]);
        let piece =
            |j| piece(&pairs, ROLES, j, &record) == held(j) && pairs.seal(j, &held(j)) == sealed(j).unwrap();
        let last = pairs.opened(8, (p + 1) % 3, p, &record[6][(p + 1) % 3][p]);
        pairs.keys == *shares[p].keys()
            && (0..3).all(|j| j == p || piece(j))
            && last[64..] == *shares[p].seal()
    };
    count(
        "the seed of the run gives pair keys, pieces, salts and piece hash",
        (0..3).map(|p| whole(p, 1)),
        "3 of 3",
    );
    count("the seed of another run gives them", (0..3).map(|p| whole(p, 2)), "0 of 3");
}

/// The adversary knows the fresh seeds of the parties that are hit. It tries zero for the lasting secret, and the true
/// one where it knows this too. A corrupt party adds the two pair keys of its share.
#[test]
fn a_known_source() {
    let s = generation();
    let Opened { heard, run, sent, .. } = s.opened([(1, 1); 3]);
    let shares = run.carried(sent).unwrap();
    let guess = |i: usize| (i, wire::own_seed(s.job, i, &s.links.keys, &s.fresh(i, 1), &[0; 32]));
    let beside = |seed, [v, l, c]: [usize; 3]| {
        let mut pairs = heard.pairs_of(&[seed]);
        (pairs.keys[v], pairs.keys[l]) = (shares[c].keys()[v], shares[c].keys()[l]);
        signs(&shares[v], &pairs)
    };
    let one = |n: [usize; 3]| beside(guess(n[1]), n);
    count("one source known, beside a corrupt party, key", NUMBERINGS.into_iter().map(one), "0 of 6");
    let two = |v: usize| signs(&shares[v], &heard.pairs_of(&[guess((v + 1) % 3), guess((v + 2) % 3)]));
    count("two sources known, nobody corrupt, key", (0..3).map(two), "0 of 3");
    let both = |n: [usize; 3]| one(n) || beside((n[1], s.own(n[1], 1)), n);
    count("source and lasting secret known, key", NUMBERINGS.into_iter().map(both), "6 of 6");
}

fn starts([v, l, c]: [usize; 3], at: [Start; 3]) -> [Start; 3] {
    let mut out = [(0, 0); 3];
    (out[v], out[l], out[c]) = (at[0], at[1], at[2]);
    out
}

/// V on a given start takes the recorded messages of rounds 0 and 1.
fn replayed(s: &Setting, old: &Opened, v: usize, start: Start) -> Result<(Keygen, Vec<u8>), Abort> {
    s.checked(v, s.bind(v, s.start(v, start).0, &old.heard.hello).0, &old.signed)
}

/// The own seed of L at draw 1 has leaked. The lines count the numberings in which V keeps a key under which the
/// adversary signs. In the first case it takes a new value for the pair key that V lacks. Where V runs alone, no
/// message of L after round 1 is used. The first and the last case meet V in the same state.
#[test]
fn four_cases_of_a_leaked_seed_in_a_generation() {
    let s = generation();
    let old = s.opened([(1, 1); 3]);
    let known = |run: &Opened, [_, l, c]: [usize; 3], draw| {
        run.heard.pairs_of(&[(l, s.own(l, 1)), (c, s.own(c, draw))])
    };
    let led = |pairs: Pairs, v: usize, state: Keygen| {
        Whole::new(&pairs, ROLES).lead(v, state).is_ok_and(|share| signs(&share, &pairs))
    };
    let first = |n: [usize; 3]| {
        let (mut pairs, state) = (known(&old, n, 1), replayed(&s, &old, n[0], (1, 1)).unwrap().0);
        let old_key = pairs.key();
        pairs.keys[n[0]] = [9; 32];
        pairs.key() != old_key && led(pairs, n[0], state)
    };
    count("V repeats seed and clock, a new key", NUMBERINGS.into_iter().map(first), "6 of 6");
    let alone = |at: [Start; 3]| {
        move |n: [usize; 3]| {
            let mut new = generation().opened(starts(n, at));
            let state = new.run.remove(n[0]).unwrap();
            led(known(&new, n, at[2].0), n[0], state)
        }
    };
    let second = alone([(2, 2), (1, 1), (2, 2)]);
    count("L repeats seed and clock and signs a new run, key", NUMBERINGS.into_iter().map(second), "6 of 6");
    let live = |at: [Start; 3]| {
        move |n: [usize; 3]| {
            let new = generation().opened(starts(n, at));
            let pairs = known(&new, n, 2);
            signs(&new.run.carried(new.sent).unwrap()[n[0]], &pairs)
        }
    };
    let third = live([(2, 2), (1, 2), (2, 2)]);
    count("the fresh seed of L repeats at a later clock, key", NUMBERINGS.into_iter().map(third), "6 of 6");
    let fourth = alone([(1, 1); 3]);
    count("L stops after round 1 and V waits, key", NUMBERINGS.into_iter().map(fourth), "6 of 6");

    let refused = |n: [usize; 3]| {
        [(2, 2), (1, 2), (2, 1)].iter().all(|&at| replayed(&s, &old, n[0], at).err() == Some(Abort::Order))
    };
    count("control: old messages refused at a new start of V", NUMBERINGS.into_iter().map(refused), "6 of 6");
    count("control: a new seed at L, V alone, key", NUMBERINGS.into_iter().map(alone([(2, 2); 3])), "0 of 6");
    count("control: a new seed at L, all live, key", NUMBERINGS.into_iter().map(live([(2, 2); 3])), "0 of 6");
}

/// Only a secret of ML-KEM has leaked: the shared secret of V and L in the old run, or the decapsulation key of a
/// lower L for V.
#[test]
fn a_leaked_secret_of_ml_kem() {
    let s = generation();
    let old = s.opened([(1, 1); 3]);
    let with = |run: &Opened, [v, l, c]: [usize; 3], draw, secret| {
        let own = s.own(c, draw);
        run.heard.pairs(&[(l, run.heard.secret(&own, c, v)), (v, run.heard.secret(&own, c, l)), (c, secret)])
    };
    let shared = |n: [usize; 3]| {
        let pairs = with(&old, n, 1, old.heard.secret(&s.own(n[1], 1), n[1], n[0]));
        let state = replayed(&s, &old, n[0], (1, 1)).unwrap().0;
        Whole::new(&pairs, ROLES).lead(n[0], state).is_ok_and(|share| signs(&share, &pairs))
    };
    count("a shared secret, V repeats seed and clock, key", NUMBERINGS.into_iter().map(shared), "6 of 6");
    let lower = || NUMBERINGS.into_iter().filter(|n| n[1] < n[0]);
    let key = |draw: u64| {
        move |n: [usize; 3]| {
            let (s, [v, l, _]) = (generation(), n);
            let leaked = wire::decapsulation_seed(&s.own(l, 1), v);
            let new = s.opened(starts(n, [(2, 2), (draw, 2), (2, 2)]));
            let pairs = with(&new, n, 2, new.heard.decapsulated(&leaked, l, v));
            signs(&new.run.carried(new.sent).unwrap()[v], &pairs)
        }
    };
    count("a decapsulation key, the fresh seed of L repeats, key", lower().map(key(1)), "3 of 3");
    count("control: a new seed at L, key", lower().map(key(2)), "0 of 3");
}

/// V repeats seed and clock, so the old name passes again. The adversary replays the old messages, and sends another
/// piece hash in the names of both peers. In the control the seed that it holds is not that of the old run.
#[test]
fn an_import_that_runs_again_keeps_a_false_piece_hash() {
    let s = Setting::import(Seeds::Fixed("attacks-nunatak/seeds/import"));
    let old = s.opened([(1, 1); 3]);
    let Opened { run, sent, .. } = s.opened([(1, 1); 3]);
    let (shares, record) = run.recorded(sent);
    for (draw, name, expected) in
        [(1, "a false piece hash kept", "6 of 6"), (2, "the same on another seed", "0 of 6")]
    {
        let play = |[v, l, c]: [usize; 3]| {
            let pairs = old.heard.pairs_of(&[(l, s.own(l, draw)), (c, s.own(c, 1))]);
            let mut alone = [None, None, None];
            alone[v] = Some(replayed(&s, &old, v, (1, 1)).unwrap());
            let (run, sent) = Run::new(s.job, alone);
            let network = |step: usize, sent: &mut Sent| {
                *sent = record[step - 2].clone();
                for from in [l, c].into_iter().filter(|_| step == 3) {
                    let echo = &pairs.opened(3, from, v, &sent[from][v])[..64];
                    sent[from][v] = pairs.sealed(3, from, v, &[], &[echo, &[7; 64]].concat());
                }
            };
            let ended = run.rest(sent, network).unwrap()[v].take().unwrap();
            ended.is_ok_and(|share| *share.seal() == [7; 64] && shares[v].seal() != share.seal())
        };
        count(name, NUMBERINGS.into_iter().map(play), expected);
    }
}

/// The fresh seed of L repeats at a later clock in an import, and all three finish it. C asks V or L to deal with no
/// word from the other signer, or it deals and reads one signature. In the control L draws a new seed.
#[test]
fn an_imported_key_falls_to_three_pair_keys() {
    let s = Setting::import(Seeds::Fixed("attacks-nunatak/seeds/import"));
    let n @ [v, l, c] = [0, 1, 2];
    for (draw, expected) in [(1, "key, key, key"), (2, "Mac, Mac, no key")] {
        let new = s.opened(starts(n, [(2, 2), (draw, 2), (2, 2)]));
        let third = new.heard.pairs_of(&[(l, s.own(l, 1))]).keys[c];
        let shares = new.run.carried(new.sent).unwrap();
        let (insider, mut hosts) = (Insider::new(&shares[c]), Host::all(&shares, s.seeds));
        let mut outcomes = Vec::new();
        for (dealer, first) in [(v, l), (l, v)] {
            let roles = Roles { dealer, first, second: c };
            let request = pair_keys::request(&insider.public.tr, roles, &third, &insider.pair[roles.b()]);
            outcomes.push(match hosts[dealer].party.deal(roles, &request) {
                Ok(reply) => {
                    let s1 = pair_keys::from_key_tags(&insider, roles, &third, &request, &reply);
                    judge::key(&insider.pk, s1.as_deref()).to_string()
                }
                Err(why) => format!("{why:?}"),
            });
        }
        let plan = hosts[v].party.plan(ROLES, 32);
        let request = batch(&mut hosts, plan).unwrap().remove(2);
        let mut approval = hosts[l].party.approve(ROLES, b"", b"approved").unwrap();
        let ended = session(&mut hosts, ROLES, &mut approval, b"approved", 1).unwrap();
        let pair = [insider.pair[v], insider.pair[l], third];
        let s1 =
            pair_keys::from_a_signature(&pair, &insider.pk, &request, &ended.sent, &ended.signature.unwrap());
        outcomes.push(judge::key(&insider.pk, s1.as_deref()).to_string());
        report(&format!("V deals, L deals, C deals; draw {draw} at L"), &outcomes.join(", "), expected);
    }
}

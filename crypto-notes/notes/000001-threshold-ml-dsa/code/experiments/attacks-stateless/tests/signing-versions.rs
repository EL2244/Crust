//! A second version of the rules on the same stored keys (proofs/stateless-four.md, sections 2, 5 and 8). The switch
//! of fault.rs turns the code that runs to the new version. As built there is one version, and it does nothing.
mod signing;
use attacks_stateless::algebra::{forges, polys, solve};
use attacks_stateless::cheater::{Pass, forges_by_seven, held, with_s2_piece};
use attacks_stateless::fault::arm;
use attacks_stateless::session::{Seat, Stop};
use attacks_stateless::{report, roomy};
use mldsa::Poly;
use mldsa::ring::{add, from_signed, mul, multiply, sub};
use nunatak_stateless::bytes::Code;
use nunatak_stateless::link::{Given, Kind, Proof, Reply, Request};
use nunatak_stateless::oracle::{item_mask, lasting};
use nunatak_stateless::params::Q;
use nunatak_stateless::party::Party;
use nunatak_stateless::tags::{Chi, expect};
use signing::common::{coordinator, four_triples};
use signing::{Game, J, drive, list};

/// The values of the switch: the new code under its own version tag, and under the tag of the old one.
const NEW: u64 = 2;
const NEW_UNTAGGED: u64 = 3;

/// A party on the new code, beside others on the old one. It is sent the whole session in each round, so that no view
/// of the old code reaches it in a request.
struct New(Party, Option<Request>);

impl Seat for New {
    fn answer(&mut self, request: &Request, m: &[u8], early: &[Option<Reply>; 3]) -> Result<Reply, Stop> {
        match (request, &mut self.1) {
            (Request::Start(s, given), whole) => {
                *whole = Some(Request::Replay(s.clone(), given.clone(), vec![]))
            }
            (Request::Next(_, d), Some(Request::Replay(_, _, all))) => all.push(d.clone()),
            _ => panic!("no session"),
        }
        arm(NEW);
        let reply = Seat::answer(&mut self.0, self.1.as_ref().expect("a session"), m, early);
        arm(0);
        reply
    }
}

/// A session needs three parties on one version: here the cheater and old copies of parties 0 and 2.
#[test]
fn copies_of_the_older_version_sign_again() {
    roomy(|| {
        let mut game = Game::new();
        let first = game.calm([0, 1, 2], (Kind::Nonces, &[(0, 0)]), Default::default(), None);
        let mut sign = |version: u64, stored: bool| {
            arm(version);
            let order = vec![[0, J, 2], [J, 2, 3], [2, 3, 0], [3, 0, J]];
            let mut c = coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, order).unwrap();
            for p in [1, 2].into_iter().filter(|_| stored) {
                let Given { fact, proof: Proof::Cookie(cookie) } = first.cookies(p).remove(0) else {
                    panic!()
                };
                c.file_cookie(p, fact, cookie);
            }
            let sig = drive(&mut game.w.parties, &mut c, &game.m, |_, _, answer| answer);
            arm(0);
            let sig = sig.filter(|s| harness::stock::verifies(&game.w.pk, b"", b"message", s));
            (sig.expect("a valid signature"), c.counts().failed_triples)
        };
        let (old, new) = (sign(0, false).0, sign(NEW, false).0);
        let outcome = format!("valid signatures {}", 1 + usize::from(old != new));
        report("one message under two versions", &outcome, "valid signatures 1");
        let (sig, failed) = sign(NEW, true);
        let outcome = format!("failed triples {failed}, same signature {}", sig == new);
        report("stored reports of the older version", &outcome, "failed triples 0, same signature true");
        let mixed = game.round(&mut New(game.party(2), None), [0, J, 2], 1, None).0;
        report("one old copy beside the cheater", &mixed.end(), "no refusal");
    })
}

/// c(1 / X), so that the inner product of a with c s is that of adjoint(c) a with s.
fn adjoint(c: &Poly) -> Poly {
    core::array::from_fn(|k| if k == 0 { c[0] } else { sub(0, c[256 - k]) })
}

/// The least number of attempts, up to all, whose nine equations each fix the unknowns.
fn least(rows: &[Vec<u32>], unknowns: usize) -> Option<(usize, Vec<Poly>)> {
    let from = unknowns.div_ceil(9);
    (from..=rows.len() / 9).take(3).find_map(|n| Some((n, polys(&solve(rows[..9 * n].to_vec(), unknowns)?))))
}

/// The cheater is E1, and so the verifier of the tags of step 6, on 64 attempts of each of three messages. It holds
/// the seed of chi, and draws chi by the old code and by the new one.
#[test]
#[ignore = "runs by its variants"]
fn tags_of_the_older_version() {
    roomy(|| {
        let mut game = Game::new();
        let (seed, kd, rules) = (game.j.seeds[2], game.w.kd, game.j.rules);
        let (old, masks) = lasting(&seed, &kd, rules, J as u32);
        arm(NEW);
        let new = lasting(&seed, &kd, rules, J as u32).0;
        let gap = polys(&(0..old.len()).map(|i| mul(Q - 16, sub(old[i], new[i]))).collect::<Vec<u32>>());
        let chi = Chi::from_values(new);
        // The same equations on s1, by s2 = t - A s1: block (r, j) is the sum over p of adjoint(A_pj) gap_rp.
        let (mut t, mut on_s1) = ([[0; 256]; 6], vec![[0; 256]; 45]);
        mldsa::encode::pk_decode(mldsa::Set::MlDsa65, &game.w.pk, &mut t);
        let rest: Vec<u32> = (0..1536)
            .map(|i| add(t[i / 256][i % 256] << 13, from_signed(game.j.t0[i])))
            .zip(held(&game.j)[5..].as_flattened())
            .map(|(t, s)| sub(t, *s))
            .collect();
        for j in 0..5 {
            let (mut unit, mut column) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[j][0] = 1;
            game.j.public.a.times(&unit, &mut column);
            for (r, p) in (0..9).flat_map(|r| (0..6).map(move |p| (r, p))) {
                let term = multiply(&adjoint(&column[p]), &gap[11 * r + 5 + p]);
                mldsa::ring::add_assign(&mut on_s1[5 * r + j], &term);
            }
        }
        let (mut piece_rows, mut key_rows) = (vec![], vec![]);
        for message in 0..3 {
            game.turn(message);
            let facts = game.round(&mut game.party(2), [0, J, 2], 4, None).1;
            let cheater = game.attempt(&mut game.party(2), [0, J, 2], &list(4, 16), &facts, None).1;
            for (i, item) in cheater.items.iter().enumerate() {
                let (values, tag) = cheater.step_six(i).expect("step 6");
                let code = Code::new().number(0).number(item.at.0).number(item.at.1).bytes;
                let own: Vec<_> =
                    (5..11).map(|p| item_mask(&seed, &kd, &game.mu(), &code, p, J as u32)).collect();
                let want = expect(&chi, &own, &masks, &item.c, &[5, 6, 7, 8, 9, 10], &values);
                let by = |blocks: &[Poly]| -> Vec<u32> {
                    blocks.iter().flat_map(|b| multiply(&adjoint(&item.c), b)).collect()
                };
                for r in 0..9 {
                    let (row, right) = (by(&gap[11 * r + 5..11 * r + 11]), sub(tag[r], want[r]));
                    let known = row.iter().zip(&rest).fold(0, |s, (a, b)| add(s, mul(*a, *b)));
                    key_rows.push([by(&on_s1[5 * r..5 * r + 5]), vec![sub(known, right)]].concat());
                    piece_rows.push([row, vec![right]].concat());
                }
            }
        }
        arm(0);
        let words = |n: usize, s1: Option<Vec<Poly>>| {
            format!("attempts {n}, forgery {}", s1.is_some_and(|s1| forges(&game.w.pk, &s1)))
        };
        let piece = least(&piece_rows, 1536).map(|(n, s2)| words(n, with_s2_piece(&game.j, &s2)));
        let key = least(&key_rows, 1280).map(|(n, s1)| words(n, Some(s1)));
        report("tags give the piece of s2", &piece.unwrap_or("no solution".into()), "no solution");
        report("tags give s1, with t", &key.unwrap_or("no solution".into()), "no solution");
    })
}

/// All parties move to masks m' of 27 values with their margins. The cheater, as E2, asks again for old messages.
#[test]
#[ignore = "runs by its variant"]
fn wider_masks() {
    roomy(|| {
        // Four threads share the messages. Each deals the key under the old code before any of them turns the switch.
        let (mut game, ready) = (Game::new(), &std::sync::Barrier::new(4));
        arm(NEW);
        let mut c =
            coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, four_triples()).unwrap().with_passes(1);
        let sig = drive(&mut game.w.parties, &mut c, &game.m, |_, _, answer| answer);
        arm(0);
        let valid = sig.is_some_and(|s| harness::stock::verifies(&game.w.pk, b"", b"message", &s));
        report("the new code signs", &format!("valid {valid}"), "valid true");
        let heard = |version: u64| -> Vec<Vec<Pass>> {
            let share = |t: usize| {
                let mut game = Game::new();
                ready.wait();
                arm(version);
                let passes = |i: usize| {
                    game.turn(10 * t + i);
                    let facts = game.round(&mut game.party(2), [0, 2, J], 2, None).1;
                    game.attempt(&mut game.party(2), [0, 2, J], &list(2, 6), &facts, None).1.passes()
                };
                (0..10).map(passes).collect::<Vec<_>>()
            };
            let all = std::thread::scope(|s| {
                [0, 1, 2, 3].map(|t| s.spawn(move || roomy(|| share(t)))).map(|t| t.join())
            });
            arm(0);
            all.into_iter().flat_map(|share| share.expect("a share")).collect()
        };
        let old = heard(0);
        for (name, version) in [("wider masks under the old tag", NEW_UNTAGGED), ("under a new tag", NEW)] {
            let won = old.iter().zip(heard(version)).filter(|(a, b)| forges_by_seven(&game.j, a, b)).count();
            report(name, &format!("forgeries on {won} of 40 messages"), "forgeries on 0 of 40 messages");
        }
    })
}

//! Key generation in both settings: the key's public part is what stock ML-DSA-65 computes from the interpolated s1
//! and s2, every coefficient lies in [-4, 4], the shares interpolate to s1 and to each sigma_i, the helpers' points
//! hold each K_i at every lane of the level, and a stock signature from the interpolated key verifies. Each lie is
//! refused beside a twin that passes.
use gyre_helped::ext::{KEY_BYTES, kem_key};
use gyre_helped::field::{Q, add, centre, mul, sub};
use gyre_helped::hand_off::{Request, rules};
use gyre_helped::key::{self, HelperKey, HolderKey, N1, N2, Public, SET};
use gyre_helped::keygen::{Committee, Party, Step, first_message, relay};
use gyre_helped::pack::{Geometry, dot, lane, point, weights};
use gyre_helped::wire::{Abort, Reader, Writer};
use mldsa::ring::Poly;

type Tamper = dyn FnMut(usize, usize, Vec<u8>) -> Vec<u8>;

/// A finished or stopped key generation, with bytes sent and received by each party, the rounds, and party 0's
/// step as each round's message reached it.
struct Run {
    parties: Vec<Party>,
    results: Vec<Result<(), Abort>>,
    rounds: usize,
    sent: Vec<usize>,
    received: Vec<usize>,
    steps: Vec<Step>,
}

/// The task of every test run.
const TASK: [u8; 32] = [5; 32];

/// Runs key generation. reply may change party p's reply at round r, and message the coordinator's message to p.
fn run(c: &Committee, reply: &mut Tamper, message: &mut Tamper) -> Run {
    let n = c.parties();
    let seeds: Vec<[u8; 64]> = (0..n).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    let mut parties: Vec<Party> = (0..n)
        .map(|p| Party::new(c, p, &TASK, keys.clone(), &seeds[p], &[p as u8 + 100; 32]).unwrap())
        .collect();
    let mut to = first_message(c, &TASK);
    let mut results: Vec<Result<(), Abort>> = vec![Ok(()); n];
    let (mut sent, mut received, mut rounds, mut steps) = (vec![0; n], vec![0; n], 0, Vec::new());
    for round in 0..400 {
        steps.push(parties[0].step());
        let mut replies = vec![Vec::new(); n];
        let mut any = false;
        for p in 0..n {
            if let Some(m) = to[p].take() {
                let m = message(p, round, m);
                received[p] += m.len();
                match parties[p].round(&m) {
                    Ok(r) => {
                        let r = reply(p, round, r);
                        sent[p] += r.len();
                        any |= !r.is_empty();
                        replies[p] = r;
                    }
                    Err(e) => results[p] = Err(e),
                }
            }
        }
        if results.iter().any(|r| r.is_err()) || !any {
            break;
        }
        rounds += 1;
        match relay(c, &replies) {
            Ok(next) => to = next,
            Err(e) => {
                results = vec![Err(e); n];
                break;
            }
        }
    }
    Run { parties, results, rounds, sent, received, steps }
}

/// The round at which party 0 of an honest run at 3 of 5 is first at a step.
fn round_at(step: Step) -> usize {
    static STEPS: std::sync::OnceLock<Vec<Step>> = std::sync::OnceLock::new();
    let steps = STEPS.get_or_init(|| run(&small(), &mut *honest(), &mut *honest()).steps);
    steps.iter().position(|s| *s == step).unwrap()
}

/// Setting A at 3 of 5.
fn small() -> Committee {
    Committee::setting_a(5, 3, 1, 1).unwrap()
}

fn honest() -> Box<Tamper> {
    Box::new(|_, _, b| b)
}

/// The value at 0 of the polynomial of degree below the number of points through points at x = 1, 2, ...
fn at_zero(points: &[u32]) -> u32 {
    let nodes: Vec<u32> = (0..points.len()).map(point).collect();
    dot(&weights(&nodes, &[0])[0], points)
}

/// The first n values of a flat vector as polynomials.
fn polys(v: &[u32], count: usize) -> Vec<Poly> {
    (0..count).map(|i| key::poly_of(v, i)).collect()
}

/// Everything an honest run must give: one public key for all, shares of degree T - 1 of a short s1, s2 = t - A s1
/// short, the public key of stock ML-DSA-65, shares of each K_i * Sigma, levels that hold K_i, symmetric pair keys,
/// and a stock signature from the interpolated key.
fn check_honest(c: &Committee, out: &mut Run) -> Public {
    assert!(out.results.iter().all(|r| r.is_ok()), "{:?}", out.results);
    let n = c.parties();
    assert!(out.parties.iter().all(|p| p.step() == Step::Done));
    let public = {
        let p = out.parties[0].public().unwrap();
        Public::new(p.rho(), p.t(), &p.kid(), c.shape()).unwrap()
    };
    for p in 0..n {
        let other = out.parties[p].public().unwrap();
        assert_eq!((other.pk(), other.kid()), (public.pk(), public.kid()), "party {p} holds another key");
    }
    let mut holders: Vec<HolderKey> = Vec::new();
    let mut helpers: Vec<HelperKey> = Vec::new();
    for p in 0..n {
        if c.is_holder(p) {
            holders.push(out.parties[p].holder_key().unwrap());
        }
        if c.is_helper(p) {
            helpers.push(out.parties[p].helper_key().unwrap());
        }
    }
    assert_eq!((holders.len(), helpers.len()), (c.holders, c.helpers));
    let shares = Geometry::new(c.holders, c.threshold - 1, 1).unwrap();
    let column = |f: &dyn Fn(&HolderKey) -> u32| -> u32 {
        let points: Vec<u32> = holders.iter().map(f).collect();
        assert!(shares.fits(&points, c.threshold - 1), "shares off degree T - 1");
        // Shares of a lower degree, equal shares among them, would give the value to fewer than T holders.
        assert!(c.threshold == 1 || !shares.fits(&points, c.threshold - 2), "shares below degree T - 1");
        at_zero(&points[..c.threshold])
    };
    let s1: Vec<u32> = (0..N1).map(|i| column(&|h: &HolderKey| h.s1()[i])).collect();
    // s2 = t - A s1, which must be short too.
    let mut a_s1 = [[0u32; 256]; 6];
    public.stock().a.times(&polys(&s1, 5), &mut a_s1);
    let mut s2 = vec![0u32; N2];
    for i in 0..N2 {
        s2[i] = sub(public.t()[i], a_s1[i / 256][i % 256]);
    }
    for v in s1.iter().chain(s2.iter()) {
        assert!((-4..=4).contains(&centre(*v)), "coefficient {}", centre(*v));
    }
    // The public key as stock ML-DSA encodes it from rho and A s1 + s2.
    let mut t: Vec<Poly> = (0..6)
        .map(|r| {
            let mut p = a_s1[r];
            for j in 0..256 {
                p[j] = add(p[j], s2[256 * r + j]);
            }
            p
        })
        .collect();
    let mut pk = vec![0u8; SET.pk_len()];
    mldsa::sign::split_public(SET, public.rho(), &mut t, &mut pk);
    assert_eq!(pk, *public.pk());
    // sigma_i = K_i * Sigma, with Sigma from the interpolated s1.
    let sigma = key::sigma(&public, &s1);
    for i in 0..c.holders {
        let k = holders[i].k();
        for slot in [0usize, 1, 100, 255] {
            let mut got = [0u32; 11];
            for e in 0..11 {
                got[e] = column(&|h: &HolderKey| h.sigma()[i][slot].0[e]);
            }
            assert_eq!(
                gyre_helped::extension::Ext(got),
                k[key::V_E + slot].times(sigma[slot]),
                "sigma {i} slot {slot}"
            );
        }
    }
    check_levels(c, &holders, &helpers);
    check_pair_keys(c, &holders, &helpers);
    sign_with(&public, &s1, &s2);
    public
}

/// The helpers' points of holder i's level have degree k' + h - 1 and no less, so that h of them do not fix K_i, and
/// hold K_i at every lane of the level.
fn check_levels(c: &Committee, holders: &[HolderKey], helpers: &[HelperKey]) {
    let m = c.helpers;
    let geo = Geometry::new(m, c.corrupt, 1).unwrap();
    let nodes: Vec<u32> = (0..m).map(point).collect();
    let places: Vec<u32> = (0..c.level).map(lane).collect();
    let to_lanes = weights(&nodes, &places);
    for i in 0..c.holders {
        for e in [0usize, 27, 28, 283] {
            for d in [0usize, 10] {
                let points: Vec<u32> = helpers.iter().map(|a| a.k()[i][e].0[d]).collect();
                assert!(geo.fits(&points, c.level + c.corrupt - 1));
                assert!(!geo.fits(&points, c.level + c.corrupt - 2), "a level below its degree");
                for s in 0..c.level {
                    assert_eq!(
                        dot(&to_lanes[s], &points),
                        holders[i].k()[e].0[d],
                        "holder {i} element {e} lane {s}"
                    );
                }
            }
        }
    }
}

/// Pair keys agree at both ends.
fn check_pair_keys(c: &Committee, holders: &[HolderKey], helpers: &[HelperKey]) {
    for j in 0..c.holders {
        for a in 0..c.helpers {
            assert_eq!(holders[j].helpers()[a], helpers[a].holders()[j]);
        }
        for j2 in 0..c.holders {
            assert_eq!(holders[j].holders()[j2], holders[j2].holders()[j]);
        }
    }
    assert_ne!(holders[0].holders()[1], holders[0].holders()[0]);
}

/// A stock signature from the interpolated key verifies under the public key.
fn sign_with(public: &Public, s1: &[u32], s2: &[u32]) {
    let mut parts = mldsa::encode::SecretParts {
        rho: *public.rho(),
        key: [9; 32],
        tr: mldsa::hash::tr(public.pk()),
        s1: [[0; 256]; mldsa::MAX_L],
        s2: [[0; 256]; mldsa::MAX_K],
        t0: [[0; 256]; mldsa::MAX_K],
    };
    for i in 0..5 {
        parts.s1[i] = key::poly_of(s1, i);
    }
    for i in 0..6 {
        parts.s2[i] = key::poly_of(s2, i);
        let (_, low) = mldsa::round::power2rounds(&key::poly_of(public.t(), i));
        parts.t0[i] = mldsa::ring::lifted(&low);
    }
    let mut sk = vec![0u8; SET.sk_len()];
    mldsa::encode::sk_encode(SET, &parts, &mut sk);
    let mut sig = vec![0u8; SET.sig_len()];
    assert!(mldsa::sign::sign(SET, &sk, b"", b"a message", &[3; 32], &mut sig));
    harness::stock::assert_verifies(public.pk(), b"", b"a message", &sig);
    harness::stock::assert_refused(public.pk(), b"", b"another message", &sig);
}

/// Bytes that the busiest party of a kind sends and receives.
fn busiest(out: &Run, from: usize, to: usize) -> (usize, usize) {
    (*out.sent[from..to].iter().max().unwrap(), *out.received[from..to].iter().max().unwrap())
}

#[test]
fn setting_a_at_3_of_5() {
    let c = small();
    let mut out = run(&c, &mut *honest(), &mut *honest());
    check_honest(&c, &mut out);
    println!(
        "setting A 3 of 5: rounds {}, busiest party sends and receives {:?}",
        out.rounds,
        busiest(&out, 0, 5)
    );
}

#[test]
fn setting_a_at_7_of_13() {
    let c = Committee::setting_a(13, 7, 1, 1).unwrap();
    let mut out = run(&c, &mut *honest(), &mut *honest());
    check_honest(&c, &mut out);
    println!(
        "setting A 7 of 13: rounds {}, busiest party sends and receives {:?}",
        out.rounds,
        busiest(&out, 0, 13)
    );
}

#[test]
fn setting_b_with_9_helpers_and_3_of_5() {
    let c = Committee::setting_b(5, 3, 9, 4, 1, 1).unwrap();
    let mut out = run(&c, &mut *honest(), &mut *honest());
    check_honest(&c, &mut out);
    println!(
        "setting B m 9 h 4, 3 of 5: rounds {}, busiest helper {:?}, busiest holder {:?}",
        out.rounds,
        busiest(&out, 0, 9),
        busiest(&out, 9, 14)
    );
}

#[test]
fn setting_b_with_9_helpers_and_7_of_13() {
    let c = Committee::setting_b(13, 7, 9, 4, 1, 1).unwrap();
    let mut out = run(&c, &mut *honest(), &mut *honest());
    check_honest(&c, &mut out);
    println!(
        "setting B m 9 h 4, 7 of 13: rounds {}, busiest helper {:?}, busiest holder {:?}",
        out.rounds,
        busiest(&out, 0, 9),
        busiest(&out, 9, 22)
    );
}

#[test]
fn shapes_out_of_range_are_refused() {
    // Setting A needs N >= 2T - 1.
    assert!(Committee::setting_a(4, 3, 1, 1).is_none() && Committee::setting_a(5, 3, 1, 1).is_some());
    // A level is taken exactly if a hand-off from all helpers meets the rules at that level.
    for (lanes, level) in [(1, 3), (1, 4), (2, 2), (2, 3), (2, 4)] {
        // Seven senders among nine helpers show whether the rule on the level holds at seven.
        let public = |m: usize| Public::new(&[1; 32], &[0; N2], &[0; 64], [7, 3, m, 2, lanes, level]);
        let (signers, senders, nonces) = (vec![0, 1, 2], (0..7).collect(), vec![[0; 64]; 3]);
        let seven = Request { groups: vec![0], signers, nonces, level: level as u32, senders };
        let met = public(9).is_some_and(|wide| rules(&wide, &seven).is_ok());
        assert_eq!(met, lanes + level <= 4);
        assert_eq!(public(7).is_some_and(|p| rules(&p, &seven).is_ok()), met, "k {lanes}, k' {level}");
        assert_eq!(public(7).is_some(), met, "k {lanes}, k' {level}");
        assert_eq!(Committee::setting_a(7, 3, lanes, level).is_some(), met, "k {lanes}, k' {level}");
        assert_eq!(Committee::setting_b(7, 3, 7, 2, lanes, level).is_some(), met, "k {lanes}, k' {level}");
    }
    assert!(
        Committee::setting_b(3, 2, 6, 2, 2, 2).is_none() && Committee::setting_b(3, 2, 7, 2, 2, 2).is_some()
    );
    // A committee made by hand that calls itself setting A must have its helpers equal to its holders.
    let a = Committee::setting_a(5, 3, 1, 1).unwrap();
    let seeds: Vec<[u8; 64]> = (0..5).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    assert!(Party::new(&Committee { helpers: 7, ..a }, 0, &TASK, keys.clone(), &seeds[0], &[0; 32]).is_err());
    assert!(Party::new(&a, 0, &TASK, keys, &seeds[0], &[0; 32]).is_ok());
}

/// Reads a reply of a tag byte, a count and that many lists, and writes it back after change.
fn relist(bytes: Vec<u8>, change: &dyn Fn(&mut Vec<Vec<u32>>)) -> Vec<u8> {
    let mut r = Reader::new(&bytes[1..]);
    let n = r.number(64).unwrap();
    let mut lists: Vec<Vec<u32>> = (0..n).map(|_| r.list(1 << 20).unwrap()).collect();
    change(&mut lists);
    let mut w = Writer::new();
    w.bytes(&bytes[..1]);
    w.number(n);
    for l in &lists {
        w.values(l);
    }
    w.finish()
}

/// The round of the dealings' replies: two rounds of links, then the dealings.
const DEALS: usize = 2;

#[test]
fn a_key_sharing_off_degree_is_refused() {
    let c = small();
    // Holder 0 seeds helpers 1 and 2 and sends to helpers 3 and 4. It adds 1 to the first value that it sends to
    // helper 3, a point of the degree-h sharing of K_0's first value, which then fits no polynomial of degree h.
    for lie in [1u32, 0] {
        let mut off: Box<Tamper> = Box::new(move |p, r, b| {
            if p == 0 && r == DEALS {
                relist(b, &|l: &mut Vec<Vec<u32>>| l[3][0] = add(l[3][0], lie))
            } else {
                b
            }
        });
        let out = run(&c, &mut *off, &mut *honest());
        if lie == 1 {
            assert!(out.results.iter().all(|r| *r == Err(Abort::Fit)), "{:?}", out.results);
            assert_eq!(out.rounds, round_at(Step::Form), "refused by the test of form");
        } else {
            assert!(out.results.iter().all(|r| r.is_ok()), "the twin: {:?}", out.results);
        }
    }
}

#[test]
fn a_level_off_degree_is_refused() {
    let c = small();
    // Holder 0 adds 1 to the second value that it sends to helper 3, a point of its level of K_0's first value.
    for lie in [1u32, 0] {
        let mut off: Box<Tamper> = Box::new(move |p, r, b| {
            if p == 0 && r == DEALS {
                relist(b, &|l: &mut Vec<Vec<u32>>| l[3][1] = add(l[3][1], lie))
            } else {
                b
            }
        });
        let out = run(&c, &mut *off, &mut *honest());
        if lie == 1 {
            assert!(out.results.iter().all(|r| *r == Err(Abort::Fit)), "{:?}", out.results);
            assert_eq!(out.rounds, round_at(Step::Form), "refused by the test of form");
        } else {
            assert!(out.results.iter().all(|r| r.is_ok()), "the twin: {:?}", out.results);
        }
    }
}

#[test]
fn a_level_that_misses_k_at_a_lane_is_refused() {
    // Setting B, level 2: holder 0 (party 7) seeds helpers 0 and 1 and sends to helpers 2 to 6. It adds
    // delta e(x) to its level of K_0's first value, for e(x) = x (x - 1) (x - 2), which vanishes at the seeded
    // helpers' points 1 and 2 and at lane 0, so the level keeps its degree and lane 0, and misses K_0 at lane 1.
    let c = Committee::setting_b(3, 2, 7, 2, 2, 2).unwrap();
    for delta in [1u32, 0] {
        let mut lie: Box<Tamper> = Box::new(move |p, r, b| {
            if p == 7 && r == DEALS {
                relist(b, &|l: &mut Vec<Vec<u32>>| {
                    for h in 2..7 {
                        let x = point(h);
                        let e = mul(x, mul(sub(x, 1), sub(x, 2)));
                        l[h][1] = add(l[h][1], mul(delta, e));
                    }
                })
            } else {
                b
            }
        });
        let mut out = run(&c, &mut *lie, &mut *honest());
        if delta == 1 {
            // The helpers refuse; the holders, which wait for the hand-off, never receive it.
            assert!(out.results[..7].iter().all(|r| *r == Err(Abort::Check)), "{:?}", out.results);
            assert!(out.parties[7..].iter().all(|p| p.step() == Step::Final));
        } else {
            check_honest(&c, &mut out);
        }
    }
    assert_eq!(mul(Q - 1, mul(Q - 2, Q - 3)), Q - 6, "e at lane 1 is -6, not zero");
}

/// Reads a routed opening under MACs (for each of m helpers a list and a MAC), and writes it back after change.
fn reseal(bytes: Vec<u8>, m: usize, change: &dyn Fn(&mut Vec<Vec<u32>>)) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let mut lists = Vec::new();
    let mut macs = Vec::new();
    for _ in 0..m {
        lists.push(r.list(1 << 20).unwrap());
        macs.push(r.short().unwrap());
    }
    r.end().unwrap();
    change(&mut lists);
    let mut w = Writer::new();
    for a in 0..m {
        w.values(&lists[a]);
        w.bytes(&macs[a]);
    }
    w.finish()
}

#[test]
fn points_of_rho_or_t_changed_on_the_way_are_refused() {
    let c = small();
    for (step, whose) in [(Step::Rho, 1), (Step::Vector, 1), (Step::Rho, 0)] {
        let at = round_at(step);
        for lie in [1u32, 0] {
            // The coordinator adds lie to the first point of helper 1 (or of helper 0 itself) in the message to
            // helper 0, which refuses it by the MAC (or by its own record of what it sent).
            let mut changed: Box<Tamper> = Box::new(move |p, r, b| {
                if p == 0 && r == at {
                    reseal(b, 5, &|l: &mut Vec<Vec<u32>>| l[whose][0] = add(l[whose][0], lie))
                } else {
                    b
                }
            });
            let out = run(&c, &mut *honest(), &mut *changed);
            if lie == 1 {
                assert_eq!(out.results[0], Err(Abort::Echo), "{step:?}, helper {whose}: {:?}", out.results);
            } else {
                assert!(out.results.iter().all(|r| r.is_ok()), "the twin at {step:?}: {:?}", out.results);
            }
        }
    }
}

#[test]
fn a_false_mac_on_kid_or_on_a_hand_off_is_refused() {
    // Setting A: the coordinator flips a bit of helper 1's MAC on kid to helper 0.
    let c = small();
    let last = round_at(Step::Final);
    for flip in [1u8, 0] {
        let mut changed: Box<Tamper> = Box::new(move |p, r, mut b| {
            if p == 0 && r == last {
                b[32] ^= flip;
            }
            b
        });
        let out = run(&c, &mut *honest(), &mut *changed);
        assert_eq!(out.results[0], if flip == 1 { Err(Abort::Echo) } else { Ok(()) });
        assert!(out.results[1..].iter().all(|r| r.is_ok()));
    }
    // Setting B: the coordinator flips a bit of the last helper's MAC to holder 0 (party 7), the message's last byte.
    let c = Committee::setting_b(3, 2, 7, 2, 1, 1).unwrap();
    for flip in [1u8, 0] {
        let mut changed: Box<Tamper> = Box::new(move |p, _, mut b| {
            if p == 7 && b.len() > 200_000 {
                let end = b.len() - 1;
                b[end] ^= flip;
            }
            b
        });
        let mut out = run(&c, &mut *honest(), &mut *changed);
        if flip == 1 {
            assert_eq!(out.results[7], Err(Abort::Echo), "{:?}", out.results);
            assert!(out.parties[8].step() == Step::Done);
        } else {
            check_honest(&c, &mut out);
        }
    }
}

#[test]
fn malformed_messages_and_replies_are_refused_without_panic() {
    let c = small();
    // The first round at each step, and rounds inside the two batches.
    let steps = [
        Step::Start,
        Step::Keys,
        Step::Ciphers,
        Step::Deals,
        Step::Circuit,
        Step::Coin,
        Step::CoinEcho,
        Step::Form,
        Step::Rho,
    ];
    let mut rounds: Vec<usize> = steps.iter().map(|s| round_at(*s)).collect();
    let (products, last) = (round_at(Step::Products), round_at(Step::Final));
    rounds.extend([round_at(Step::Circuit) + 7, round_at(Step::Vector), products, products + 9, last]);
    for round in rounds {
        // A message to party 2 that is one byte short, or one byte long.
        for cut in [true, false] {
            let mut bad: Box<Tamper> = Box::new(move |p, r, mut b: Vec<u8>| {
                if p == 2 && r == round {
                    if cut {
                        b.pop();
                    } else {
                        b.push(0);
                    }
                }
                b
            });
            let out = run(&c, &mut *honest(), &mut *bad);
            assert!(out.results[2].is_err(), "round {round}, cut {cut}: {:?}", out.results);
        }
        // A reply of party 3 that is one byte short (the last delivery takes no reply).
        if round == last {
            continue;
        }
        let mut short: Box<Tamper> = Box::new(move |p, r, mut b: Vec<u8>| {
            if p == 3 && r == round {
                b.pop();
            }
            b
        });
        let out = run(&c, &mut *short, &mut *honest());
        assert!(out.results.iter().any(|r| r.is_err()), "reply at round {round}");
    }
    // The twin: the same runs with no change pass.
    assert!(run(&c, &mut *honest(), &mut *honest()).results.iter().all(|r| r.is_ok()));
}

#[test]
fn a_fresh_key_changed_on_the_way_is_refused() {
    let c = small();
    // The coordinator flips a bit of party 1's fresh encapsulation key in its routing to party 0 (in the key's last
    // byte, which lies in the seed of its matrix, so that the key stays valid). Party 0 encapsulates under it, and
    // its MAC, which covers the key as it received it, fails at party 1.
    for flip in [1u8, 0] {
        let mut changed: Box<Tamper> = Box::new(move |p, r, mut b| {
            if p == 0 && r == 1 {
                b[KEY_BYTES - 1] ^= flip;
            }
            b
        });
        let out = run(&c, &mut *honest(), &mut *changed);
        if flip == 1 {
            assert_eq!(out.results[1], Err(Abort::Echo), "{:?}", out.results);
            assert_eq!(out.rounds, 2);
        } else {
            assert!(out.results.iter().all(|r| r.is_ok()));
        }
    }
}

#[test]
fn a_coin_sharing_off_degree_is_refused() {
    let c = small();
    let at = round_at(Step::Coin);
    for lie in [1u32, 0] {
        // The coordinator adds lie to helper 1's point of the first coin sharing in the message to helper 0.
        let mut changed: Box<Tamper> = Box::new(move |p, r, b| {
            if p == 0 && r == at {
                let mut bytes = vec![0u8];
                bytes.extend_from_slice(&b);
                relist(bytes, &|l: &mut Vec<Vec<u32>>| l[1][0] = add(l[1][0], lie))[1..].to_vec()
            } else {
                b
            }
        });
        let out = run(&c, &mut *honest(), &mut *changed);
        if lie == 1 {
            assert_eq!((out.results[0], out.rounds), (Err(Abort::Fit), at), "{:?}", out.results);
        } else {
            assert!(out.results.iter().all(|r| r.is_ok()));
        }
    }
}

/// Replaces every list of a broadcast of openings (a count, then the lists) by zeros of its length.
fn zero_lists(bytes: Vec<u8>) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let m = r.number(1 << 10).unwrap();
    let mut w = Writer::new();
    w.number(m);
    for _ in 0..m {
        let v = r.list(1 << 20).unwrap();
        w.values(&vec![0; v.len()]);
    }
    w.finish()
}

#[test]
fn a_coordinator_that_replaces_the_coin_or_the_combination_is_refused() {
    let c = small();
    for step in [Step::Coin, Step::Form] {
        let at = round_at(step);
        let mut zeros: Box<Tamper> =
            Box::new(move |p, r, b| if r == at && p < c.helpers { zero_lists(b) } else { b });
        let out = run(&c, &mut *honest(), &mut *zeros);
        for p in 0..c.helpers {
            assert_eq!(out.results[p], Err(Abort::Echo), "{step:?}: {:?}", out.results);
        }
        // The twin goes through the same reading and writing with no change, and passes.
        let mut same: Box<Tamper> = Box::new(move |p, r, b| {
            if r == at && p < c.helpers {
                let mut rd = Reader::new(&b);
                let m = rd.number(1 << 10).unwrap();
                let mut w = Writer::new();
                w.number(m);
                for _ in 0..m {
                    w.values(&rd.list(1 << 20).unwrap());
                }
                w.finish()
            } else {
                b
            }
        });
        let out = run(&c, &mut *honest(), &mut *same);
        assert!(out.results.iter().all(|r| r.is_ok()), "{step:?} twin: {:?}", out.results);
    }
}

/// Runs key generation until party 0 first stands at the step, and gives the parties.
fn run_until(c: &Committee, step: Step) -> Vec<Party> {
    let n = c.parties();
    let seeds: Vec<[u8; 64]> = (0..n).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    let mut parties: Vec<Party> = (0..n)
        .map(|p| Party::new(c, p, &TASK, keys.clone(), &seeds[p], &[p as u8 + 100; 32]).unwrap())
        .collect();
    let mut to = first_message(c, &TASK);
    while parties[0].step() != step {
        let mut replies = vec![Vec::new(); n];
        for p in 0..n {
            if let Some(m) = to[p].take() {
                replies[p] = parties[p].round(&m).unwrap();
            }
        }
        to = relay(c, &replies).unwrap();
    }
    parties
}

#[test]
fn a_helper_erases_the_run_before_its_echo_on_kid_leaves() {
    for c in [small(), Committee::setting_b(5, 3, 7, 2, 2, 2).unwrap()] {
        // Once its echo on kid has left (step Final), no helper holds a run key or a point of the run.
        let parties = run_until(&c, Step::Final);
        for a in 0..c.helpers {
            assert!(!parties[a].holds_run_secrets(), "helper {a}");
        }
        // The twin: one step earlier, while the products' batch runs, each helper still holds them.
        let parties = run_until(&c, Step::Products);
        for a in 0..c.helpers {
            assert!(parties[a].holds_run_secrets(), "helper {a} before");
        }
    }
}

// A party takes its task from its caller, and refuses a first message that names another task of the same length.
#[test]
fn a_task_that_the_coordinator_changes_is_refused() {
    let c = small();
    let seeds: Vec<[u8; 64]> = (0..c.parties()).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    let party = || Party::new(&c, 1, &TASK, keys.clone(), &seeds[1], &[101; 32]).unwrap();
    for at in [0, 31] {
        let mut other = TASK;
        other[at] ^= 1;
        assert_eq!(party().round(&other), Err(Abort::Rule), "byte {at}");
    }
    // The twin: the caller's task.
    assert!(party().round(&TASK).is_ok());
}

#[test]
fn a_list_with_a_key_twice_is_refused() {
    let c = small();
    let n = c.parties();
    let seeds: Vec<[u8; 64]> = (0..n).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    // The twin: the true list is taken.
    assert!(Party::new(&c, 1, &TASK, keys.clone(), &seeds[1], &[100; 32]).is_ok());
    // Side by side, and apart.
    for from in [1, 0] {
        let mut twice = keys.clone();
        twice[2] = keys[from].clone();
        assert_eq!(Party::new(&c, 1, &TASK, twice, &seeds[1], &[100; 32]).err(), Some(Abort::Rule), "{from}");
    }
}

#[test]
fn a_list_with_a_blank_key_is_refused() {
    let c = small();
    let seeds: Vec<[u8; 64]> = (0..c.parties()).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    let first =
        |keys| Party::new(&c, 1, &TASK, keys, &seeds[1], &[100; 32]).and_then(|mut p| p.round(&TASK)).err();
    // The twin: the true list gives a first message.
    assert_eq!(first(keys.clone()), None);
    // All bytes zero, and the vector zero beside a true seed of the matrix.
    for zeros in [KEY_BYTES, KEY_BYTES - 32] {
        let mut blank = keys.clone();
        blank[2][..zeros].fill(0);
        assert_eq!(first(blank), Some(Abort::Rule), "{zeros}");
    }
}

#[test]
fn no_other_helper_opens_a_combination_before_the_echo_on_the_coin_holds() {
    let c = small();
    let (coin, echo) = (round_at(Step::Coin), round_at(Step::CoinEcho));
    for flip in [true, false] {
        // Helper 1's echo on the coin of the test of form loses a bit of each MAC on the way: the others refuse it and
        // open no combination of the dealings of K. Helper 1 itself holds every other echo and may open its own.
        let opened = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let seen = opened.clone();
        let mut replies: Box<Tamper> = Box::new(move |p, r, mut b| {
            if flip && p == 1 && r == coin {
                // The sealed echo ends with one MAC of 32 bytes to each helper: one bit of each is changed.
                let len = b.len();
                for j in 0..c.helpers {
                    b[len - 1 - 32 * j] ^= 1;
                }
            }
            if r == echo && !b.is_empty() {
                seen.set(seen.get() + 1);
            }
            b
        });
        let out = run(&c, &mut *replies, &mut *honest());
        if flip {
            // Helper 1 itself holds every other echo and may open; no other helper opens.
            assert!(opened.get() <= 1, "a combination opened before the echo held");
            assert!(
                (0..c.helpers).all(|p| p == 1 || out.results[p] == Err(Abort::Echo)),
                "{:?}",
                out.results
            );
        } else {
            assert_eq!(opened.get(), c.helpers);
            assert!(out.results.iter().all(|r| r.is_ok()), "{:?}", out.results);
        }
    }
}

// Counts near the top of usize are refused with no overflow, beside a shape in range.
#[test]
fn counts_that_would_overflow_are_refused() {
    let c = Committee::setting_b(5, 3, 7, 2, 1, 1).unwrap();
    let seeds: Vec<[u8; 64]> = (0..c.parties()).map(|p| [p as u8 + 1; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(kem_key).collect();
    let new = |c: &Committee| Party::new(c, 0, &TASK, keys.clone(), &seeds[0], &[0; 32]).err();
    for big in [1 << 63, usize::MAX] {
        let wide = [
            Committee { holders: big, ..c },
            Committee { threshold: big, ..c },
            Committee { helpers: big, ..c },
            Committee { corrupt: big, ..c },
            Committee { lanes: big, ..c },
            Committee { level: big, ..c },
            Committee { holders: big, shared: true, ..c },
        ];
        for w in &wide {
            assert_eq!(new(w), Some(Abort::Rule), "{w:?}");
            assert_eq!(relay(w, &[vec![16]]).err(), Some(Abort::Malformed), "{w:?}");
            assert!(first_message(w, &TASK).is_empty(), "{w:?}");
        }
        assert!(Committee::setting_a(5, big, 1, 1).is_none());
        assert!(Geometry::new(7, big, 1).is_none() && Geometry::new(7, 2, big).is_none());
    }
    assert!(new(&c).is_none() && first_message(&c, &TASK).len() == 12 && Geometry::new(7, 2, 1).is_some());
}

// A message after the end is refused and leaves the keys and the public data, each to be taken once. In the twin the
// same message comes one step earlier, and ends key generation with no key.
#[test]
fn a_stray_message_after_the_end_leaves_the_keys() {
    let c = small();
    let mut out = run(&c, &mut *honest(), &mut *honest());
    let party = &mut out.parties[0];
    for stray in [&[][..], &TASK, &[0; 160]] {
        assert_eq!((party.round(stray), party.step()), (Err(Abort::Step), Step::Done));
    }
    let pk = party.public().unwrap().pk().clone();
    assert!(party.holder_key().is_some() && party.helper_key().is_some());
    assert_eq!(*party.take_public().unwrap().pk(), pk);
    assert!(party.take_public().is_none() && party.public().is_none());
    let waiting = &mut run_until(&c, Step::Final)[0];
    assert!(waiting.take_public().is_none());
    assert_eq!((waiting.round(&[]), waiting.step()), (Err(Abort::Malformed), Step::Failed));
    assert!(
        waiting.holder_key().is_none() && waiting.helper_key().is_none() && waiting.take_public().is_none()
    );
}

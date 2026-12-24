//! Runs of the three roles of the adder on random inputs: the output is the rounding, and every relation of the
//! three proofs holds on an honest run and fails where a party lied.
use super::*;
use mldsa::Xof;

fn stream(label: &str, n: u64) -> Stream {
    Xof::shake256().with(label.as_bytes()).with(&n.to_le_bytes()).finish()
}

fn values(s: &mut Stream, n: usize, width: usize) -> Vec<u32> {
    let mut out = vec![0u32; n];
    let mut b = [0u8; 4];
    for c in 0..n {
        s.squeeze(&mut b);
        out[c] = u32::from_le_bytes(b) & ((1u32 << width) - 1);
    }
    out
}

fn view(round: usize, seed: u64) -> View {
    let mut input = (round as u32).to_le_bytes().to_vec();
    input.extend_from_slice(&(seed as u32).to_le_bytes());
    crate::oracle::view(b"test", &input)
}

/// The messages of an honest run on fixed inputs under the given views, one for each round: at place 0 D's deal of
/// round 0, for each exchange the shares of E1 and of E2 and D's dealt products, and last the shares of the top.
fn messages(which: usize, views: &[View]) -> Vec<Vec<Vec<u64>>> {
    let plan = plan_of(which);
    let words = 2;
    let width = plan.width();
    let mut s = stream("adder", 1);
    let n = 64 * words;
    let (ia, ib, r) = (values(&mut s, n, width), values(&mut s, n, width), values(&mut s, n, width));
    let (ka, kb) = ([7u8; 32], [9u8; 32]);
    let mut d =
        Adder::new(which, Role::Dealer, words, ka, kb, slice(&ia, width), slice(&ib, width), Vec::new());
    let mut e1 =
        Adder::new(which, Role::First, words, ka, [0; 32], slice(&ia, width), Vec::new(), slice(&r, width));
    let mut e2 =
        Adder::new(which, Role::Second, words, [0; 32], kb, Vec::new(), slice(&ib, width), slice(&r, width));
    d.deal_round(&views[0]);
    let dealt = d.dealt();
    let mut out = vec![vec![dealt.clone()]];
    e1.deal_round(&views[0]);
    e2.receive(dealt);
    e2.deal_round(&views[0]);
    for e in 1..=plan.exchanges() {
        d.open(e, &views[e]);
        let (m1, m2) = (e1.open(e, &views[e]), e2.open(e, &views[e]));
        d.deal_products(e);
        e1.deal_products(e);
        let dealt = d.dealt();
        e2.receive(dealt.clone());
        e2.deal_products(e);
        assert!(d.hear(e, &[]) && e1.hear(e, &m2) && e2.hear(e, &m1));
        out.push(vec![m1, m2, dealt]);
    }
    let last = plan.exchanges() + 1;
    out.push(vec![e1.top(&views[last]), e2.top(&views[last])]);
    out
}

/// Where a party lies: D in a dealt plane (round, word, bit), or an evaluator (1 or 2) in an opening.
#[derive(Clone, Copy)]
enum Lie {
    None,
    Dealt(usize, usize, u32),
    Message(u8, usize, usize, u32),
}

struct Run {
    parties: [Adder; 3],
    want: Vec<u32>,
    out: [Option<Vec<u32>>; 2],
}

fn flip(v: &mut [u64], word: usize, bit: u32) {
    if word < v.len() {
        v[word] ^= 1u64 << bit;
    }
}

fn run(which: usize, words: usize, seed: u64, lie: Lie) -> Run {
    let plan = plan_of(which);
    let n = 64 * words;
    let width = plan.width();
    let mut s = stream("adder", seed);
    let (ia, ib, r) = (values(&mut s, n, width), values(&mut s, n, width), values(&mut s, n, width));
    let mut want = vec![0u32; n];
    for c in 0..n {
        want[c] = (ia[c].wrapping_add(ib[c]).wrapping_add(r[c]) & ((1u32 << width) - 1)) >> plan.low;
    }
    let (ka, kb) = ([7u8; 32], [9u8; 32]);
    let mut d =
        Adder::new(which, Role::Dealer, words, ka, kb, slice(&ia, width), slice(&ib, width), Vec::new());
    let mut e1 =
        Adder::new(which, Role::First, words, ka, [0; 32], slice(&ia, width), Vec::new(), slice(&r, width));
    let mut e2 =
        Adder::new(which, Role::Second, words, [0; 32], kb, Vec::new(), slice(&ib, width), slice(&r, width));
    d.deal_round(&view(0, seed));
    let mut dealt = d.dealt();
    if let Lie::Dealt(0, w, bit) = lie {
        flip(&mut dealt, w, bit);
    }
    e1.deal_round(&view(0, seed));
    e2.receive(dealt);
    e2.deal_round(&view(0, seed));
    for e in 1..=plan.exchanges() {
        let v = view(e, seed);
        d.open(e, &v);
        let mut m1 = e1.open(e, &v);
        let mut m2 = e2.open(e, &v);
        if let Lie::Message(who, at, w, bit) = lie {
            // The cheater keeps its own record of what it sent, so that it goes on from the false opening.
            if at == e && who == 1 {
                flip(&mut m1, w, bit);
                flip(&mut e1.pending[w / words].2.0, w % words, bit);
            }
            if at == e && who == 2 {
                flip(&mut m2, w, bit);
                flip(&mut e2.pending[w / words].2.0, w % words, bit);
            }
        }
        d.deal_products(e);
        let mut dealt = d.dealt();
        if let Lie::Dealt(round, w, bit) = lie
            && round == e
        {
            flip(&mut dealt, w, bit);
        }
        e1.deal_products(e);
        e2.receive(dealt);
        e2.deal_products(e);
        assert!(d.hear(e, &[]) && e1.hear(e, &m2) && e2.hear(e, &m1));
    }
    assert!(e2.all_taken() && !e2.malformed);
    let v = view(plan.exchanges() + 1, seed);
    d.top(&v);
    let mut t1 = e1.top(&v);
    let mut t2 = e2.top(&v);
    if let Lie::Message(who, at, w, bit) = lie {
        if at == plan.exchanges() + 1 && who == 1 {
            flip(&mut t1, w, bit);
            flip(&mut e1.pending[w / words].2.0, w % words, bit);
        }
        if at == plan.exchanges() + 1 && who == 2 {
            flip(&mut t2, w, bit);
            flip(&mut e2.pending[w / words].2.0, w % words, bit);
        }
    }
    assert!(e1.hear_top(&t2) && e2.hear_top(&t1));
    let out = [e1.output(&e2.eta_halves()), e2.output(&e1.eta_halves())];
    Run { parties: [d, e1, e2], want, out }
}

/// The failing (relation, coordinate) pairs of one proof, from its two sides.
fn failures(one: &Rel, two: &Rel) -> Vec<(usize, usize)> {
    assert_eq!(one.products, two.products);
    let mut bad = Vec::new();
    let mut slot = 0;
    for j in 0..one.products.len() {
        let words = one.linear[j].len();
        let mut sum = vec![0u64; words];
        for w in 0..words {
            sum[w] = one.linear[j][w] ^ two.linear[j][w];
        }
        for _ in 0..one.products[j] {
            for w in 0..words {
                sum[w] ^= one.factors[slot][w] & two.factors[slot][w];
            }
            slot += 1;
        }
        for w in 0..words {
            for bit in 0..64 {
                if (sum[w] >> bit) & 1 == 1 {
                    bad.push((j, 64 * w + bit));
                }
            }
        }
    }
    bad
}

/// The failures of the three proofs, each from its two verifiers' sides.
fn all_failures(r: &Run) -> [Vec<(usize, usize)>; 3] {
    let [d, e1, e2] = &r.parties;
    [
        failures(&e1.rel[DEALER][0], &e2.rel[DEALER][1]),
        failures(&d.rel[FIRST][0], &e2.rel[FIRST][1]),
        failures(&d.rel[SECOND][0], &e1.rel[SECOND][1]),
    ]
}

const PLANS: [usize; 4] = [NONCE_SERIAL, COMMIT_SERIAL, NONCE_PAIRS, COMMIT_GROUPS];

#[test]
fn the_plans_are_valid_and_count_their_exchanges() {
    for which in PLANS {
        let plan = plan_of(which);
        assert!(plan.valid(), "{plan:?}");
    }
    assert_eq!([plan_of(NONCE_SERIAL).exchanges(), plan_of(COMMIT_SERIAL).exchanges()], [6, 5]);
    assert_eq!([plan_of(NONCE_PAIRS).exchanges(), plan_of(COMMIT_GROUPS).exchanges()], [3, 3]);
    let bad = Plan { low: 15, top: 4, digits: vec![3, 3, 3, 3, 3], nodes: vec![vec![0, 1, 2], vec![5, 3]] };
    assert!(!bad.valid());
    // A plan with no digit and no node is refused, not read past its end.
    let empty = Plan { low: 0, top: 2, digits: Vec::new(), nodes: Vec::new() };
    assert!(!empty.valid());
}

#[test]
fn an_honest_run_gives_the_rounding_and_satisfies_every_relation() {
    for plan in PLANS {
        for seed in 0..3 {
            let r = run(plan, 2, seed, Lie::None);
            assert_eq!(r.out[0].as_ref().unwrap(), &r.want, "{plan:?}");
            assert_eq!(r.out[1].as_ref().unwrap(), &r.want);
            let [d, f, s] = all_failures(&r);
            assert!(d.is_empty() && f.is_empty() && s.is_empty(), "{plan:?} {d:?} {f:?} {s:?}");
            // The prover's own copies of both sides satisfy the relations too.
            let [dealer, e1, e2] = &r.parties;
            assert!(failures(&dealer.rel[DEALER][0], &dealer.rel[DEALER][1]).is_empty());
            assert!(failures(&e1.rel[FIRST][0], &e1.rel[FIRST][1]).is_empty());
            assert!(failures(&e2.rel[SECOND][0], &e2.rel[SECOND][1]).is_empty());
        }
    }
}

#[test]
fn a_false_dealt_bit_fails_the_dealers_relation_and_not_that_of_e1() {
    for plan in PLANS {
        for round in 0..plan_of(plan).exchanges() + 1 {
            let r = run(plan, 2, 5, Lie::Dealt(round, 1, 9));
            let [d, f, s] = all_failures(&r);
            // D's own relation fails at the coordinate. As the first verifier of E2's proof, D holds the true half
            // that it did not send, so E2's relation may fail there too, which E1 tests on D's pair.
            assert!(d.iter().any(|x| x.1 == 73), "{plan:?} {round}");
            assert!(d.iter().all(|x| x.1 == 73) && f.is_empty(), "{plan:?} {round}");
            assert!(s.iter().all(|x| x.1 == 73), "{plan:?} {round}");
        }
        let twin = run(plan, 2, 5, Lie::None);
        assert!(all_failures(&twin).iter().all(Vec::is_empty));
    }
}

#[test]
fn a_false_message_fails_its_senders_relation_alone() {
    for plan in PLANS {
        for at in 1..plan_of(plan).exchanges() + 2 {
            for who in [1u8, 2] {
                let r = run(plan, 2, 3, Lie::Message(who, at, 0, 17));
                let [d, f, s] = all_failures(&r);
                let (cheater, honest) = if who == 1 { (&f, &s) } else { (&s, &f) };
                assert!(d.is_empty() && honest.is_empty(), "{plan:?} {at} {who}");
                assert!(
                    cheater.iter().any(|x| x.1 == 17) && cheater.iter().all(|x| x.1 == 17),
                    "{plan:?} {at} {who}"
                );
            }
        }
    }
}

#[test]
fn a_new_view_in_one_round_gives_new_messages_in_that_round() {
    for which in PLANS {
        let rounds = plan_of(which).exchanges() + 2;
        let views: Vec<View> = (0..rounds).map(|r| view(r, 10)).collect();
        let base = messages(which, &views);
        assert_eq!(messages(which, &views), base);
        // The deal, each exchange and the top draw under the view of their own round.
        for round in 0..rounds {
            let mut other = views.clone();
            other[round] = view(round, 11);
            let changed = messages(which, &other);
            assert_eq!(changed[..round], base[..round], "{which} {round}");
            for (a, b) in base[round].iter().zip(&changed[round]) {
                let mut same = 0;
                for w in 0..a.len() {
                    same += (!(a[w] ^ b[w])).count_ones();
                }
                // Under fresh masks about half the bits agree; under the old masks all would.
                assert!(!a.is_empty() && same < 48 * a.len() as u32, "{which} {round} {same}");
            }
        }
    }
}

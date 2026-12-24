//! Moves on what the digests and the sum of MACs read, and on the turns, beside twins.
mod common;
#[path = "support/forms.rs"]
mod forms;

use common::World;
use common::hand::{Hand, READ, S, embed};
use forms::{FORMS, release};
use frazil_large::coordinator::{entry, xor};
use frazil_large::items::{Items, LOAD};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::view::{self, LIST, NUMBER, POINT, RELEASE};
use frazil_large::{Approval, ideal, rule};
use harness::seed::Seeds;
use large_engine::base::{Base, Bit, Q, Wide};
use large_engine::points::{self, Element};
use large_engine::{hash, keys};
use seed_engine::k::K;

fn twins(rule: u64, play: impl Fn(u64) -> bool) {
    assert_eq!([0, rule | READ, rule].map(play), [false, false, true]);
}

/// The points at the holders in `at` of the polynomial through these nodes.
fn bent(h: &Hand, nodes: [Element; 3], x: [Element; 3], at: &[usize]) -> Vec<Element> {
    let weights = points::lagrange::<Wide>(&nodes, &view::nodes::<Wide>(&h.w.p, at));
    weights.chunks(3).map(|w| view::combine(w, &x)).collect()
}

/// The keeper is told the true number, and the others numbers of higher cells, whose bits are 0 too. Two of these cells
/// cancel the hidden part of each blind.
#[test]
fn split_numbers_open_no_lock() {
    twins(rule::TOLD, |rules| {
        let mut h = Hand::new(rules, 1);
        let (x, mut run, told, _) = h.refused();
        let (p, at, zero) = (h.w.p, view::nodes::<Bit>(&h.w.p, &S), [[0; 8]; 1]);
        let known = |own: [K; 2], j: usize| {
            Hand::through(&[zero[0], at[0], at[1]], &[K::ZERO, own[0], own[1]], &at[j])
        };
        let factor = |j: usize, d: u64| {
            let point = known([0, 1].map(|i| x.own[i].1.bit(first_cell(d))), j).plus(&K::ONE);
            point.times(&embed(&view::weights::<Bit>(&p, &S, j, 1)[0]))
        };
        let hidden = |j: usize| Hand::through(&[zero[0], at[0], at[1]], &[K::ONE, K::ZERO, K::ZERO], &at[j]);
        let higher = |k: u64| told.wrapping_add(k << 57);
        let gap = |k: u64| {
            (2..5).fold(K::ZERO, |s, j| {
                s.plus(&factor(j, higher([0, k % 32, k / 32][j - 2])).times(&hidden(j)))
            })
        };
        let k = (0..1024).find(|k| gap(*k) == K::ZERO).unwrap();
        let each = [told, told, told, higher(k % 32), higher(k / 32)];
        let macs = [h.mac(&run, 0, &run.points[0]).to_vec(), h.mac(&run, 1, &run.points[1]).to_vec()];
        let all = [&macs[0][..], &macs[1], &run.macs[3][64..], &run.macs[4][64..]].map(<[u8]>::to_vec);
        let tail =
            [&view::put_point(&run.points[0])[..], &view::put_point(&run.points[1]), &xor(&all, 0, 32)]
                .concat();
        let step = |i: usize| {
            entry(RELEASE, &x.names[0], &[&each[i].to_le_bytes(), if i < 3 { &tail } else { &[] }])
        };
        let (answers, mut keys) = (h.send(&S, &step).unwrap(), Vec::new());
        let own = |d: &u64| Some(view::release(&run.d, 1, &d.to_le_bytes()[..8 * (rules == 0) as usize]));
        run.split = each.iter().map(own).collect();
        for l in 0..5 {
            let blind = |j: usize| known([0, 1].map(|i| x.own[i].0.blinds[l]), j);
            let sum = K::decode(&xor(&answers, 32 * l, 32));
            (0..5).fold(sum, |s, j| s.plus(&factor(j, each[j]).times(&blind(j)))).encode(&mut keys);
        }
        h.is_response(&x, &run, h.unlock(&x, &run, &answers, Some(keys)))
    });
}

/// Signer 4 has approved the message under another context. The list is bent through the three honest points, and a
/// response opens whose true verdict is a refusal. Each of the two rules stops this alone.
#[test]
fn two_contexts_release_no_untested_response() {
    let play = |mut h: Hand| {
        (0..20).any(|_| {
            let x = h.draw();
            let (one, two): (&[u8], &[u8]) = (b"one", b"two");
            let mut run =
                h.list_in(&x, &S, &[(one, one), (one, one), (one, one), (one, one), (two, one)]).unwrap();
            let coin = run.coin.clone();
            h.number(&x, &mut run, &[&coin]).unwrap();
            let at = view::nodes::<Wide>(&h.w.p, &S);
            let shown =
                bent(&h, [at[2], at[3], at[4]], [run.points[2], run.points[3], run.points[4]], &S[..3]);
            let (told, mask) =
                (view::trace(&h.value(&S[..3], &shown)), h.w.clear[1].kits[x.names[1].index].0);
            let refused = h.bit(&x, h.truth(&x, run.picked.as_ref().unwrap()).wrapping_add(mask)) == 0;
            let answers = release(&mut h, &x, &mut run, told, [shown[0], shown[1], shown[2]]);
            answers.is_some_and(|a| refused && h.is_response(&x, &run, h.unlock(&x, &run, &a, None)))
        })
    };
    for form in FORMS {
        let all =
            [0, rule::MU, rule::CHALLENGE, rule::MU | rule::CHALLENGE].map(|rules| play(form.hand(rules, 2)));
        assert_eq!(all, [false, false, false, true], "{form:?}");
    }
}

/// Here the signers 3 and 4 cheat, and all three keepers are honest.
#[test]
fn a_keeper_tests_the_macs_on_given_points() {
    twins(rule::GIVEN_MACS, |rules| {
        let mut h = Hand::new(rules, 3);
        (0..2).for_each(|j| h.w.parties[j].leave_out((if rules & READ == 0 { rules } else { 0 }, 0)));
        let (x, mut run, told, other) = h.refused();
        let step = points::mul::<Wide>(&view::readers()[4], &points::constant(other.wrapping_sub(told)));
        let step =
            points::mul::<Wide>(&step, &points::constant(Wide::inverse(view::trace(&view::readers()[4]))));
        let value = view::combine(&[points::constant(1); 2], &[h.value(&S[..3], &run.points[..3]), step]);
        let at = view::nodes::<Wide>(&h.w.p, &S);
        let tail = |g: usize| {
            let (all, mut out) =
                (bent(&h, [[0; 8], at[g], at[3]], [value, run.points[g], run.points[3]], &S), Vec::new());
            let mac = |j: usize| {
                let (share, layer) = h.w.parties[j].secrets();
                let parts: [&[u8]; 4] =
                    [share.group().kid(), &run.d, &[j as u8, g as u8], &view::put_point(&all[j])];
                hash::short(&layer[g], "frazil-large/mac", &parts).to_vec()
            };
            let sent = |j: usize| run.macs[j][32 * (g - (j < g) as usize)..][..32].to_vec();
            let given = view::given(&h.w.p, g);
            given.iter().for_each(|j| out.extend(view::put_point(&all[*j])));
            let honest = given.into_iter().filter(|_| rules == 0).map(sent);
            [out, xor(&honest.chain([mac(3), mac(4)]).collect::<Vec<_>>(), 0, 32)].concat()
        };
        let tails = [tail(0), tail(1), tail(2), Vec::new(), Vec::new()];
        let answers = h.send(&S, &|i| entry(RELEASE, &x.names[0], &[&other.to_le_bytes(), &tails[i]]));
        run.d = view::release(&run.d, 1, &other.to_le_bytes());
        answers.is_ok_and(|a| h.is_response(&x, &run, h.unlock(&x, &run, &a, None)))
    });
}

/// Signer 3 is given the kits of a chain in the other order. Then one kit shows under two numbers.
#[test]
fn a_chain_pairs_each_attempt_with_its_kit() {
    let play = |form: forms::Form, rules| {
        let mut h = form.on(&Profile::row(5, 7, 2).unwrap().chained(), rules, 4, 4);
        let (x, group, set) = ([h.draw(), h.draw()], h.w.parties[0].group().clone(), h.w.p.put_set(&S));
        let name = x[0].names[0];
        let list = |j: usize| {
            let all = [name, x[(j == 3) as usize].names[1], x[1].names[0], x[(j != 3) as usize].names[1]];
            entry(LIST, &name, &[&all.map(|n| n.bytes(8)).concat(), &set])
        };
        let sent = S.map(|j| h.w.parties[j].sign(Approval::new(&group, &S, b"", b"m"), &list(j)).unwrap());
        let (coin, mu) =
            (xor(&sent, 0, 32), mldsa::hash::mu(&mldsa::hash::tr(group.pk()), b"", b"m").unwrap());
        let seen = |swap: usize| {
            let named = [0, 1].map(|i| (x[i].kept.d, x[i ^ swap].names[1]));
            let (first, keys) =
                (view::list(&group, &set, &mu, &name, &named), (&group, &view::offsets(&group)));
            let picks = [0, 1].map(|i| view::picked(keys, (&mu, &coin, &first), i, &x[i].kept.w).unwrap());
            (view::number(&first, &coin, &picks), picks)
        };
        let ([(d, first), (other, second)], mut tails) =
            ([0, (rules == 0) as usize].map(seen), h.send(&S, &|_| entry(NUMBER, &name, &[&coin])).unwrap());
        let (sums, picks) = (xor(&tails, 0, 160), [&first[0], &second[1]]);
        for j in 0..5 {
            view::wrap(if j == 3 { &other } else { &d }, j, &sums[32 * j..][..32], &mut tails[j][160..]);
        }
        let number = |j: usize, i: usize| {
            let own = |c: usize| h.w.parties[c].point(&picks[i].pick, &x[i].own[c].0, &x[0].own[c].1);
            view::trace(
                &h.value(&[0, 1, j], &[own(0), own(1), view::take_point(&tails[j][160 + POINT * i..])]),
            )
        };
        number(2, 0).wrapping_sub(number(3, 1))
            == h.truth(&x[0], picks[0]).wrapping_sub(h.truth(&x[1], picks[1]))
    };
    FORMS.into_iter().for_each(|form| twins(rule::PAIRS, |rules| play(form, rules)));
}

/// With selectors times wires with equal slots in the place of turns, the points of a response pass the degree of their
/// mask, and their top coefficient gives differences of coefficients of c s_1. On true turns it is zero. With absent
/// holders the turns are those of a load among all seven.
#[test]
fn turns_keep_the_degree_of_the_mask() {
    let play = |turned: bool, absent: bool| {
        let row = Profile::row(5, 7, 2).unwrap();
        let (p, keys) = (Profile { absent, ..row }, keys::deal(&row.terms, &[1; 64]));
        let (mut shares, secret) = ideal::keys(&p, &keys, &[2; 64]);
        let mut other = ideal::keys(&row, &keys, &[2; 64]).0;
        let equal = ideal::unturn(if turned || absent { &mut other } else { &mut shares }, &secret);
        let mut w =
            World { secret: Some(secret.clone()), ..World::of(shares, keys, Seeds::Run(5), (1 << 63, 0)) };
        if absent {
            for (j, mut made) in ideal::batch(&p, &secret, LOAD, &[7; 64]).0.into_iter().enumerate() {
                if let (Items::Load(_, turns), false) = (&mut made.items, turned) {
                    *turns = other[j].points().turns.clone();
                }
                w.parties[j].hold(made, &[0; 48]);
            }
            w.coordinator.hold(&[7; 64], &LOAD, &vec![Vec::new(); 7]).unwrap();
        }
        let mut h = Hand::of(w.small(12, 12), 0);
        let (run, mut answers) = loop {
            let x = h.draw();
            let mut run = h.list(&x, &S, &[b"m"]).unwrap();
            let coin = run.coin.clone();
            let told = h.number(&x, &mut run, &[&coin]).unwrap();
            let shown = [run.points[0], run.points[1], run.points[2]];
            let answers = release(&mut h, &x, &mut run, told, shown).unwrap();
            if h.bit(&x, told) == 1 {
                break (run, answers);
            }
        };
        let sums = xor(&answers, 0, 160);
        (0..5).for_each(|j| view::lock(&run.d, 0, j, &sums[32 * j..][..32], &mut answers[j][160..]));
        let z: Vec<_> =
            answers.iter().map(|a| seed_engine::wire::take_residues(&a[160..], 640).unwrap()).collect();
        let top = |nodes: &[i64], y: &[u64]| {
            let below =
                |i: usize| nodes.iter().filter(|n| **n != nodes[i]).map(|n| nodes[i] - n).product::<i64>();
            let over = |i| Q::inverse(mldsa::ring::from_signed(below(i) as i32) as u64);
            (0..y.len()).fold(0, |s, i| Q::add(s, Q::mul(y[i], over(i))))
        };
        let c = run.picked.as_ref().unwrap().pick.c;
        let times = |s: &dyn Fn(usize) -> i64, i: usize| {
            let term =
                |e: usize| c[e] * s(i - i % 256 + (i + 256 - e) % 256) * if e > i % 256 { -1 } else { 1 };
            (0..256).map(term).sum::<i64>().rem_euclid(mldsa::Q as i64) as u64
        };
        let gap = |s: &dyn Fn(usize) -> i64, a: usize| Q::add(times(s, 2 * a), Q::neg(times(s, 2 * a + 1)));
        (0..640).all(|a| {
            let own = [0, 1].map(|j| gap(&|i| equal[j].data[i] as i64, a));
            let value = gap(&|i| secret[i], a);
            let shown = top(&[1, 2, 3, 4, 5], &z.iter().map(|x| x[a] as u64).collect::<Vec<_>>());
            shown == if turned { 0 } else { top(&[0, -1, 1, 2], &[value, value, own[0], own[1]]) }
        })
    };
    assert!([false, true].iter().all(|absent| play(true, *absent) && play(false, *absent)));
}

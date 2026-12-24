//! The engine against a lying coordinator with two corrupt signers of five, at places 0 and 1. Each lie fails under all
//! rules, and passes or reads a hidden bit once its rule is left out.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod engine_support;
use engine_support::*;
use harness::Meter;
use pingo::engine::ext::{Ext, basis};
use pingo::engine::{Engine, Layout, Next, chain, levels, message_bits, rule, shape};
use pingo::hash::{self, Digest};
use pingo::params::{self, Row};
use pingo::stream;
use rayon::prelude::*;

const FOUR: Layout = Layout { blocks: 1, attempts: 4 };
const PID: Digest = [3; 64];

fn row() -> Row {
    params::row(5, 5, 3).unwrap()
}

/// The honest signers that pass, and whether one holds a false coin.
fn play(without: u32, pids: &[Digest], lie: &mut dyn FnMut(Turn)) -> (usize, bool) {
    let out = run(&mut Meter::new(5), &group(&row(), 1), pids, FOUR, without, lie);
    let want: Vec<u16> = plain(&row(), 1, &PID, FOUR).iter().map(|(e, rho)| (e + rho) % 8192).collect();
    let passed: Vec<_> = out[2..].iter().flatten().collect();
    (passed.len(), passed.iter().any(|c| c.masked != want))
}

/// Nobody passes under all rules, and all pass with a false coin without the named ones.
fn needs(without: u32, lie: &dyn Fn(&mut Seen, Turn)) {
    for (rules, want) in [(0, (0, false)), (without, (3, true))] {
        let mut seen = Seen { g: PID, weights: Vec::new(), coins: Vec::new(), without };
        assert_eq!(play(rules, &[PID; 5], &mut |t| lie(&mut seen, t)), want);
    }
}

/// What the coordinator computes from its own replies, as if the named rules were left out.
struct Seen {
    g: Digest,
    weights: Vec<Ext>,
    coins: Vec<Ext>,
    without: u32,
}

fn elements(mut s: mldsa::keccak::Stream, n: usize) -> Vec<Ext> {
    let mut b = vec![0u8; 32 * n];
    s.squeeze(&mut b);
    b.chunks(32).map(Ext::decode).collect()
}

impl Seen {
    fn note(&mut self, r: usize, reply: &[u8], count: usize) {
        let read = self.without & if r <= 25 { rule::WEIGHTS } else { rule::COINS } == 0;
        let (g, coins) = chain(r, &self.g, if read { reply } else { &[] });
        self.g = g;
        if r == 25 {
            self.weights = elements(coins, shape(&row()).len() * count);
        } else if r > 25 {
            self.coins.extend(elements(coins, 1));
        }
    }

    /// Flips the top bit of the first coin in round 25, and follows the view.
    fn top(&mut self, t: &mut Turn) {
        if t.round == 25 {
            t.replies.iter_mut().for_each(|r| r[0] ^= 1);
        }
        if !t.last {
            self.note(t.round, &t.replies[2], 4);
        }
    }

    /// The weight of the flipped bit.
    fn flipped(&self) -> Ext {
        self.weights[self.weights.len() - 4]
    }
}

fn add(to: &mut [u8], x: &Ext) {
    let mut b = Vec::new();
    x.encode(&mut b);
    to.iter_mut().zip(b).for_each(|(a, b)| *a ^= b);
}

/// Bits x with the sum of x_n columns[n] equal to the goal, if there are such.
fn solve(columns: &[Ext], goal: Ext) -> Option<Vec<bool>> {
    let lead = |x: &Ext| (0..256).find(|i| x.0[i / 32] >> (i % 32) & 1 == 1);
    let mut pivots: Vec<Option<(Ext, Vec<bool>)>> = vec![None; 256];
    let reduce = |pivots: &[Option<(Ext, Vec<bool>)>], mut x: Ext, mut tag: Vec<bool>| {
        while let Some((p, t)) = lead(&x).and_then(|i| pivots[i].as_ref()) {
            x = x.plus(p);
            tag.iter_mut().zip(t).for_each(|(a, b)| *a ^= b);
        }
        (x, tag)
    };
    for (n, c) in columns.iter().enumerate() {
        let (x, tag) = reduce(&pivots, *c, (0..columns.len()).map(|i| i == n).collect());
        if let Some(i) = lead(&x) {
            pivots[i] = Some((x, tag));
        }
    }
    let (left, tag) = reduce(&pivots, goal, vec![false; columns.len()]);
    (left == Ext::ZERO).then_some(tag)
}

#[test]
fn each_false_reply_is_refused_and_the_true_run_passes() {
    assert_eq!(play(0, &[PID; 5], &mut |_| {}), (3, false));
    let rounds = 25 + levels(&row(), FOUR).len() + 2;
    for r in 1..=rounds {
        for who in [0..5, 4..5] {
            let lie = &mut |t: Turn| {
                if t.round == r {
                    t.replies[who.clone()].iter_mut().for_each(|x| x[0] ^= 2);
                }
            };
            // A false last reply to one signer stops that signer alone.
            let want = if r == rounds && who.len() == 1 { 2 } else { 0 };
            assert_eq!(play(0, &[PID; 5], lie), (want, false), "round {r}");
        }
    }
    assert_eq!(play(0, &[PID, PID, PID, PID, [4; 64]], &mut |_| {}), (0, false));
}

/// One bit at each place of the circuit and in each value of a level, in turn.
#[test]
fn each_place_stands_in_the_check() {
    let mut runs = 0;
    for r in 1..=25 + levels(&row(), FOUR).len() + 1 {
        let (bits, step) = (message_bits(&row(), FOUR, r), if r <= 25 { 4 } else { 256 });
        for place in 0..bits / step {
            let at = step * place + (7 * place + r) % step;
            let lie = &mut |t: Turn| {
                if t.round == r {
                    t.replies.iter_mut().for_each(|x| x[at / 8] ^= 1 << (at % 8));
                }
            };
            assert_eq!(play(0, &[PID; 5], lie), (0, false), "round {r}, place {place}");
            runs += 1;
        }
    }
    assert!(runs > 169 + 14);
}

/// At a coin that is a node each signer stops, also on a true view.
#[test]
fn a_coin_at_a_node_stops_the_run() {
    let mut last = 0;
    assert_eq!(play(rule::HASHED_COIN, &[PID; 5], &mut |t| last = t.round), (0, false));
    assert_eq!(last, 26);
}

#[test]
fn malformed_replies_are_refused() {
    let (layout, held) = (Layout { blocks: 1, attempts: 3 }, group(&row(), 1));
    let rounds = 25 + levels(&row(), layout).len() + 2;
    let mut filled = 0;
    for r in 1..=rounds {
        for kind in 0..4 {
            let bits = message_bits(&row(), layout, r);
            if kind == 3 && bits.is_multiple_of(8) {
                continue;
            }
            filled += (kind == 3) as usize;
            let mut silent = true;
            let out = run(&mut Meter::new(5), &held, &[PID; 5], layout, 0, &mut |t| {
                silent &= t.round <= r;
                if t.round == r {
                    let mut x = t.replies[3].to_vec();
                    match kind {
                        0 => x.clear(),
                        1 => drop(x.pop()),
                        2 => x.push(0),
                        _ => *x.last_mut().unwrap() |= 0x80,
                    }
                    t.replies[3] = x;
                }
            });
            assert!(out[3].is_err() && silent, "round {r}, change {kind}");
        }
    }
    assert!(filled > 10);
}

#[test]
fn open_places_stand_in_the_batch() {
    needs(rule::OPEN_OUTPUTS, &|seen, mut t| seen.top(&mut t));
}

#[test]
fn weights_read_all_replies() {
    let mut ahead = Seen { g: PID, weights: Vec::new(), coins: Vec::new(), without: rule::WEIGHTS };
    (1..=25).for_each(|r| ahead.note(r, &[], 4));
    let pick = solve(&ahead.weights[..400], ahead.flipped()).expect("400 weights span the field");
    needs(rule::WEIGHTS, &|seen, mut t| {
        let before: usize = (1..t.round.min(26)).map(|r| message_bits(&row(), FOUR, r)).sum();
        for i in 0..if t.round <= 25 { message_bits(&row(), FOUR, t.round) } else { 0 } {
            if before + i < 400 && pick[before + i] {
                t.replies.iter_mut().for_each(|x| x[i / 8] ^= 1 << (i % 8));
            }
        }
        seen.top(&mut t);
    });
}

/// If the weights read the last reply alone, the coordinator could fix it ahead, guess its error and cancel it.
#[test]
fn weights_read_the_replies_before_the_last() {
    let cases = (0..4u8).flat_map(|reply| (1..16).map(move |error| (reply, error))).collect::<Vec<_>>();
    cases.par_iter().for_each(|&(reply, error)| {
        let weights = elements(chain(25, &PID, &[reply]).1, shape(&row()).len() * 4);
        let top = &weights[weights.len() - 4..];
        let goal = (0..4).filter(|k| error >> k & 1 == 1).fold(Ext::ZERO, |x, k| x.plus(&top[k]));
        let pick = solve(&weights[..400], goal).expect("400 weights span the field");
        let lie = &mut |t: Turn| {
            let before: usize = (1..t.round.min(26)).map(|r| message_bits(&row(), FOUR, r)).sum();
            for i in 0..if t.round < 25 { message_bits(&row(), FOUR, t.round) } else { 0 } {
                if before + i < 400 && pick[before + i] {
                    t.replies.iter_mut().for_each(|x| x[i / 8] ^= 1 << (i % 8));
                }
            }
            if t.round == 25 {
                t.replies.iter_mut().for_each(|x| x[0] = reply);
            }
        };
        assert_eq!(play(0, &[PID; 5], lie), (0, false), "reply {reply}, error {error}");
    });
}

#[test]
fn the_chain_reads_round_digest_and_reply() {
    let both = |r, before: &Digest, reply: &[u8]| {
        let (g, coins) = chain(r, before, reply);
        (g, elements(coins, 1)[0])
    };
    let one = both(3, &PID, &[1]);
    assert!(one == both(3, &PID, &[1]));
    for other in [both(4, &PID, &[1]), both(3, &[4; 64], &[1]), both(3, &PID, &[2])] {
        assert!(other.0 != one.0 && other.1 != one.1);
    }
}

#[test]
fn a_coin_reads_the_replies_of_its_level() {
    needs(rule::COINS, &|seen, mut t| {
        if t.round == 26 {
            let b = levels(&row(), FOUR)[0];
            let w = basis(2 * b - 1, &elements(chain(26, &seen.g, &[]).1, 1)[0]);
            let root = (1..255).fold(w[b], |y, _| y.times(&y).times(&w[b]));
            let mend = seen.flipped().times(&w[0]).times(&root.times(&root));
            t.replies.iter_mut().for_each(|x| add(&mut x[32 * (b - 1)..], &mend));
        }
        seen.top(&mut t);
    });
}

#[test]
fn the_blind_hides_the_error() {
    needs(rule::BLIND, &|seen, mut t| {
        seen.top(&mut t);
        if t.last {
            let plan = levels(&row(), FOUR);
            let at = |(b, coin): (&usize, &Ext)| basis(2 * b - 1, coin)[0];
            let error = plan.iter().zip(&seen.coins).map(at).fold(seen.flipped(), |e, w| e.times(&w));
            t.replies.iter_mut().for_each(|x| add(x, &error));
        }
    });
}

#[test]
fn each_target_has_its_own_blind() {
    needs(rule::BLIND_TARGET, &|seen, mut t| {
        seen.top(&mut t);
        if t.last {
            let gap = Ext::decode(&t.replies[0]).plus(&t.engines[0].kept().unwrap());
            t.replies.iter_mut().for_each(|x| add(x, &gap));
        }
    });
}

#[test]
fn blinds_and_pads_name_the_target() {
    needs(rule::BLIND_TARGET | rule::PAD_TARGET, &|seen, mut t| {
        seen.top(&mut t);
        for v in 2..if t.last { 5 } else { 0 } {
            t.replies[v] = t.sent[v][..32].to_vec();
        }
    });
}

/// With one pad for all targets, the cheaters know the error at their two points and at zero, and so at all points. Two
/// messages of an honest signer then give the hidden part of the sum of two blinds.
#[test]
fn pads_name_the_target() {
    let held = group(&row(), 1);
    let inverse = |x: Ext| {
        let root = (1..255).fold(x, |y, _| y.times(&y).times(&x));
        root.times(&root)
    };
    needs(rule::PAD_TARGET, &|seen, mut t| {
        seen.top(&mut t);
        if !t.last {
            return;
        }
        // The part of the point of j of the sum of the blinds of v and w that reads no hidden seed.
        let known = |j: usize, v: usize, w: usize| {
            let (s, mut b) = (&held[j].seeds, [0u8; 160]);
            (0..s.sets.len()).filter(|&i| s.sets[i] != 3).fold(Ext::ZERO, |sum, i| {
                stream::one("pingo/coin-blind", &s.seeds[i], s.groups[i], &seen.g).squeeze(&mut b);
                sum.plus(&Ext::decode(&b[32 * v..]).plus(&Ext::decode(&b[32 * w..])).scale(phi(s.sets[i], j)))
            })
        };
        let toward = |j: usize, v: usize| Ext::decode(&t.sent[j][32 * (v - (v > j) as usize)..]);
        let both =
            |j: usize, v: usize, w: usize| toward(j, v).plus(&toward(j, w)).scale(over(1, lagrange(j)));
        let plan = levels(&row(), FOUR);
        let at = |(b, coin): (&usize, &Ext)| basis(2 * b - 1, coin)[0];
        let zero = plan.iter().zip(&seen.coins).map(at).fold(seen.flipped(), |e, w| e.times(&w));
        let nodes = [
            zero,
            both(0, 2, 3).times(&inverse(known(0, 2, 3))),
            both(1, 2, 3).times(&inverse(known(1, 2, 3))),
        ];
        let error = |j: usize| {
            basis(3, &Ext::small(j as u8 + 1))
                .iter()
                .zip(&nodes)
                .fold(Ext::ZERO, |s, (w, x)| s.plus(&w.times(x)))
        };
        for v in 2..5 {
            let j = 2 + (v - 1) % 3;
            let hidden =
                both(j, v, 0).times(&inverse(error(j))).plus(&known(j, v, 0)).scale(over(1, phi(3, j)));
            let blinds = known(v, v, 0).plus(&hidden.scale(phi(3, v)));
            let own = toward(v, 0).plus(&blinds.times(&error(v)).scale(lagrange(v)));
            t.replies[v].clear();
            own.encode(&mut t.replies[v]);
        }
    });
}

const WIDE: Layout = Layout { blocks: 100, attempts: 4 };

fn times(a: u8, b: u8) -> u8 {
    let x = Ext::small(a).scale(b);
    (0..8).fold(0, |s, c| s | (x.0[c] as u8) << c)
}

fn over(a: u8, b: u8) -> u8 {
    (0..=255).find(|&x| times(x, b) == a).unwrap()
}

fn phi(u: u32, j: usize) -> u8 {
    (0..5).filter(|p| u >> p & 1 == 1).fold(1, |w, p| times(w, over((j as u8 + 1) ^ (p + 1), p + 1)))
}

fn lagrange(j: usize) -> u8 {
    (0..5u8).filter(|&l| l as usize != j).fold(1, |w, l| times(w, over(l + 1, (l + 1) ^ (j as u8 + 1))))
}

/// For a row of the stream of drawn values: the part of the point of j that the cheaters know, and the hidden piece.
fn split(held: &Held, at: usize) -> (Vec<u8>, Vec<u8>) {
    let (mut known, mut hidden, mut s) = (vec![0u8; 400], vec![0u8; 400], vec![0u8; 56 * (at + 1)]);
    for (i, &u) in held.seeds.sets.iter().enumerate() {
        stream::one("pingo/coin-draw", &held.seeds.seeds[i], held.seeds.groups[i], &PID).squeeze(&mut s);
        for k in 0..400 {
            let bit = s[56 * at + k / 8] >> (k % 8) & 1;
            if u == 3 { hidden[k] = bit } else { known[k] ^= bit * phi(u, held.place) }
        }
    }
    (known, hidden)
}

/// Takes off a message the pads that the cheaters know.
fn bare(held: &Held, r: usize, view: &Digest, mut message: Vec<u8>) -> Vec<u8> {
    let (input, mut pad) = ([&hash::number(r)[..], view].concat(), vec![0u8; message.len()]);
    for l in 0..2 {
        let pair = 1 << held.set[l] | 1 << held.set[held.place];
        stream::one("pingo/coin-pad", &held.pairs[l], pair, &input).squeeze(&mut pad);
        message.iter_mut().zip(&pad).for_each(|(m, p)| *m ^= p);
    }
    message
}

#[test]
fn pads_hide_the_factors_of_a_product() {
    let held = group(&row(), 1);
    let right = |without: u32, strip: bool| {
        // The first output is the product of the first two fair bits, under the first mask.
        let parts: Vec<_> = (2..5).map(|j| [0, 1, 94 + row().chain].map(|at| split(&held[j], at))).collect();
        let first = |j: usize| Engine::start_without(&held[j].parts(), &PID, WIDE, without).unwrap().1;
        let sent: Vec<_> =
            (2..5).map(|j| if strip { bare(&held[j], 1, &PID, first(j)) } else { first(j) }).collect();
        let guess = |k: usize| {
            let fits = |g: u8| {
                (0..3).all(|j| {
                    let at = |n: usize| parts[j][n].0[k] ^ ((g >> n & 1) * phi(3, j + 2));
                    times(lagrange(j + 2), times(at(0), at(1)) ^ at(2)) & 1 == sent[j][k / 8] >> (k % 8) & 1
                })
            };
            ((0..8).filter(|&g| fits(g)).map(|g| 2 * (g as i32 & 1) - 1).sum::<i32>() > 0) as u8
        };
        (0..400).filter(|&k| guess(k) == parts[0][0].1[k]).count()
    };
    // The better of two readings, with the known pads taken off or left on.
    let [with, without] = [0, rule::PADS].map(|rules| right(rules, true).max(right(rules, false)));
    assert!((160..240).contains(&with) && without > 260, "{with} {without}");
}

#[test]
fn pads_read_the_view() {
    let held = group(&row(), 1);
    let j = (2..5).find(|&j| times(lagrange(j), phi(3, j)) & 1 == 1).unwrap();
    let right = |without: u32, chained: bool| {
        // Two runs on one name, whose first replies differ at h_2 of the first block. Round 2 multiplies it by bit 3.
        let second = |flip: u8| {
            let mut reply = vec![0u8; message_bits(&row(), WIDE, 1) / 8];
            reply[300..350].fill(flip);
            let view = if chained { chain(1, &PID, &reply).0 } else { PID };
            let e = Engine::start_without(&held[j].parts(), &PID, WIDE, without).unwrap().0;
            let Ok(Next::Send(_, out)) = e.step_on(&held[j].parts(), &reply) else { panic!("a message") };
            bare(&held[j], 2, &view, out)
        };
        let ((one, two), (known, hidden)) = ((second(0), second(0xff)), split(&held[j], 6));
        let gap = |k: usize| (one[250 + k / 8] ^ two[250 + k / 8]) >> (k % 8) & 1;
        (0..400).filter(|&k| gap(k) ^ times(lagrange(j), known[k]) & 1 == hidden[k]).count()
    };
    let [with, without] = [0, rule::VIEW].map(|rules| right(rules, true).max(right(rules, false)));
    assert!((160..240).contains(&with) && without == 400, "{with} {without}");
}

#[test]
fn the_last_mask_hides_the_left_factors() {
    let (one, held) = (Layout { blocks: 1, attempts: 1 }, group(&row(), 1));
    let (plan, places) = (levels(&row(), one), shape(&row()));
    let right = |without: u32| {
        let found = |name: u8| {
            let (pid, mut x) = ([name; 64], Ext::ZERO);
            let mut seen = Seen { g: pid, weights: Vec::new(), coins: Vec::new(), without: 0 };
            run(&mut Meter::new(5), &held, &[pid; 5], one, without, &mut |t| {
                if !t.last {
                    seen.note(t.round, &t.replies[0], 1);
                    x = if t.round > 25 { Ext::decode(&t.replies[0]) } else { x };
                }
            });
            let spread = |f: Vec<Ext>, (b, coin): (&usize, &Ext)| {
                f.iter().flat_map(|a| basis(*b, coin).into_iter().map(move |w| w.times(a))).collect()
            };
            let factors: Vec<Ext> = plan.iter().zip(&seen.coins).fold(vec![Ext::small(1)], spread);
            let of = places.iter().enumerate().flat_map(|(p, &n)| vec![p; n]);
            let columns: Vec<Ext> = of.zip(&factors).map(|(p, f)| f.times(&seen.weights[p])).collect();
            // The left factors of the last twelve products are w_0 to w_11, the low bits of the sum of the masks.
            let low =
                solve(&columns, x).map(|s| (0..12).map(|l| (s[s.len() - 12 + l] as u16) << l).sum::<u16>());
            low == Some(plain(&row(), 1, &pid, one)[0].1 % 4096)
        };
        (0..12).filter(|&name| found(name)).count()
    };
    let (with, without) = (right(0), right(rule::LAST_MASK));
    assert!(with == 0 && without >= 10, "{with} {without}");
}

/// Less its pads on the last digest, each message of Verdict is a blind times one point of the error, and this point is
/// gamma (X + x) + x Y + Z: less the first term it is affine in the reply x to Open.
#[test]
fn verdicts_read_the_digest_and_gamma() {
    let (held, j, open) = (group(&row(), 1), 2, 25 + levels(&row(), FOUR).len() + 1);
    let inverse = |x: Ext| {
        let root = (1..255).fold(x, |y, _| y.times(&y).times(&x));
        root.times(&root)
    };
    let unpadded = |label: &str, input: &[u8], message: &[u8]| {
        let (mut out, mut pad) = (message.to_vec(), [0u8; 32]);
        for l in (0..5).filter(|&l| l != j) {
            stream::one(label, &held[j].pairs[l], 1 << held[j].set[l] | 1 << held[j].set[j], input)
                .squeeze(&mut pad);
            out.iter_mut().zip(&pad).for_each(|(m, p)| *m ^= p);
        }
        Ext::decode(&out).scale(over(1, lagrange(j)))
    };
    let rest = |flip: u8| {
        let mut seen = Seen { g: PID, weights: Vec::new(), coins: Vec::new(), without: 0 };
        let (mut first, mut errors) = (Ext::ZERO, Vec::new());
        run(&mut Meter::new(5), &held, &[PID; 5], FOUR, 0, &mut |t| {
            if t.round == open {
                t.replies.iter_mut().for_each(|x| x[0] ^= flip);
                let own =
                    unpadded("pingo/coin-pad", &[&hash::number(open)[..], &seen.g].concat(), &t.sent[j]);
                first = own.plus(&Ext::decode(&t.replies[j]));
            }
            if !t.last {
                return seen.note(t.round, &t.replies[j], 4);
            }
            let (s, mut b) = (&held[j].seeds, [0u8; 160]);
            for v in (0..5).filter(|&v| v != j) {
                let blind = (0..s.sets.len()).fold(Ext::ZERO, |sum, i| {
                    stream::one("pingo/coin-blind", &s.seeds[i], s.groups[i], &seen.g).squeeze(&mut b);
                    sum.plus(&Ext::decode(&b[32 * v..]).scale(phi(s.sets[i], j)))
                });
                let (input, at) = ([&seen.g[..], &hash::number(v)].concat(), 32 * (v - (v > j) as usize));
                errors.push(
                    unpadded("pingo/coin-verdict", &input, &t.sent[j][at..at + 32]).times(&inverse(blind)),
                );
            }
        });
        assert!(errors.len() == 4 && errors.iter().all(|e| *e == errors[0]));
        (errors[0], errors[0].plus(&seen.coins.last().unwrap().times(&first)))
    };
    let all = [0, 1, 2, 3].map(rest);
    let sum = |of: &dyn Fn(&(Ext, Ext)) -> Ext| all.iter().fold(Ext::ZERO, |s, x| s.plus(&of(x)));
    assert!(sum(&|x| x.1) == Ext::ZERO && sum(&|x| x.0) != Ext::ZERO);
}

/// One false bit in each round, at the ends of words and runs of a pool of 70 attempts.
#[test]
fn each_output_stands_in_the_check_at_late_attempts() {
    let (layout, held) = (Layout { blocks: 7, attempts: 10 }, group(&row(), 1));
    let passed = |r: usize, at: usize| {
        let lie = &mut |t: Turn| {
            if t.round == r {
                t.replies.iter_mut().for_each(|x| x[at / 8] ^= 1 << (at % 8));
            }
        };
        run(&mut Meter::new(5), &held, &[PID; 5], layout, 0, lie).iter().flatten().count()
    };
    assert_eq!(passed(0, 0), 5);
    let cases = (1..26).flat_map(|r| [31, 32, 63, 64, 69].map(|k| (r, k))).collect::<Vec<_>>();
    cases.par_iter().for_each(|&(r, k)| {
        let outputs = message_bits(&row(), layout, r) / 70;
        let o = if r < 13 { (7 * r + k) % outputs } else { outputs - 1 };
        assert_eq!(passed(r, 70 * o + k), 0, "round {r}, output {o}, attempt {k}");
    });
}

/// Two false bits of one output, 32 or 64 attempts apart, or of two outputs at one attempt, have weights of their own.
#[test]
fn two_false_bits_do_not_cancel() {
    let (layout, held) = (Layout { blocks: 7, attempts: 10 }, group(&row(), 1));
    let cases = (1..26).flat_map(|r| [32, 64, 70].map(|apart| (r, apart))).collect::<Vec<_>>();
    cases.par_iter().filter(|c| message_bits(&row(), layout, c.0) > 3 + c.1).for_each(|&(r, apart)| {
        let lie = &mut |t: Turn| {
            for at in [3, 3 + apart].into_iter().filter(|_| t.round == r) {
                t.replies.iter_mut().for_each(|x| x[at / 8] ^= 1 << (at % 8));
            }
        };
        let passed = run(&mut Meter::new(5), &held, &[PID; 5], layout, 0, lie).iter().flatten().count();
        assert_eq!(passed, 0, "round {r}, {apart} bits apart");
    });
}

/// Two false bits at one attempt, in the last outputs of two rounds, have weights of their own too.
#[test]
fn false_bits_of_two_rounds_do_not_cancel() {
    let cases = (1..26).flat_map(|r| (r + 1..26).map(move |s| [r, s])).collect::<Vec<_>>();
    cases.par_iter().for_each(|rounds| {
        let lie = &mut |t: Turn| {
            if rounds.contains(&t.round) {
                let at = message_bits(&row(), FOUR, t.round) - 3;
                t.replies.iter_mut().for_each(|x| x[at / 8] ^= 1 << (at % 8));
            }
        };
        assert_eq!(play(0, &[PID; 5], lie), (0, false), "rounds {rounds:?}");
    });
}

/// The reply to Open, less its factor times the element after all masks of rows and levels, is a sum of weighted left
/// factors, whose last twelve are the low bits of the sum of the masks. No mask of a level serves in its place.
#[test]
fn the_last_mask_is_an_element_of_its_own() {
    let (one, held) = (Layout { blocks: 1, attempts: 1 }, group(&row(), 1));
    let (plan, outputs) = (levels(&row(), one), shape(&row()));
    let (mut seen, mut x) = (Seen { g: PID, weights: Vec::new(), coins: Vec::new(), without: 0 }, Ext::ZERO);
    run(&mut Meter::new(5), &held, &[PID; 5], one, 0, &mut |t| {
        if !t.last {
            seen.note(t.round, &t.replies[0], 1);
            x = if t.round > 25 { Ext::decode(&t.replies[0]) } else { x };
        }
    });
    let spread = |f: Vec<Ext>, (b, coin): (&usize, &Ext)| {
        f.iter().flat_map(|a| basis(*b, coin).into_iter().map(move |w| w.times(a))).collect()
    };
    let factors: Vec<Ext> = plan.iter().zip(&seen.coins).fold(vec![Ext::small(1)], spread);
    let of = outputs.iter().enumerate().flat_map(|(p, &n)| vec![p; n]);
    let columns: Vec<Ext> = of.zip(&factors).map(|(p, f)| f.times(&seen.weights[p])).collect();
    let (rows, masks) =
        (94 + row().chain + outputs.len() - 13, plan.iter().map(|b| 2 * b - 2).sum::<usize>());
    let (mut sum, mut piece) =
        (vec![0u8; 8 * rows + 32 * (masks + 1)], vec![0u8; 8 * rows + 32 * (masks + 1)]);
    for (j, s) in held.iter().map(|h| &h.seeds).enumerate() {
        // Each set counts at its first holder.
        for i in (0..s.sets.len()).filter(|&i| s.sets[i].trailing_ones() as usize == j) {
            stream::one("pingo/coin-draw", &s.seeds[i], s.groups[i], &PID).squeeze(&mut piece);
            sum.iter_mut().zip(&piece).for_each(|(a, b)| *a ^= b);
        }
    }
    let fits = |m: usize| {
        let element = Ext::decode(&sum[8 * rows + 32 * m..]);
        let bits = solve(&columns, x.plus(&factors[columns.len()].times(&element)));
        let low = bits.map(|s| (0..12).map(|l| (s[s.len() - 12 + l] as u16) << l).sum::<u16>());
        low == Some(plain(&row(), 1, &PID, one)[0].1 % 4096)
    };
    assert!(fits(masks) && !(0..masks).any(fits));
}

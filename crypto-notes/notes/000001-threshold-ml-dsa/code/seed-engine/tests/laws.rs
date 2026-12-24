//! Premises of the ties to Lean (lean/LAWS.md), played against the crate.
mod common;

use common::programs::all;
use common::{End, Moves, Play, Turn, batch, bit, dealt, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Terms;
use seed_engine::program::{Family, Form, Parties, Plan, Program, Public, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, hash};

/// What a call says of the values: a gate, or a row with its wire or public vector. Numbers are places in the lists.
enum Said {
    Xor(usize, usize),
    Not(usize),
    And(usize, usize),
    Flip(usize, usize),
    Sum(Vec<usize>, bool),
    Concat(Vec<(usize, usize, usize)>),
    Kept(Vec<(usize, usize)>, Option<usize>),
    Free,
}

/// A wire with its slot and count.
type Made = (Wire, usize, usize, Said);
/// A public vector with its count and form.
type Opened = (Public, usize, Vec<(usize, usize)>, Option<usize>);

/// A program of random calls on bits.
struct Circuit {
    terms: Terms,
    plan: Plan,
    wires: Vec<Made>,
    opened: Vec<Opened>,
}

impl Play for Circuit {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

fn numbers(case: usize) -> impl FnMut(usize) -> usize {
    let mut x = hash::oracle("seed-engine/laws", &[&case.to_le_bytes()]);
    move |under| {
        let mut b = [0; 4];
        x.squeeze(&mut b);
        u32::from_le_bytes(b) as usize % under
    }
}

impl Circuit {
    fn new(t: &Terms, next: &mut impl FnMut(usize) -> usize) -> Circuit {
        let among = match t.slots {
            1 => parties(t.f, 2 * t.f + 1 + next(t.n - 2 * t.f), t.n),
            _ => Parties { folds: t.n <= 3 * t.f, ..all(t) },
        };
        let (mut p, count) = (Program::new(t, among), [1, 63, 64, 65, 1 + next(700)][next(5)]);
        let (mut wires, mut opened): (Vec<Made>, Vec<Opened>) = Default::default();
        p.check_ring(22);
        for k in 0..60 * t.slots {
            let s = k % t.slots;
            p.turn_to(s);
            let here: Vec<_> = (0..wires.len()).filter(|&w| wires[w].1 == s && wires[w].2 == count).collect();
            if here.len() < 3 {
                wires.push((p.source(Family::All, Ring::Bit, count), s, count, Said::Free));
                p.output(wires[wires.len() - 1].0);
                continue;
            }
            let picked: Vec<_> = (0..7).map(|_| here[next(here.len())]).collect();
            let (a, b, some, flag) = (picked[0], picked[1], &picked[..1 + next(7)], next(2) == 1);
            let pairs: Vec<_> = some.as_chunks().0.iter().map(|&[x, y]| (x, y)).collect();
            let linear = (flag || pairs.is_empty()).then_some(picked[6]);
            let w = |i: usize| wires[i].0;
            let products = pairs.iter().map(|x| (w(x.0), w(x.1))).collect();
            let form = Form { products, linear: linear.map(w), star: None };
            let panel = if t.slots > 1 || flag { among.preparers } else { among.wide };
            let u = next(opened.len().max(1));
            let (wire, lanes, said) = match 1 + next(9) {
                1 => (p.xor(w(a), w(b)), count, Said::Xor(a, b)),
                2 => (p.not(w(a)), count, Said::Not(a)),
                3 if !opened.is_empty() => (p.and(w(a), opened[u].0), count, Said::And(a, u)),
                4 if !opened.is_empty() => (p.flip(w(a), opened[u].0), count, Said::Flip(a, u)),
                5 => {
                    let parts: Vec<_> = some.iter().map(|&i| w(i)).collect();
                    (p.sum_of(&parts, flag), count, Said::Sum(some.to_vec(), flag))
                }
                6 => {
                    // The lanes of a from a cut on, those of b before it, and at times some more.
                    let (cut, more) = (next(count), next(count) * flag as usize);
                    let parts = vec![(a, cut, count - cut), (b, 0, cut), (picked[2], count - more, more)];
                    let named: Vec<_> = parts.iter().map(|x| (w(x.0), x.1, x.2)).collect();
                    (p.concat(&named), count + more, Said::Concat(parts))
                }
                7 => (p.keep(form, panel, 0), count, Said::Kept(pairs, linear)),
                8 => {
                    let under = p.source(Family::All, Ring::Z(1 + next(22)), count);
                    (p.keep_under(form, panel, 0, under).0, count, Said::Kept(pairs, linear))
                }
                9 => {
                    opened.push((p.open(form, panel, 0), count, pairs, linear));
                    continue;
                }
                _ => (p.source(Family::All, Ring::Bit, count), count, Said::Free),
            };
            p.output(wire);
            wires.push((wire, s, lanes, said));
        }
        Circuit { terms: *t, plan: p.finish().unwrap(), wires, opened }
    }

    /// The bits that the points of these holders share, wire by wire, or None if a value is no bit.
    fn values(&self, end: &End, from: Set) -> Option<Vec<Vec<u32>>> {
        let e = self.terms.small();
        let read = |&(w, s, count, _): &Made| {
            let words = count.div_ceil(64);
            let mut sum = vec![0; e.m * words];
            for j in members(from) {
                e.add_scaled(&mut sum, end.run(j).bits(w), words, e.lagrange_at(from, j, self.terms.slot(s)));
            }
            sum[words..].iter().all(|&x| x == 0).then(|| (0..count).map(|l| bit(&sum, l)).collect())
        };
        self.wires.iter().map(read).collect()
    }

    /// Whether the values are true of each gate and row.
    fn holds(&self, x: &[Vec<u32>], run: &Run) -> bool {
        let u = |p: usize, l| bit(run.public_bits(self.opened[p].0), l);
        let form = |pairs: &[(usize, usize)], linear: Option<usize>, l: usize| {
            pairs.iter().fold(linear.map_or(0, |a| x[a][l]), |sum, &(a, b)| sum ^ x[a][l] & x[b][l])
        };
        let wire = |(w, (_, _, count, said)): (usize, &Made)| {
            (0..*count).all(|l| match said {
                Said::Xor(a, b) => x[w][l] == x[*a][l] ^ x[*b][l],
                Said::Not(a) => x[w][l] == 1 ^ x[*a][l],
                Said::And(a, p) => x[w][l] == x[*a][l] & u(*p, l),
                Said::Flip(a, p) => x[w][l] == x[*a][l] ^ u(*p, l),
                Said::Sum(all, one) => x[w][l] == all.iter().fold(*one as u32, |sum, &a| sum ^ x[a][l]),
                Said::Concat(parts) => {
                    Some(&x[w][l]) == parts.iter().flat_map(|&(a, at, len)| &x[a][at..at + len]).nth(l)
                }
                Said::Kept(pairs, linear) => x[w][l] == form(pairs, *linear, l),
                Said::Free => true,
            })
        };
        let row = |(p, o): (usize, &Opened)| (0..o.1).all(|l| u(p, l) == form(&o.2, o.3, l));
        self.wires.iter().enumerate().all(wire) && self.opened.iter().enumerate().all(row)
    }
}

/// Refine.SeedEngine.Laws.OnLanes: the shared bits of a batch that passes are true of the gates xor, not, and, flip, sum
/// and concat and of the rows of kept and open places, in each lane. In two of three batches the coordinator flips a
/// bit in the replies of one round, toward all or toward one holder.
#[test]
fn law_on_lanes() {
    let rows =
        [(3, 1, 1), (4, 1, 2), (5, 2, 1), (6, 2, 2), (7, 2, 3), (9, 3, 1), (9, 3, 3), (10, 3, 4), (13, 4, 5)];
    let (mut passed, mut stopped) = (0, 0);
    for case in 0..405 {
        let ((n, f, slots), mut next) = (rows[case % 9], numbers(case));
        let t = Terms { slots, ..terms(n, f) };
        let (circuit, seeds) = (Circuit::new(&t, &mut next), Seeds::Run(case as u64));
        let (lies, round, toward) = (case / 9 % 3, 1 + next(circuit.plan.rounds()), next(n));
        let (at, flip) = (next(1 << 20), 1 << next(8));
        let mut lie = |turn: Turn| {
            for (v, reply) in turn.replies.iter_mut().enumerate() {
                if turn.step == round && !reply.is_empty() && (lies == 1 || (lies == 2 && v == toward)) {
                    let len = reply.len();
                    reply[at % len] ^= flip;
                }
            }
        };
        let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
        let end = batch(&mut Meter::new(n), &dealt(&t, seeds), &circuit, seeds, 0, moves);
        let passing: Vec<_> = (0..n).filter(|&j| end.ends[j].is_ok()).collect();
        assert!(lies > 0 || passing.len() == n, "case {case}");
        if passing.len() <= f {
            stopped += 1;
            continue;
        }
        // Each holder that passes reads with the f next ones that pass.
        let from = |i: usize| (0..=f).fold(0, |set, k| set | 1 << passing[(i + k) % passing.len()]);
        let x = circuit.values(&end, from(0)).expect("bits");
        for (i, &j) in passing.iter().enumerate() {
            assert!(
                circuit.values(&end, from(i)).as_ref() == Some(&x) && circuit.holds(&x, end.run(j)),
                "case {case}"
            );
        }
        passed += 1;
    }
    println!("{passed} batches passed at more than f holders, and {stopped} did not");
    assert!(passed >= 135 && stopped >= 135);
}

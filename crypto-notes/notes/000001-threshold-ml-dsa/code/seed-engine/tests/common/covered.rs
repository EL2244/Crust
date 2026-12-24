//! Families, folds on slots and parts of replies.
use super::{End, Play, terms};
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::family::Family;
use seed_engine::keys::{Keys, Terms, sets};
use seed_engine::program::{Family as Sets, Form, Parties, Plan, Program, Public, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, Set};

/// The twelve lines of the affine plane of order three: three points with the sum zero.
pub fn plane() -> Vec<Set> {
    let zero = |u: Set, by: usize| members(u).iter().map(|j| j / by % 3).sum::<usize>() % 3 == 0;
    sets(9, 3, 0).into_iter().filter(|&u| zero(u, 1) && zero(u, 3)).collect()
}

/// They cover all pairs.
pub fn lines() -> Family {
    Family::covering(9, 2, 3, &plane()).unwrap()
}

/// Three pairs cover each of six holders, and a family for three signers stands beside them.
pub fn pairs() -> [Family; 2] {
    [Family::covering(6, 1, 2, &[3, 12, 48]).unwrap(), Family::for_signers(6, 1, 2, 0b10101).unwrap()]
}

/// All holders prepare, and the check folds.
pub fn folded(n: usize, d: usize, slots: usize) -> (Terms, Parties) {
    let all = (1 << n) - 1;
    let (wide, narrow) = (all >> (n - 2 * d - 1), (2 << d) - 1);
    (Terms { slots, ..terms(n, d) }, Parties { preparers: all, outsiders: 0, wide, narrow, folds: true })
}

type Start<'a> = &'a (dyn Fn(usize) -> Result<(Setup, Vec<u8>), Abort> + Sync);

/// The end of each holder of a set-up with these rounds, or the first refusal before the last delivery.
fn through(
    m: &mut Meter,
    on: (&Terms, &Family),
    rounds: &[usize],
    start: Start,
) -> Result<Vec<Result<Keys, Abort>>, Abort> {
    let (ids, why): (Vec<_>, _) =
        ((0..on.0.n).collect(), |s| if let Silence::Aborted(e) = s { e } else { Abort::Order });
    let mut next = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), |j, (), _: &[u8]| start(j));
    for &round in rounds {
        let (states, sent): (Vec<_>, Vec<_>) = all(next).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay_on(on, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b));
            return Ok(ends.into_iter().map(|e| e.map_err(why)).collect());
        }
        next = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

/// The ML-KEM keys of n holders.
pub fn kems(n: usize, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect()
}

/// A set-up on a covering, under the digest of the holders' keys.
pub fn first(m: &mut Meter, t: &Terms, on: &Family, seeds: Seeds) -> Result<Vec<Result<Keys, Abort>>, Abort> {
    let kems = kems(t.n, seeds);
    let t = &Terms { holders: setup::holders(&kems).unwrap(), ..*t };
    m.begin(Phase::Keygen);
    let start = |j| Setup::on((t, on), j, &kems, &seeds.get("kem", j, 0), &seeds.get("fresh", j, 0));
    through(m, (t, on), &[1, 2, 3, 4], &start)
}

/// A set-up for signers beside it.
pub fn second(
    m: &mut Meter,
    keys: &[Keys],
    on: &Family,
    seeds: Seeds,
) -> Result<Vec<Result<Keys, Abort>>, Abort> {
    m.begin(Phase::Keygen);
    through(m, (&keys[0].terms, on), &[1, 3, 4], &|j| Setup::beside(&keys[j], on, &seeds.get("fresh", j, 1)))
}

/// Two products of bits in each of two slots, in parts, with an output that reads each. A square modulo q opens in slot 1.
pub struct Parted {
    pub terms: Terms,
    pub plan: Plan,
    pub wires: Vec<[Wire; 4]>,
    pub square: (Wire, Public),
}

impl Parted {
    pub fn new((t, parties): (Terms, Parties), lanes: usize, covered: bool) -> Parted {
        let (mut p, mut wires) = (Program::new(&t, parties), Vec::new());
        p.in_parts();
        if covered {
            p.on_covering();
        }
        for s in [0, 0, 1, 1] {
            p.turn_to(s);
            let [x, y] = [0; 2].map(|_| p.source(Sets::All, Ring::Bit, lanes));
            let z = p.keep(Form::product(x, y, None), parties.preparers, 0);
            wires.push([x, y, p.sum_of(&[z], false), z]);
            wires[wires.len() - 1][..3].iter().for_each(|w| p.output(*w));
        }
        let (root, here) = p.paired(30);
        let square = (root, p.open(Form::product(here, here, None), parties.preparers, 0));
        Parted { terms: t, plan: p.finish().unwrap(), wires, square }
    }

    /// The false products and squares.
    pub fn wrong(&self, end: &End) -> u32 {
        let (t, from) = (&self.terms, (2 << self.terms.f) - 1);
        let value = |w: Wire, s: usize| {
            let (e, mut sum) = (t.small(), vec![0; end.run(0).bits(w).len()]);
            let words = sum.len() / e.m;
            (0..=t.f).for_each(|j| {
                e.add_scaled(&mut sum, end.run(j).bits(w), words, e.lagrange_at(from, j, t.slot(s)))
            });
            ct::open_slice(&sum);
            sum[..words].to_vec()
        };
        let each = |(i, w): (usize, &[Wire; 4])| {
            let [x, y, z] = [w[0], w[1], w[2]].map(|w| value(w, i / 2));
            (0..x.len()).map(|k| (x[k] & y[k] ^ z[k]).count_ones()).sum::<u32>()
        };
        let (roots, shown) = (end.residues(self.square.0, from), end.run(0).public_residues(self.square.1));
        let squares = roots.iter().zip(shown).filter(|(a, x)| mldsa::ring::mul(**a, **a) != **x).count();
        self.wires.iter().enumerate().map(each).sum::<u32>() + squares as u32
    }
}

impl Play for Parted {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

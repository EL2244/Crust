//! What the coordinator computes from the run keys of some parties of a packed batch.
use crate::layout::{Layout, slots, tells, weights};
use crate::world::Record;
use attacks_moulin_helped::linear::System;
use attacks_moulin_helped::{at_zero, centred};
use moulin_core::dist::{BITS, COORDINATES, SIGNS, entry};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{Challenge, LEN_L, PublicKey};
use moulin_core::hadamard::{ORDER, PALEY, mix};
use moulin_core::ntt::N;
use moulin_core::pack::read_values;
use moulin_core::shamir::{numbers, powers};
use moulin_majority::channel::Channel;
use moulin_majority::committee::{KEY, Share, Task};
use moulin_majority::deal::{Deal, per};
use moulin_majority::group::position;
use moulin_majority::plain::RUNS;
use moulin_majority::prepare::placed;
use moulin_majority::suite::POINT;

/// The run keys of a corrupt party, from its share and the list of nonces.
pub fn corrupt(share: &Share, task: &Task, nonces: &[u8]) -> Channel {
    let mut ch = Channel::new(task.group.clone(), share.index as usize - 1, placed(share, &task.group));
    ch.session = task.session(nonces);
    ch.derive_session_keys();
    ch
}

/// The run keys in a disclosure.
pub fn disclosed(task: &Task, place: usize, shown: &[u8]) -> Channel {
    Channel::replay(task.group.clone(), place, &shown[shown.len() - KEY * task.group.partners(place).len()..])
}

/// The values at 0 of all polynomials that a party dealt to the holders, mod P for v = 1 and mod q for v = 2.
fn secrets<F: Scalar>(ch: &Channel, l: &Layout, v: usize) -> Vec<F> {
    let ((side, open), count) = (l.side(&ch.group, v), per(l.counts[v], l.width));
    let (m, me, mut rows) = (side.len(), position(&side, ch.me), vec![F::ZERO; count * side.len()]);
    for j in (0..m).filter(|&j| j != me) {
        ch.draw(POINT, &Deal::name(true), &[[ch.me, side[j]]], true, count, &mut rows, &[count * j]);
    }
    let class = |g| {
        let nodes = Vec::from_iter((0..m).filter(|&j| j != me && !tells(me, j, g, m, open)));
        let points = Vec::from_iter(nodes.iter().map(|&j| F::small(ch.group.point(side[j]).into())));
        (weights(&points, nodes.len(), &[F::ZERO]).remove(0), nodes)
    };
    let classes = Vec::from_iter((0..m).map(class));
    let secret = |g: usize| {
        let (weights, nodes) = &classes[g % m];
        F::dot(weights, &Vec::from_iter(nodes.iter().map(|j| rows[count * j + g])))
    };
    (0..count).map(secret).collect()
}

/// Relations on the values of each dealing. Value h is the sum over all dealers i of i^h times the secret of i, so a
/// polynomial of lower degree than the count of values that vanishes at all other dealers weighs known secrets alone.
pub struct Relations<F> {
    /// The monic polynomial that vanishes at the dealers whose keys are not known. Relation e is X^e times it.
    pub monic: Vec<F>,
    /// The values of the relations, by dealing.
    pub values: Vec<Vec<F>>,
}

impl<F: Scalar> Relations<F> {
    pub fn of(task: &Task, known: &[Channel], v: usize) -> Self {
        let (l, mut monic) = (Layout::of(task), vec![F::ONE]);
        for u in (0..task.group.size()).filter(|&u| known.iter().all(|ch| ch.me != u)) {
            let u = F::small(task.group.point(u).into());
            monic.insert(0, F::ZERO);
            (0..monic.len() - 1).for_each(|h| monic[h] = monic[h] - u * monic[h + 1]);
        }
        let count = (l.width + 1).saturating_sub(monic.len());
        let mut values = vec![vec![F::ZERO; count]; per(l.counts[v], l.width)];
        for ch in known {
            let x = powers(F::small(task.group.point(ch.me).into()), l.width + 1);
            let at = F::dot(&monic, &x);
            for (sums, secret) in values.iter_mut().zip(secrets::<F>(ch, &l, v)) {
                (0..count).for_each(|e| sums[e] = sums[e] + x[e] * at * secret);
            }
        }
        Self { monic, values }
    }

    /// The relations on the key in the dealings that mask it, from the key less its mask: the first place of each
    /// block, and its values.
    pub fn on_key(&self, task: &Task, loaded: &[F]) -> Vec<(usize, Vec<F>)> {
        let l = Layout::of(task);
        let block = |g: usize| {
            let (at, values) = (l.width * g, &self.values[l.rest(true) / l.width + g]);
            (
                at,
                Vec::from_iter((0..values.len()).map(|e| values[e] + F::dot(&self.monic, &loaded[at + e..]))),
            )
        };
        (0..COORDINATES / l.width).map(block).collect()
    }
}

/// The key less its mask, from the messages of the first f + 1 holders.
pub fn loaded(record: &Record) -> Vec<Fp> {
    let (group, rows) =
        (&record.task.group, Vec::from_iter((0..=record.task.group.f).map(|i| record.loaded(i))));
    at_zero(&group.old[..rows.len()], &Vec::from_iter(rows.iter().map(|row| &row[..])))
}

/// What reply n gave place j in its first vector, with zeros where it gave nothing.
fn given(record: &Record, l: &Layout, n: usize, j: usize) -> Vec<Fp> {
    let (round, mut out) = (&record.rounds[n - 1], vec![Fp::ZERO; l.gives(n, 0)]);
    let values = read_values::<Fp>(&round.reply.private[j][..round.fields[0].given[j][0].len()]);
    l.got(&record.task.group, n, 0, j).into_iter().zip(values).for_each(|(at, x)| out[at] = x);
    out
}

/// The signs in all slots of the sources of the nonces, as bits. The coordinator made the roots of the squares. The
/// roots under the true signs and f known points fix a source, and one more known point tells which signs these are.
pub fn signs(record: &Record, known: &[Channel]) -> Option<Vec<Vec<u8>>> {
    let (group, l) = (&record.task.group, Layout::of(&record.task));
    let roots = Vec::from_iter((0..=l.d).map(|j| given(record, &l, 3, j)));
    let at_slots = weights(&numbers::<Fp>(&group.old[..=l.d]), l.d + 1, &slots(0, l.k));
    let own = |ch: &Channel| {
        let (drawn, sums) = (crate::dealing::send(ch, &l).1, given(record, &l, 2, ch.me));
        Vec::from_iter((l.rest(false)..l.rest(false) + RUNS * l.b).map(|n| drawn[n] + sums[n]))
    };
    let (last, others) = known.get(..=group.f)?.split_last()?;
    let (mut nodes, point) = (slots(0, l.k), |ch: &Channel| Fp::from_i64(group.point(ch.me).into()));
    nodes.extend(others.iter().map(point));
    let at_last = weights(&nodes, nodes.len(), &[point(last)]).remove(0);
    let (last, others) = (own(last), Vec::from_iter(others.iter().map(own)));
    let source = |n: usize| {
        let column = Vec::from_iter(roots.iter().map(|row| row[n]));
        let terms = Vec::from_iter((0..l.k).map(|s| at_last[s] * Fp::dot(&at_slots[s], &column)));
        let due = last[n] - Fp::dot(&at_last[l.k..], &Vec::from_iter(others.iter().map(|row| row[n])));
        let sum = |bits: usize| {
            (0..l.k).fold(Fp::ZERO, |sum, s| if bits >> s & 1 == 1 { sum + terms[s] } else { sum - terms[s] })
        };
        let fit = Vec::from_iter((0..1 << l.k).filter(|&bits| sum(bits) == due));
        (fit.len() == 1).then(|| Vec::from_iter((0..l.k).map(|s| (fit[0] >> s & 1) as u8)))
    };
    (0..RUNS * l.b).map(source).collect()
}

/// The nonces of all attempts, from the signs.
pub fn nonces(task: &Task, signs: &[Vec<u8>]) -> Vec<Fp> {
    let (l, mut out) = (Layout::of(task), Vec::new());
    for block in 0..task.attempts / 4 {
        let bit = |e: usize, j: usize| {
            let [p, s] = l.coordinate(0, j);
            signs[PALEY * l.c * (RUNS * block + e) + p][s]
        };
        let entry =
            |j| entry(&std::array::from_fn(|e| bit(e, j)), &std::array::from_fn(|e| bit(SIGNS + e, j)));
        let mut x = Vec::from_iter((0..ORDER).map(entry));
        mix(&mut x);
        out.extend((0..ORDER).map(|j| Fp::from_i64(x[j] * (2 * i64::from(bit(SIGNS + BITS, j)) - 1))));
    }
    out
}

/// Linear equations mod q in s1. The second part of the key is t - A s1.
pub struct InS1<'a> {
    key: &'a PublicKey,
    /// The columns of A.
    columns: Vec<Fq>,
    pub system: System<Fq>,
}

impl<'a> InS1<'a> {
    pub fn new(key: &'a PublicKey) -> Self {
        let unit = |j| Vec::from_iter((0..LEN_L).map(|n| if n == N * j { Fq::ONE } else { Fq::ZERO }));
        let columns = (0..5).flat_map(|j| key.matrix().times(&unit(j)).to_vec()).collect();
        Self { key, columns, system: System::new(LEN_L) }
    }

    /// Adds equations on c s: the weights on the places from the first on give the value.
    pub fn add(&mut self, c: &[i64; N], weights: &[Fq], equations: &[(usize, Fq)]) {
        let (times, plain) = (Challenge::of(c), c.map(Fq::from_i64));
        let (columns, t) = (times.times(&self.columns), times.times(self.key.t()));
        let turned = |m: &[Fq], k: usize, l: usize| if k >= l { m[k - l] } else { -m[N + k - l] };
        let row = |&(first, value): &(usize, Fq)| {
            let mut row = vec![Fq::ZERO; LEN_L + 1];
            row[LEN_L] = value;
            for (n, &w) in (first..).zip(weights) {
                let (i, k) = (n / N, n % N);
                if i < 5 {
                    (0..N).for_each(|l| row[N * i + l] = row[N * i + l] + w * turned(&plain, k, l));
                    continue;
                }
                row[LEN_L] = row[LEN_L] - w * t[n - LEN_L];
                for x in 0..LEN_L {
                    row[x] = row[x] - w * turned(&columns[N * (6 * (x / N) + i - 5)..], k, x % N);
                }
            }
            row
        };
        equations.chunks(64).for_each(|some| self.system.add(some.iter().map(row).collect()));
    }

    /// Adds equations on s itself that hold over the integers.
    pub fn add_small(&mut self, weights: &[Fp], equations: &[(usize, Fp)]) {
        let small = |&x: &Fp| Fq::from_i64(centred(x));
        let equations = Vec::from_iter(equations.iter().map(|(first, value)| (*first, small(value))));
        let one = std::array::from_fn(|k| i64::from(k == 0));
        self.add(&one, &Vec::from_iter(weights.iter().map(small)), &equations);
    }
}

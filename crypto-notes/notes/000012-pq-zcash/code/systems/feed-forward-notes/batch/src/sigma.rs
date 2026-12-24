//! The argument Sigma of the compressed form: steps 1 to 6 of "One argument for the whole batch"
//! in Section E of the gray-box pool, for the checks of Lemma 7(a).

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::*;
use crate::transcript::*;
use crate::wire::*;
use rayon::prelude::*;

fn rows(p: &Params, o: usize) -> usize {
    p.widths()[o].div_ceil(1 << p.log_pack)
}

/// The length of a column of message o, over F_p.
fn column_len(p: &Params, o: usize) -> usize {
    rows(p, o) * if o == Z { 1 } else { 2 }
}

fn log_domain(p: &Params) -> usize {
    p.log_slots + p.log_pack + p.log_rate
}

/// Step 1: the commitment to message o of all slots.
pub struct Committed {
    codewords: Vec<Vec<u64>>,
    tree: Tree,
}

impl Committed {
    /// Entry h + n j of row r is wire r 2^pack + j of slot h, and is the coefficient of X^(h + n j).
    pub fn new(p: &Params, o: usize, slots: &[Messages]) -> Committed {
        let (n, parts) = (p.slots(), column_len(p, o) / rows(p, o));
        let encoder = Encoder::new(p.log_slots + p.log_pack, log_domain(p));
        let codeword = |r: usize| {
            let wire = |x: usize| slots[x % n][o].get(((r / parts) << p.log_pack) + x / n);
            let row: Vec<u64> = (0..n << p.log_pack).map(|x| wire(x).map_or(0, |w| [w.0, w.1][r % parts])).collect();
            encoder.encode(&[&row]).remove(0)
        };
        let mut codewords: Vec<Vec<u64>> = (0..column_len(p, o)).into_par_iter().map(codeword).collect();
        if p.spoiled {
            codewords[0].iter_mut().skip(3 << (log_domain(p) - 2)).for_each(|x| *x = add(*x, 1));
        }
        let sixteen = |b: usize| {
            let mut columns = vec![vec![0; codewords.len()]; 16];
            for (r, c) in codewords.iter().enumerate() {
                (0..16).for_each(|j| columns[j][r] = c[16 * b + j]);
            }
            columns.into_iter().enumerate().map(move |(j, c)| leaf(o, 16 * b + j, &c))
        };
        let leaves = (0..codewords[0].len() / 16).into_par_iter().flat_map_iter(sixteen).collect();
        Committed { codewords, tree: Tree::new(Name::Sigma(o), leaves) }
    }
    pub fn root(&self) -> Digest {
        self.tree.root()
    }
}

fn leaf(o: usize, x: usize, column: &[u64]) -> Digest {
    hash(Type::Column, o as u32, &[bytes(&[x as u32]), bytes(column)])
}

/// The answer at an out-of-domain point.
pub fn answer(o: usize, (zeta, kappa): &Sample, slots: &[Messages]) -> L {
    dot(&eq_table(zeta, ONE), &slots.iter().map(|m| dot(&m[o], kappa)).collect::<Vec<_>>())
}

/// The clear data s_h of a posted slot.
pub struct Clear<'a> {
    pub slot: usize,
    pub link: &'a Link,
    pub linked: &'a Linked,
    pub columns: &'a [Column],
}

/// Step 2: all checks as one.
struct Batched<'a> {
    relation: Relation<'a>,
    /// the number of forms before those of the out-of-domain points
    samples_at: usize,
    epsilon: Vec<L>,
    /// for each slot, the part of C that is linear in the clear data, and the link's coefficients
    clear: Vec<[L; 1 + LINK]>,
}

const SAMPLES: usize = 2 * MESSAGES;

/// The weights of step 4, without those that a test has switched off.
fn step_four(p: &Params, mut sigma: Vec<L>) -> Vec<L> {
    if !p.checks(Check::SigmaW) {
        sigma[0] = ZERO;
    }
    if !p.checks(Check::SigmaAnswers) {
        sigma[1..].fill(ZERO);
    }
    sigma
}

impl<'a> Batched<'a> {
    fn new(
        p: &'a Params,
        session: &'a Replayed,
        posted: &[Clear],
        t: &mut Transcript,
        c: &mut dyn Counters,
    ) -> Res<Self> {
        let ch = &session.ch;
        t.advance(&bitmap(p.slots(), &posted.iter().map(|s| s.slot).collect::<Vec<_>>()));
        let z = p.zeros(Type::Sigma, p.z_sigma);
        let (upsilon, mut theta) = t.ground(Type::Sigma, z, c, |a| (a.exts(p.log_slots), a.exts(2 * p.shown)))?;
        if !p.checks(Check::Columns) {
            theta.fill(ZERO);
        }
        let (mut on_z, mut on_f, mut on_column) = (vec![ZERO; p.widths()[Z]], vec![ZERO; p.wires], vec![]);
        for (&position, theta) in ch.positions.iter().zip(theta.chunks(2)) {
            let (x, mut power) = (point(position, p.log_positions), 1);
            for j in 0..on_z.len() {
                on_z[j] += theta[1] * power;
                if j < p.wires {
                    on_f[j] += theta[0] * power;
                }
                power = mul(power, x);
            }
            let line = [ONE, Y, ch.zeta, ch.zeta * Y];
            on_column.extend((0..4).map(|l| theta[0] * line[l] + theta[1] * horner_fp(&ch.multipliers[l], x)));
            on_column.push(theta[1]);
        }
        let zeta_to = powers(ch.zeta, ch.zeta, p.degree);
        on_f[p.omega()..].iter_mut().zip(&zeta_to).for_each(|(w, z)| *w += *z);
        let mut relation = Relation::new(p, ch);
        let dense = |o: usize, w: &[L]| w.iter().enumerate().map(|(j, x)| (o, j, *x)).collect::<Form>();
        let on_pi: Vec<L> = zeta_to.iter().map(|z| -*z).collect();
        relation.forms[0].extend([dense(Z, &on_z), dense(PI, &on_pi), dense(F_BAR, &on_f)].concat());
        let samples_at = relation.forms.len();
        relation.forms.extend(session.samples.iter().enumerate().map(|(l, s)| dense(l / 2, &s.1)));
        let mut weights = eq_table(&upsilon, ONE);
        if !p.checks(Check::SigmaWeights) {
            weights.fill(ONE);
        }
        let (mut epsilon, mut clear) = (vec![ZERO; p.slots()], vec![[ZERO; 1 + LINK]; p.slots()]);
        for s in posted {
            let mut columns = SumL::default();
            s.columns.iter().flat_map(|c| c.0).zip(&on_column).for_each(|(x, w)| columns.mac_fp(*w, x));
            epsilon[s.slot] = weights[s.slot];
            clear[s.slot][0] = relation.public(s.link) - columns.value();
            clear[s.slot][1..].copy_from_slice(&s.linked.coefficients);
        }
        Ok(Batched { relation, samples_at, epsilon, clear })
    }

    /// The summand g of step 4. Its argument lists epsilon, the weights of the out-of-domain
    /// points, the clear data and the values of the forms.
    fn g(&self, on_table: L, r0: &[L], x: &[L]) -> L {
        let (weights, rest) = x[1..].split_at(SAMPLES);
        let (clear, v) = rest.split_at(1 + LINK);
        let (r, lambda) = (&self.relation, &self.relation.ch.lambda);
        let b = lambda[0] * eq(r0, r.top(v, 0)) + lambda[1] * eq(r0, r.top(v, 1));
        x[0] * (r.gamma(v, &clear[1..]) + clear[0] + on_table * b) + dot(weights, &v[self.samples_at..])
    }

    /// The weights Y of step 5, row after row.
    fn wire_weights(&self, p: &Params, weights: &[L]) -> Vec<L> {
        let mut y: Vec<Vec<L>> = (0..MESSAGES).map(|o| vec![ZERO; rows(p, o) << p.log_pack]).collect();
        for (form, w) in self.relation.forms.iter().zip(weights) {
            form.iter().for_each(|&(o, j, c)| y[o][j] += c * *w);
        }
        y.concat()
    }
}

struct Prover<'a> {
    p: &'a Params,
    t: Transcript,
    out: Grinder,
}

impl Prover<'_> {
    fn send(&mut self, v: &[L]) {
        self.t.advance(bytes(v));
        self.out.written.extend(bytes(v));
    }
    fn weights(&mut self, n: usize) -> Vec<L> {
        self.t.ground(Type::Sigma, self.p.zeros(Type::Sigma, self.p.z_sigma), &mut self.out, |a| a.exts(n)).unwrap()
    }
    /// Hashes the values at 0, 1, 2, ... and sends all but that at 1, which the claim gives.
    fn round(&mut self, mut values: Vec<L>, claim: &mut L) -> L {
        values[1] = *claim - values[0];
        self.t.advance(bytes(&values));
        self.out.written.extend([bytes(&values[..1]), bytes(&values[2..])].concat());
        let r = self.weights(1)[0];
        *claim = dot(&values, &lagrange(values.len(), r));
        r
    }
    /// Rounds of degree 2 on the sum of a b, over the lowest variables.
    fn products(&mut self, rounds: usize, claim: &mut L, a: &mut Vec<L>, b: &mut Vec<L>) -> Vec<L> {
        let mut point = vec![];
        for _ in 0..rounds {
            let mut s = [SumL::default(); 3];
            for (x, y) in a.chunks(2).zip(b.chunks(2)) {
                s[0].mac(x[0], y[0]);
                s[1].mac(x[1], y[1]);
                s[2].mac(x[1] + x[1] - x[0], y[1] + y[1] - y[0]);
            }
            let r = self.round(s.iter().map(|x| x.value()).collect(), claim);
            (*a, *b) = (fix_low(a, r), fix_low(b, r));
            point.push(r);
        }
        point
    }
}

fn queries(p: &Params, t: &mut Transcript, c: &mut dyn Counters) -> Res<Vec<usize>> {
    let read = |a: &mut Answer| (0..p.queries).map(|_| (a.word() >> (64 - log_domain(p))) as usize).collect();
    let mut q: Vec<usize> = t.ground(Type::Queries, p.zeros(Type::Queries, p.z_q), c, read)?;
    q.sort();
    q.dedup();
    Ok(q)
}

/// For tests: what a corrupt aggregator does about a false claim.
#[derive(Default)]
pub struct Lie {
    /// It changes what it sends so that the last claim of step 4 holds (1), also that of step 5 (2),
    /// and also the evaluation claims of step 6 (3).
    pub depth: usize,
    /// It proves step 3 for one table and posts the contraction of this other one.
    pub contracted: Option<Vec<L>>,
    /// It sends the slot sum as the table sum, with the W that the last claim of step 3 then needs.
    pub slot_sum: bool,
    /// It changes array b of the pair in step 6, and keeps its evaluation claim or not.
    pub pair: Option<(usize, bool)>,
}

/// Steps 2 to 6 for the posted slots, followed by the contraction of F_J that step 3 needs.
pub fn prove(
    p: &Params,
    session: &Replayed,
    committed: &[Committed],
    slots: &[Messages],
    posted: &[Clear],
    folded: &[L],
    lie: &Lie,
) -> Grinder {
    let mut pr = Prover { p, t: session.transcript.clone(), out: Grinder::default() };
    let batched = Batched::new(p, session, posted, &mut pr.t, &mut pr.out).unwrap();
    let values: Vec<Vec<L>> = slots.par_iter().map(|m| batched.relation.read(borrow(m))).collect();

    // Step 3. W(x) is a sum of products of a table over the low half of x and one over the high half.
    let (half, lambda) = (p.top_bits / 2, &session.ch.lambda);
    let tables = |high: bool| {
        let one = |(s, i): (&Clear, usize)| match batched.relation.top(&values[s.slot], i).split_at(half) {
            (_, e) if high => eq_table(e, batched.epsilon[s.slot] * lambda[i]),
            (e, _) => eq_table(e, ONE),
        };
        let t: Vec<Vec<L>> = posted.iter().flat_map(|s| [(s, 0), (s, 1)]).map(one).collect();
        (0..t[0].len()).map(|x| t.iter().map(|row| row[x]).collect()).collect::<Vec<Vec<L>>>()
    };
    let (low, high) = (tables(false), tables(true));
    let mut w: Vec<L> =
        (0..folded.len()).into_par_iter().map(|x| dot(&high[x >> half], &low[x % (1 << half)])).collect();
    let mut table_sum = dot(folded, &w);
    if lie.slot_sum {
        let c = |h: usize| batched.relation.gamma(&values[h], &batched.clear[h][1..]) + batched.clear[h][0];
        table_sum = posted.iter().fold(ZERO, |sum, s| sum + batched.epsilon[s.slot] * c(s.slot));
    }
    pr.send(&[table_sum]);
    let (mut table_claim, mut at_r0) = (table_sum, folded.to_vec());
    let r0 = pr.products(p.top_bits, &mut table_claim, &mut at_r0, &mut w);
    if lie.slot_sum {
        w[0] = table_claim * at_r0[0].inv();
    }
    pr.send(&w);

    // Step 4
    let sigma = step_four(p, pr.weights(1 + SAMPLES));
    let mut claim = table_sum + sigma[0] * w[0] + dot(&sigma[1..], &session.answers);
    let at_samples: Vec<_> = session.samples.iter().zip(&sigma[1..]).map(|(s, w)| eq_table(&s.0, *w)).collect();
    let argument = |h: usize| {
        let weights: Vec<L> = at_samples.iter().map(|e| e[h]).collect();
        [&[batched.epsilon[h]], &weights[..], &batched.clear[h], &values[h]].concat()
    };
    let (mut x, mut r1): (Vec<Vec<L>>, _) = ((0..p.slots()).map(argument).collect(), vec![]);
    for _ in 0..p.log_slots {
        let on_line = |pair: &[Vec<L>]| {
            let step: Vec<L> = pair[1].iter().zip(&pair[0]).map(|(a, b)| *a - *b).collect();
            let mut at = pair[0].clone();
            let mut g = vec![batched.g(sigma[0], &r0, &at)];
            for _ in 0..=p.degree {
                at.iter_mut().zip(&step).for_each(|(a, d)| *a += *d);
                g.push(batched.g(sigma[0], &r0, &at));
            }
            g
        };
        let sum = |a: Vec<L>, b: Vec<L>| a.iter().zip(&b).map(|(x, y)| *x + *y).collect();
        let r = pr.round(x.par_chunks(2).map(on_line).reduce(|| vec![ZERO; p.degree + 2], sum), &mut claim);
        x = x.par_chunks(2).map(|c| c[0].iter().zip(&c[1]).map(|(a, b)| *a + r * (*b - *a)).collect()).collect();
        r1.push(r);
    }
    let mut values = x[0][2 + SAMPLES + LINK..].to_vec();
    if lie.depth >= 1 {
        values[0] += (claim - batched.g(sigma[0], &r0, &x[0])) * x[0][0].inv();
    }
    pr.send(&values);

    // Step 5
    let sigma = pr.weights(values.len());
    let mut y = batched.wire_weights(p, &sigma);
    let mix = eq_table(&r1, ONE);
    let mixed = |(o, j): (usize, usize)| {
        let mut s = SumL::default();
        slots.iter().zip(&mix).for_each(|(m, e)| s.mac(*e, *m[o].get(j).unwrap_or(&ZERO)));
        s.value()
    };
    let wires: Vec<_> = (0..MESSAGES).flat_map(|o| (0..rows(p, o) << p.log_pack).map(move |j| (o, j))).collect();
    let mut mixture: Vec<L> = wires.into_par_iter().map(mixed).collect();
    let mut claim = dot(&sigma, &values);
    let r2 = pr.products(p.log_pack, &mut claim, &mut y, &mut mixture);
    if lie.depth >= 2 {
        let error = claim - dot(&y, &mixture);
        mixture[0] += error * y[0].inv();
    }
    pr.send(&mixture);

    // Step 6
    let c = pr.t.draw(Type::Rows, |a| [a.exts(mixture.len()), a.exts(mixture.len())]);
    let len = p.slots() << p.log_pack;
    let entry = |i: usize| {
        let (h, j, mut s, mut c) = (i % p.slots(), i % len / p.slots(), SumL::default(), &c[i / len][..]);
        for o in 0..MESSAGES {
            slots[h][o].iter().skip(j).step_by(1 << p.log_pack).zip(c).for_each(|(m, c)| s.mac(*c, *m));
            c = &c[rows(p, o)..];
        }
        s.value()
    };
    let mut pair: Vec<L> = (0..2 * len).into_par_iter().map(entry).collect();
    if lie.depth >= 3 {
        let weights = eq_table(&[&r1[..], &r2[..]].concat(), ONE);
        for (u, c) in pair.chunks_mut(len).zip(&c) {
            let error = dot(c, &mixture) - dot(u, &weights);
            u[0] += error * weights[0].inv();
        }
    }
    if let Some((b, keep)) = lie.pair {
        let weights = eq_table(&[&r1[..], &r2[..]].concat(), ONE);
        pair[b * len] += weights[1];
        pair[b * len + 1] -= if keep { weights[0] } else { ZERO };
    }
    pr.send(&pair);
    let q = queries(p, &mut pr.t, &mut pr.out).unwrap();
    for m in committed {
        q.iter().for_each(|&x| m.codewords.iter().for_each(|c| pr.out.written.extend(c[x].to_le_bytes())));
        pr.out.written.extend(bytes(&m.tree.open(&q)));
    }
    pr.out.written.extend(bytes(&contract(lie.contracted.as_deref().unwrap_or(folded), &r0[..p.contracted])));
    pr.out
}

struct Verifier<'a, 'b> {
    p: &'a Params,
    t: Transcript,
    r: &'a mut Reader<'b>,
}

impl Verifier<'_, '_> {
    fn receive(&mut self, n: usize) -> Res<Vec<L>> {
        let v = self.r.exts(n)?;
        self.t.advance(bytes(&v));
        Ok(v)
    }
    fn weights(&mut self, n: usize) -> Res<Vec<L>> {
        self.t.ground(Type::Sigma, self.p.zeros(Type::Sigma, self.p.z_sigma), self.r, |a| a.exts(n))
    }
    fn rounds(&mut self, rounds: usize, degree: usize, claim: &mut L) -> Res<Vec<L>> {
        let mut point = vec![];
        for _ in 0..rounds {
            let mut values = self.r.exts(degree)?;
            values.insert(1, *claim - values[0]);
            self.t.advance(bytes(&values));
            let r = self.weights(1)?[0];
            *claim = dot(&values, &lagrange(degree + 1, r));
            point.push(r);
        }
        Ok(point)
    }
}

/// true_table(r, claim) says whether claim is the contraction of the true F_J at r.
pub fn verify(
    p: &Params,
    session: &Replayed,
    posted: &[Clear],
    r: &mut Reader,
    true_table: impl Fn(&[L], &[L]) -> bool,
) -> Res<()> {
    let mut v = Verifier { p, t: session.transcript.clone(), r };
    let batched = Batched::new(p, session, posted, &mut v.t, v.r)?;

    // Step 3; its last claim waits for the contraction.
    let table_sum = v.receive(1)?[0];
    let mut table_claim = table_sum;
    let r0 = v.rounds(p.top_bits, 2, &mut table_claim)?;
    let w = v.receive(1)?[0];

    // Step 4
    let sigma = step_four(p, v.weights(1 + SAMPLES)?);
    let mut claim = table_sum + sigma[0] * w + dot(&sigma[1..], &session.answers);
    let r1 = v.rounds(p.log_slots, p.degree + 1, &mut claim)?;
    let (values, mix) = (v.receive(batched.relation.forms.len())?, eq_table(&r1, ONE));
    let mut clear = [SumL::default(); 1 + LINK];
    for s in posted {
        clear.iter_mut().zip(batched.clear[s.slot]).for_each(|(sum, x)| sum.mac(mix[s.slot], x));
    }
    let weights: Vec<L> = session.samples.iter().zip(&sigma[1..]).map(|(s, w)| *w * eq(&s.0, &r1)).collect();
    let argument = [&[dot(&mix, &batched.epsilon)], &weights[..], &clear.map(|s| s.value()), &values].concat();
    if claim != batched.g(sigma[0], &r0, &argument) && p.checks(Check::SigmaSlots) {
        return Err("Sigma: slots");
    }

    // Step 5
    let sigma = v.weights(values.len())?;
    let mut claim = dot(&sigma, &values);
    let r2 = v.rounds(p.log_pack, 2, &mut claim)?;
    let on_rows = contract(&batched.wire_weights(p, &sigma), &r2);
    let y = v.receive(on_rows.len())?;
    if claim != dot(&on_rows, &y) && p.checks(Check::SigmaWires) {
        return Err("Sigma: wires");
    }

    // Step 6
    let c = v.t.draw(Type::Rows, |a| [a.exts(y.len()), a.exts(y.len())]);
    let len = p.slots() << p.log_pack;
    let pair = v.receive(2 * len)?;
    let evaluates = |b: usize| dot(&contract(&pair[b * len..][..len], &r1), &eq_table(&r2, ONE)) == dot(&c[b], &y);
    if !(evaluates(0) && evaluates(1)) && p.checks(Check::SigmaEvaluation) {
        return Err("Sigma: evaluation claim");
    }
    let q = queries(p, &mut v.t, v.r)?;
    let (mut combined, mut first_row) = (vec![[ZERO; 2]; q.len()], 0);
    for o in 0..MESSAGES {
        let mut leaves = vec![];
        for (&x, sums) in q.iter().zip(&mut combined) {
            let column = v.r.fps(column_len(p, o))?;
            leaves.push(leaf(o, x, &column));
            let column: Vec<L> = match o {
                Z => column.iter().map(|x| fp(*x)).collect(),
                _ => column.chunks(2).map(|x| L(x[0], x[1])).collect(),
            };
            (0..2).for_each(|b| sums[b] += dot(&column, &c[b][first_row..]));
        }
        if root_from(Name::Sigma(o), log_domain(p), &q, &leaves, v.r)? != session.roots[o] {
            return Err("Sigma: path");
        }
        first_row += rows(p, o);
    }
    for (&x, sums) in q.iter().zip(&combined) {
        let x = point(x, log_domain(p));
        let x_to: Vec<u64> = std::iter::successors(Some(1), |c| Some(mul(*c, x))).take(len).collect();
        for b in 0..2 {
            let mut s = SumL::default();
            pair[b * len..].iter().zip(&x_to).for_each(|(u, c)| s.mac_fp(*u, *c));
            if s.value() != sums[b] && p.checks(Check::SigmaColumns) {
                return Err("Sigma: column claim");
            }
        }
    }

    let contraction = v.r.exts(1 << (p.top_bits - p.contracted))?;
    if !true_table(&r0[..p.contracted], &contraction) {
        return Err("false table");
    }
    if table_claim != w * mle(&contraction, &r0[p.contracted..]) && p.checks(Check::SigmaTable) {
        return Err("Sigma: table");
    }
    Ok(())
}

//! The oracles' samples (section 4) and the opening (section 9), which settles all claims on O1, O2 and O3.
use super::rounds::{Checked, Run, power, require};
use crate::code::row_weight;
use crate::constants::{DOM_NODE, DOM_ROW, Inner};
use crate::field::{Cm, E4, Field, K, eq, eq_table, extend};
use crate::inner_hash::{SaltWords, hash};

/// A claim: sum of col(c) bit(b) eq(row, k) bit_b(word k of column c) = value.
pub struct Claim {
    /// The weight of each column, by its number in the group.
    pub col: Vec<E4>,
    /// The weight of each of the 64 bits of a word.
    pub bit: Vec<E4>,
    /// The row point.
    pub row: Vec<E4>,
    /// The value.
    pub value: E4,
}

/// A sample of O2 or O3: the oracle's cap, and the claim that pins one codeword of its list.
pub struct Sample {
    /// The cap of the oracle's tree.
    pub cap: Vec<[u64; 7]>,
    /// The claim at the drawn point.
    pub claim: Claim,
}

/// The low f bits of j, reversed.
fn reversed(j: u64, f: u32) -> u64 {
    if f == 0 { 0 } else { j.reverse_bits() >> (64 - f) }
}

/// The cap for t queries: 2^(f0 + 1) digests, where the pair sent j-th holds entries 2 rev(j) and 2 rev(j) + 1.
pub fn read_cap(run: &mut Run, t: usize) -> Checked<Vec<[u64; 7]>> {
    let f0 = t.ilog2();
    let sent = run.tr.read_digests(2 << f0)?;
    let mut cap = sent.clone();
    for j in 0..1 << f0 {
        let at = 2 * reversed(j as u64, f0) as usize;
        cap[at] = sent[2 * j];
        cap[at + 1] = sent[2 * j + 1];
    }
    Ok(cap)
}

/// Sample(o): the cap, a point (row, bit, column) and the value there. The seventh column coordinate names the oracle.
pub fn sample(run: &mut Run, p: &Inner, oracle: u64) -> Checked<Sample> {
    let cap = read_cap(run, 72)?;
    let pt = run.tr.chal_es(p.hc + 13)?;
    let value = run.tr.read_e()?;
    let col = eq_table(&[&pt[p.hc + 7..], &[E4::of(K(oracle))]].concat());
    Ok(Sample {
        cap,
        claim: Claim { col, bit: eq_table(&pt[p.hc + 1..p.hc + 7]), row: pt[..p.hc + 1].to_vec(), value },
    })
}

/// One committed tree: its cap, and the weight of each word of a row in the value y_q of a query.
struct Tree {
    cap: Vec<[u64; 7]>,
    weights: Vec<E4>,
}

/// A set of queries on trees of one shape.
struct Set {
    trees: Vec<Tree>,
    rate: usize,
    queries: usize,
}

/// What a term of the last test weighs: a function of the row point r.
enum Form {
    /// The ring switch: xi, the point pr || pc and the column challenges cp.
    Ring(Vec<E4>, Vec<E4>, Vec<E4>),
    /// The sample zd out of the domain.
    Ood(E4),
    /// Rows x_q of the code, each with its power of gq.
    Rows(Vec<(u64, E4)>),
}

/// A term: its form, a factor, its block, and its variables, of which those from unbound on are bound.
struct Term {
    form: Form,
    scale: E4,
    block: bool,
    r: Vec<E4>,
    unbound: usize,
}

impl Term {
    /// A term over n variables, none bound.
    fn new(form: Form, scale: E4, block: bool, n: usize) -> Term {
        Term { form, scale, block, r: vec![E4::ZERO; n], unbound: n }
    }
    /// A challenge at a position: it binds the top unbound variable if that lies there, and else selects the block.
    fn take(&mut self, position: usize, y: E4) {
        if self.unbound == position + 1 {
            self.r[position] = y;
            self.unbound = position;
        } else {
            self.scale *= if self.block { y } else { E4::ONE + y };
        }
    }
    /// Ring, Ood or Rows at the bound point.
    fn value(&self, cm: &Cm) -> E4 {
        let mut sum = E4::ZERO;
        match &self.form {
            Form::Ring(xi, point, cp) => {
                let (at, mut point) = ([&self.r[..], cp].concat(), point.clone());
                for i in 0..64 {
                    sum += xi[i] * eq(&point, &at);
                    for k in 0..point.len() {
                        point[k] = point[k].frob(1);
                    }
                }
            }
            Form::Ood(zd) => {
                let mut z = *zd;
                sum = E4::ONE;
                for b in (0..self.r.len()).rev() {
                    sum *= E4::ONE + self.r[b] + self.r[b] * z;
                    z *= z;
                }
            }
            Form::Rows(rows) => {
                for q in 0..rows.len() {
                    sum += rows[q].1 * row_weight(&self.r, rows[q].0, cm);
                }
            }
        }
        self.scale * sum
    }
}

/// The ring switch of a group: from 64 values sl_z on bits to one claim on words, then the rounds on columns.
fn ring_switch(run: &mut Run, sl: &[E4], columns: usize) -> Checked<(Vec<E4>, Vec<E4>)> {
    let ch = run.tr.chal_es(2)?;
    let (mut xi, mut sl) = (vec![E4::ONE], sl.to_vec());
    run.claim = E4::ZERO;
    for i in 0..64 {
        for z in 0..64 {
            run.claim += xi[i] * sl[z].scale(K(1 << z));
            sl[z] = sl[z].frob(1);
        }
        xi.push(xi[i] * ch[i / 32].frob(i));
    }
    Ok((xi, run.falling(columns)?))
}

/// Group 1: its claims, batched by powers of u, come down to one point (pr, pc, pb) and 64 values on bits.
fn batch(run: &mut Run, claims: &[Claim], rows: usize) -> Checked<(Vec<E4>, Vec<E4>)> {
    let u = run.tr.chal_e()?;
    run.claim = E4::ZERO;
    for i in 0..claims.len() {
        run.claim += power(u, i as u64) * claims[i].value;
    }
    let (pr, pc, pb) = (run.falling(rows)?, run.falling(7)?, run.falling(6)?);
    let sl = run.tr.read_list(64)?;
    let mut weight = E4::ZERO;
    for i in 0..claims.len() {
        let c = &claims[i];
        weight += power(u, i as u64) * eq(&c.row, &pr) * extend(&c.col, &pc) * extend(&c.bit, &pb);
    }
    require(run.claim == weight * extend(&sl, &pb), "the claims of group 1")?;
    Ok(([pr, pc].concat(), sl))
}

/// The rows x_q of a set of depth dp, from the drawn words iw. Its first query has the number q.
fn positions(iw: &[u64], mut q: usize, queries: usize, dp: usize) -> Vec<u64> {
    let mut x = Vec::with_capacity(queries);
    for f in (0..=queries.ilog2()).rev() {
        for j in 0..((queries as u64 >> f) & 1) << f {
            let low = dp - f as usize;
            x.push(
                ((iw[q % iw.len()] >> (21 * (q / iw.len()))) & ((1 << low) - 1)) + (reversed(j, f) << low),
            );
            q += 1;
        }
    }
    x
}

/// Takes row x of a tree of depth dp with its siblings, checks the path to the cap, and gives the row's value.
fn open_row(run: &mut Run, salt: &SaltWords, tree: &Tree, x: u64, dp: usize) -> Checked<E4> {
    let row = run.tr.hint(tree.weights.len())?;
    let (mut d, mut index) = (hash(salt, row, DOM_ROW, 1), x);
    for _ in 0..dp - tree.cap.len().ilog2() as usize {
        let sibling = run.tr.hint(7)?;
        let pair = if index & 1 == 0 { [&d, sibling].concat() } else { [sibling, &d].concat() };
        d = hash(salt, &pair, DOM_NODE, 1);
        index >>= 1;
    }
    require(tree.cap[index as usize] == d, "a path of an oracle")?;
    let mut y = E4::ZERO;
    for i in 0..row.len() {
        y += tree.weights[i].scale(K(row[i]));
    }
    Ok(y)
}

/// The weights of a level's row, 2^|pt| elements in turn: limb l of element j weighs eq(pt, j) Y^l.
fn element_weights(pt: &[E4]) -> Vec<E4> {
    let mut w = Vec::new();
    for e in eq_table(pt) {
        for l in 0..4 {
            let mut limb = [0u64; 4];
            limb[l] = 1;
            w.push(e * E4::from_words(&limb));
        }
    }
    w
}

/// Section 9. The claim on O1 has the column point pc, and caps holds the caps of O1, O2 and O3.
pub fn open(
    run: &mut Run,
    p: &Inner,
    salt: &SaltWords,
    o1: &Claim,
    pc: &[E4],
    group1: &[Claim],
    caps: [Vec<[u64; 7]>; 3],
) -> Checked<()> {
    run.tr.chal_e()?; // u, whose power 0 weighs the one claim of group 0
    let sl = run.tr.read_list(64)?;
    let mut sum = E4::ZERO;
    for b in 0..64 {
        sum += o1.bit[b] * sl[b];
    }
    require(sum == o1.value, "the claim of group 0")?;
    let (xi0, cp0) = ring_switch(run, &sl, 6)?;
    let h0 = run.claim;
    let (point1, sl) = batch(run, group1, p.group1_rows)?;
    let (xi1, cp1) = ring_switch(run, &sl, 7)?;
    let h1 = run.claim;

    // O1 sends all columns but 55, which meets no committed word. O3's 39 columns have the numbers 64 to 102.
    let (e0, e1) = (eq_table(&cp0), eq_table(&cp1));
    let [cap1, cap2, cap3] = caps;
    let o1_tree = Tree { cap: cap1, weights: [&e0[..55], &e0[56..]].concat() };
    let o2_tree = Tree { cap: cap2, weights: e1[..p.o2_columns].to_vec() };
    let o3_tree = Tree { cap: cap3, weights: e1[64..103].to_vec() };
    let mut sets = vec![Set { trees: vec![o1_tree], rate: 4, queries: 104 }];
    let mut joining = vec![Set { trees: vec![o2_tree, o3_tree], rate: 6, queries: 72 }];

    run.claim = h0;
    let mut size = p.group0_rows;
    let mut terms = vec![Term::new(Form::Ring(xi0, [&o1.row, pc].concat(), cp0), E4::ONE, false, size)];
    let (mut fin, mut pt) = (Vec::new(), Vec::new());
    for l in 0..3 {
        let tot = size + (l == 1) as usize;
        if l == 1 {
            let zj = run.tr.chal_e()?;
            run.claim += zj * h1;
            terms.push(Term::new(Form::Ring(xi1.clone(), point1.clone(), cp1.clone()), zj, true, size));
            sets.append(&mut joining);
        }
        let (mut next, mut zd, mut vd) = (Vec::new(), E4::ZERO, E4::ZERO);
        if l < 2 {
            next = read_cap(run, p.levels[l].2)?;
            zd = run.tr.chal_e()?;
            vd = run.tr.read_e()?;
        } else {
            fin = run.tr.read_list(1 << tot)?;
        }
        run.tr.grind(p.pow[l])?;
        let t = sets[0].queries + if l == 1 { sets[1].queries } else { 0 };
        let mut iw = Vec::new();
        for _ in 0..t.div_ceil(3) {
            iw.push(run.tr.chal_w()?);
        }
        let gq = run.tr.chal_e()?;
        let mut first = 0;
        for i in 0..sets.len() {
            let dp = size + sets[i].rate;
            let x = positions(&iw, first, sets[i].queries, dp);
            let mut rows = Vec::new();
            for q in 0..x.len() {
                rows.push((x[q], power(gq, (t + 1 - first - q) as u64)));
            }
            for tree in &sets[i].trees {
                for q in 0..x.len() {
                    let y = open_row(run, salt, tree, x[q], dp)?;
                    run.claim += rows[q].1 * y;
                }
            }
            terms.push(Term::new(Form::Rows(rows), E4::ONE, i == 1, size));
            first += x.len();
        }
        if l < 2 {
            run.claim += gq * vd;
            terms.push(Term::new(Form::Ood(zd), gq, false, tot));
        }
        pt = run.falling(if l < 2 { p.levels[l].0 } else { tot })?;
        require(l != 1 || pt[pt.len() - 1] != E4::ONE, "the challenge of the join")?;
        size = tot - pt.len();
        for i in (0..pt.len()).rev() {
            require(pt[i] != E4::ZERO, "a zero challenge")?;
            for term in &mut terms {
                term.take(size + i, pt[i]);
            }
        }
        if l < 2 {
            let tree = Tree { cap: next, weights: element_weights(&pt) };
            sets = vec![Set { trees: vec![tree], rate: p.levels[l].1, queries: p.levels[l].2 }];
        }
    }
    let (cm, last) = (Cm::new(), extend(&fin, &pt));
    let mut weight = E4::ZERO;
    for term in &terms {
        weight += term.value(&cm);
    }
    require(last != E4::ZERO && weight * last == run.claim, "the last test of the opening")?;
    require(run.tr.proof.done(), "words left")
}

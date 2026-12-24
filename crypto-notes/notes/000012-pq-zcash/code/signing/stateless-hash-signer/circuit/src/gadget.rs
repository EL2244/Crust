//! The verifier as a circuit: routed (Section 7) or with a call for every chain step.
use crate::signer::*;
use base::{and, andc, bit, chk, eq_if, on};
use prover::{circuit::*, field::kinv, hash::Dg};

#[derive(Clone, Copy, PartialEq)]
pub enum Layout { Routed, Plain }
/// A word of a hash input: chosen by the prover, tied to a wire, or constant.
#[derive(Clone)]
pub enum Word { New(u64), Wire(Kv), Const(u64) }
use Word::*;
pub fn new(w: &[u64]) -> Vec<Word> { w.iter().map(|x| New(*x)).collect() }
pub fn wires(w: &[Kv]) -> Vec<Word> { w.iter().cloned().map(Wire).collect() }

fn block(c: &mut Cx, cv: &Dv, m: &[Word], control: u64, select: Option<(&Dv, Kv)>) -> (Vec<Kv>, Dv) {
    let constants: Vec<Kv> = m.iter().map(|w| if let Const(x) = w { c.ck(*x) } else { Kv::default() }).collect();
    let input = std::array::from_fn(|i| if i < 4 { In::Wire(&cv[i]) } else {
        match m.get(i - 4) { Some(New(x)) => In::New(*x), Some(Wire(x)) => In::Wire(x), Some(Const(_)) => In::Wire(&constants[i - 4]), None => In::Zero }
    });
    let control = c.ck(control);
    let (words, out) = c.compress(&Kv::default(), &control, &input, select);
    (words[4..4 + m.len()].to_vec(), out)
}
/// BLAKE3 after its first block; returns the input wires and the output.
pub fn tail_in(c: &mut Cx, cv: &Dv, m: &[Word]) -> (Vec<Kv>, Dv) {
    let (mut s, mut words) = (cv.clone(), vec![]);
    for (i, b) in m.chunks(8).enumerate() {
        let (w, o) = block(c, &s, b, tail_control(i, m.len()), None);
        words.extend(w);
        s = o;
    }
    (words, s)
}
/// One-block call in which message words 2h - 4 and 2h - 3 equal cur for each set bit h of select.
fn select_call(c: &mut Cx, cv: &Dv, m: &[Word], cur: &[Kv], select: Kv) -> (Vec<Kv>, Dv) {
    let cur: Dv = std::array::from_fn(|i| cur[i % cur.len()].clone());
    block(c, cv, m, tail_control(0, m.len()), Some((&cur, select)))
}
/// Merkle step on 16-byte values under a two-word address; b is the side of x. Returns the first address word as wired, and the output.
fn node(c: &mut Cx, cv: &Dv, address: [Kv; 2], x: &[Kv], b: &Kv, sibling: &Half) -> (Kv, Dv) {
    let xv = [x[0].v(), x[1].v()];
    let pair = if b.v() == 0 { [xv, *sibling] } else { [*sibling, xv] }.concat();
    let mut select = c.ck(8);
    select.acc_bit(b, 8 ^ 16);
    let (w, o) = select_call(c, cv, &[wires(&address), new(&pair)].concat(), &x[..2], select);
    (w[0].clone(), o)
}
/// Merkle step on 32-byte values.
pub fn wide_node(c: &mut Cx, cv: &Dv, x: &Dv, b: &Kv, sibling: &Dg) -> Dv {
    let xv = base::val(x);
    let pair = if b.v() == 0 { [xv, *sibling] } else { [*sibling, xv] }.concat();
    let mut select = c.ck(12);
    select.acc_bit(b, 12 ^ 48);
    select_call(c, cv, &new(&pair), x, select).1
}
/// The digit sum, by adding neighbouring fields of a word. Dividing by a power of two is exact after a mask.
fn digit_sum(c: &mut Cx, y: &[Kv]) -> Kv {
    let zero = Kv::default();
    let split = |c: &mut Cx, x: &Kv, mask: u64, width: u32| { let lo = andc(c, x, mask); let hi = x.xor(&lo).scale(kinv(1 << width)); (lo, hi) };
    let ((e0, o0), (e1, o1)) = (split(c, &y[0], !0 / 3, 1), split(c, &y[1], !0 / 3, 1));
    let ((a, b), (d, e)) = (split(c, &e0.xor(&e1.scale(2)), !0 / 5, 2), split(c, &o0.xor(&o1.scale(2)), !0 / 5, 2));
    let (ab, de) = (c.alu(&a, &b, &zero).0, c.alu(&d, &e, &zero).0);
    let mut s = c.alu(&ab, &de, &zero).0;
    for (mask, width) in [(!0 / 17, 4), (!0 / 257, 8), (!0 / 65537, 16), (!0 >> 32, 32)] {
        let (lo, hi) = split(c, &s, mask, width);
        s = c.alu(&lo, &hi, &zero).0;
    }
    s
}

/// A row of the routed layout: input, tag and selector.
#[derive(Clone, Copy, Default)]
pub struct Row { pub input: Half, pub tag: u64, pub sel: u64 }
/// The verifier's steps, chain by chain (the converse of Lemma 5). Outside the windowed set the rows are not a solution.
pub fn route(h: &Hash, l: usize, al: u64, digits: &[usize], values: &[Half]) -> Vec<Row> {
    let mut rows = vec![];
    for (i, &a) in digits.iter().enumerate() {
        for p in (0..a).rev() {
            let sel = if p > 0 { 15 } else { (i.wrapping_sub(window_base(rows.len().min(D - 1))) & 15) as u64 };
            rows.push(Row { input: h.walk(l, al, i, a, p + 1, values[i]), tag: 1 << i, sel });
        }
    }
    rows.resize(D, Row::default());
    rows
}
fn triple(a: &Kv, b: &Kv, c: &Kv) -> Fv { Fv::pack(&[a.clone(), b.clone(), c.clone()]) }
/// Constraints 1 to 3 of Section 7 on the digest y and the ends (two wires each).
pub fn routed_chains(c: &mut Cx, cv: &Dv, l: usize, al: &Kv, y: &[Kv], ends: &[Kv], rows: &[Row]) {
    let (zero, one) = (Kv::default(), c.ck(1));
    // Selector bits, the indicators of their three low bits, chi and zeta.
    let (mut indicators, mut high, mut chi) = (vec![], vec![], vec![]);
    for r in rows {
        let s: Vec<Kv> = (0..4).map(|b| bit(c, "selector bit", r.sel >> b & 1)).collect();
        let (s01, s02, s12) = (c.mulk(&s[0], &s[1]), c.mulk(&s[0], &s[2]), c.mulk(&s[1], &s[2]));
        let s012 = c.mulk(&s01, &s[2]);
        let monomial = [&one, &s[0], &s[1], &s01, &s[2], &s02, &s12, &s012];
        indicators.push((0..8).map(|i| (0..8).filter(|m| m & i == i).fold(zero.clone(), |e, m| e.xor(monomial[m]))).collect::<Vec<Kv>>());
        chi.push(c.mulk(&s012, &s[3]));
        high.push(s[3].clone());
    }
    chi.push(one.clone());
    let mut zeta: Vec<Kv> = (0..D).map(|j| c.mulk(&chi[j], &chi[j + 1])).collect();
    zeta.push(one.clone());
    chk(c, "run", |c| for j in 0..D { c.enforce(chi[j].f(), zeta[j + 1].f(), zero.f()); });
    // One call a row, at position chi + zeta.
    let calls: Vec<(Vec<Kv>, Dv)> = rows.iter().enumerate().map(|(j, r)| {
        let mut address = c.ck(ad(1, l, 0));
        address.acc_bit(&chi[j], 1 << 14);
        address.acc_bit(&zeta[j], 3 << 14);
        tail_in(c, cv, &[Wire(al.clone()), Wire(address), New(r.input[0]), New(r.input[1]), New(r.tag)])
    }).collect();
    // The sixteen-way selection, on output and tag together.
    for j in 0..D {
        let choice: Vec<Fv> = (0..16).map(|s| if s < 15 {
            let i = window_base(j) + s;
            triple(&ends[2 * i], &ends[2 * i + 1], &c.ck(1 << i))
        } else { calls.get(j + 1).map_or(Fv::default(), |n| Fv::pack(&n.0[2..])) }).collect();
        let shift: Vec<Fv> = (0..8).map(|s| choice[s].add(&choice[s + 8])).collect();
        let out = triple(&calls[j].1[0], &calls[j].1[1], &calls[j].0[4]);
        let low = c.dot(indicators[j].iter().map(Kv::f).zip(&choice), &out);
        let up = c.dot(indicators[j].iter().map(Kv::f).zip(&shift), &Fv::default());
        chk(c, "link", |c| c.enforce(high[j].f(), &up, &low));
    }
    // The XORs of the tags at positions 0, 1 and 2, as the three coordinates of one sum.
    let position: Vec<Fv> = (0..D).map(|j| triple(&chi[j].xor(&one), &chi[j].xor(&zeta[j]), &zeta[j])).collect();
    let sum = c.dot(calls.iter().map(|n| n.0[4].f()).zip(&position), &Fv::default());
    let got: Vec<Kv> = sum.v.0.iter().map(|w| c.word(*w)).collect();
    c.eq(&Fv::pack(&got), &sum);
    let both = and(c, &y[0], &y[1]);
    chk(c, "mask 0", |c| c.eqk(&got[0], &y[0].xor(&y[1]).xor(&both)));
    chk(c, "mask 1", |c| c.eqk(&got[1], &y[1]));
    chk(c, "mask 2", |c| c.eqk(&got[2], &both));
}
/// The inputs of the calls at positions 0, 1 and 2 of each chain, with zero where the digit asks for no call.
pub fn plain_inputs(h: &Hash, l: usize, al: u64, digits: &[usize], values: &[Half]) -> Vec<[Half; 3]> {
    digits.iter().enumerate().map(|(i, &a)| [0, 1, 2].map(|p| if p < a { h.walk(l, al, i, a, p + 1, values[i]) } else { [0; 2] })).collect()
}
/// Three calls a chain. A call takes the output of the one before if the digit asks for both, and the end is the last output unless the digit is 0.
pub fn plain_chains(c: &mut Cx, cv: &Dv, l: usize, al: &Kv, y: &[Kv], ends: &[Kv], inputs: &[[Half; 3]]) {
    let (b0, b1) = (c.bits(&y[0], 0, 64), c.bits(&y[1], 0, 64));
    for i in 0..V {
        let both = c.mulk(&b0[i], &b1[i]);
        let mut last: Option<Dv> = None;
        for (p, tied) in [(2, &both), (1, &both), (0, &b1[i])] {
            let (x, select) = (inputs[i][p], tied.scale(if on(["tie 0", "tie 1", ""][p]) { 8 } else { 0 }));
            let m = [Wire(al.clone()), Const(ad(1, l, p as u64)), New(x[0]), New(x[1]), Const(1 << i)];
            last = Some(match &last { None => tail_in(c, cv, &m).1, Some(o) => select_call(c, cv, &m, &o[..2], select).1 });
        }
        let some = b0[i].xor(&b1[i]).xor(&both);
        chk(c, "end", |c| eq_if(c, &some, &last.unwrap()[..2], &ends[2 * i..2 * i + 2]));
    }
}
pub fn sum_is_d(c: &mut Cx, y: &[Kv]) { chk(c, "sum", |c| { let (s, d) = (digit_sum(c, y), c.ck(D as u64)); c.eqk(&s, &d); }); }

/// Vf(vk, m, s) accepts.
pub fn verify_in(c: &mut Cx, layout: Layout, id: &Dg, vk: &Dv, m: &Dv, s: &Signature) {
    let (h, trace) = (Hash::new(&s.p, id), verify_traced(id, &base::val(vk), &base::val(m), s).1);
    let iv = c.cd(&IV);
    let first: Vec<Word> = new(&s.p).into_iter().chain(id.iter().map(|x| Const(*x))).collect();
    let cv = block(c, &iv, &first, FIRST_CONTROL, None).1;
    let delta = tail_in(c, &cv, &[vec![Const(0), Const(8)], new(&s.r), wires(vk), wires(m)].concat()).1;
    let leaf_bits: Vec<Kv> = (1..4).flat_map(|w| c.bits(&delta[w], 0, 64)).collect();
    let mut roots = vec![Wire(delta[0].clone()), Const(ad(7, 0, 0))];
    for (i, (x, path)) in s.fors.iter().enumerate() {
        let bits = &leaf_bits[A * i..A * (i + 1)];
        let address = |c: &Cx, s, j: usize| { let mut a = c.ck(ad(s, j, 512 * i as u64)); for (t, b) in bits[j..].iter().enumerate() { a.acc_bit(b, 1 << (14 + t)); } a };
        let a = address(c, 5, 0);
        let mut value = tail_in(c, &cv, &[Wire(delta[0].clone()), Wire(a), New(x[0]), New(x[1])]).1;
        for j in 0..A { let a = address(c, 6, j + 1); value = node(c, &cv, [delta[0].clone(), a], &value, &bits[j], &path[j]).1; }
        roots.extend(wires(&value[..2]));
    }
    let mut top = tail_in(c, &cv, &roots).1;
    // al runs through I >> 0, I >> 1, ...: each step removes one bit, and nothing is left at the top.
    let mut al = delta[0].clone();
    for (l, layer) in s.layers.iter().enumerate().rev() {
        let y = tail_in(c, &cv, &[Wire(al.clone()), Const(ad(4, l, 0)), Wire(top[0].clone()), Wire(top[1].clone()), New(layer.counter)]).1;
        let ends = trace[l].ends.concat();
        let (e0, first) = tail_in(c, &cv, &[vec![Wire(al.clone()), Const(ad(2, l, 0))], new(&ends[..2 * FIRST])].concat());
        let (e1, leaf) = tail_in(c, &cv, &[vec![Wire(al.clone()), Const(ad(2, l, 1))], wires(&first[..2]), new(&ends[2 * FIRST..])].concat());
        let ends = [&e0[2..], &e1[4..]].concat();
        sum_is_d(c, &y);
        let digits: Vec<usize> = (0..V).map(|i| digit(&trace[l].y, i)).collect();
        if layout == Layout::Routed {
            let rows = route(&h, l, al.v(), &digits, &layer.values);
            routed_chains(c, &cv, l, &al, &y, &ends, &rows);
        } else { plain_chains(c, &cv, l, &al, &y, &ends, &plain_inputs(&h, l, al.v(), &digits, &layer.values)); }
        top = leaf;
        for (j, sibling) in layer.path.iter().enumerate() {
            let (b, a) = (c.bit(al.v() & 1 == 1), c.ck(ad(3, l, j as u64 + 1)));
            (al, top) = node(c, &cv, [al.xor(&b).scale(kinv(2)), a], &top, &b, sibling);
        }
    }
    c.eqk(&al, &Kv::default());
    chk(c, "key", |c| c.eqd(&top, vk));
}

//! The single-proof variant (G.8): the signature checks are back in each cell's proof.
use crate::signer::*;
use base::{andc, bit, hk_in, not, sel, Dg, A};
use prover::circuit::*;
use prover::field::F;
use values::gadget::*;
use values::value::{self, create, spend, OFFSET};
use values::*;

pub const SHAPE: &str = "10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3@73";

/// What a link carries.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Carried {
    pub u: u64,
    pub open: u64,
    pub need: u64,
    pub last: u64,
    pub class: u64,
    pub mask: u64,
    pub pol: Dg,
}

impl Carried {
    fn words(&self) -> Vec<u64> {
        [&[self.u, self.open, self.need, self.last, self.class, self.mask][..], &self.pol].concat()
    }
    pub fn link(&self, su: Suite, s: &Mask) -> Dg {
        su.com("lk", &kh("ls", &self.words()), s)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Witness {
    /// as for P; e[0] is read only in the first cell
    pub cell: value::Witness,
    pub m: [Dg; 3],
    /// 2^i
    pub place: u64,
    pub entering: Carried,
    pub class: [u64; 3],
    pub mask: u64,
    pub seats: [Seat; 2],
    /// the boundary written in place of last, if the circuit lets the prover raise it
    pub boundary: u64,
}

impl Witness {
    pub fn fact(&self) -> Dg {
        kh("st", &[&self.cell.fact.words()[..], &self.m.concat(), &[self.place]].concat())
    }
}

/// The relation; returns the fact and what the cell hands on. 834 hash calls, before the trapdoor branch.
pub fn relation(c: &mut Cx, vp: &value::Params, p: &Params, raise: bool, w: &Witness) -> (Dv, Carried) {
    let (su, v, z) = (p.suite, &w.cell, Kv::default());
    let first = bit(c, "fact.first", v.fact.first);
    let last_cell = bit(c, "fact.last", v.fact.last);
    let kind = [c.ck(2).xor(&first.scale(1 << 8)).xor(&last_cell.scale(1 << 9))];
    let rest = [&v.fact.words()[1..], &w.m.concat(), &[w.place]].concat();
    let (x, digest) = hk_in(c, "st", &[A::W(&kind), A::N(&rest)]);
    let (out, root, lk, lk_next, m, place) = (&x[1], &x[2..6], &x[26..30], &x[30..34], &x[34..46], &x[46]);
    let (later, more) = (not(c, &first), not(c, &last_cell));

    // the first commitment is the first gate or the entering link
    let (st, inner) = hk_in(c, "ls", &[A::N(&w.entering.words())]);
    let e = v.e.map(|a| c.word(a));
    let opened = sel(c, &first, &inner, &[e[0].clone(), z.clone(), z.clone(), z.clone()]);
    let g1 = com_in(c, su, "lk", "", &opened, A::N(&v.e_mask[0]));
    let g2 = cv_in(c, su, "", &e[1], &v.e_mask[1]);
    let both = hk_in(c, "fg", &[A::W(&g1), A::W(&g2)]).1;
    equal_if(c, "in.gates", &first, &both, lk);
    equal_if(c, "in.link", &later, &g1, lk);
    zero_if(c, "in.out", &later, out);
    let offset = c.ck(OFFSET);
    let start = sub(c, &offset, out);
    zero_if(c, "in.sum", &first, &st[0].xor(&start));
    equal_if(c, "in.state", &first, &st[1..], &vec![z.clone(); 9]);
    range(c, "in.range", &st[0], 63);
    let (mut u, open, mut need, mut last, mut pol) = (st[0].clone(), &st[1], st[2].clone(), st[3].clone(), dv(&st[6..]));
    range(c, "in.open", open, 1);
    range(c, "in.need", &need, 8);
    range(c, "in.last", &last, 8);

    // the class, the mask and the message
    let k = w.class.map(|b| bit(c, "class.bit", b));
    let one = c.ck(1);
    zero_if(c, "class.one", &k[1], &k[2]);
    is_zero(c, "class.one", &k[0].xor(&k[1]).xor(&k[2]).xor(&one));
    let (class, mask) = (k[1].xor(&k[2].scale(2)), c.word(w.mask));
    range(c, "mask.range", &mask, 32);
    equal_if(c, "mask.keep", open, &[class.clone(), mask.clone()], &st[4..6]);
    let here = base::and(c, &mask, place);
    is_zero(c, "mask.here", &here.xor(place));
    let below = sub(c, place, &one);
    let lower = base::and(c, &mask, &below);
    let shut = not(c, open);
    zero_if(c, "mask.lowest", &shut, &lower);
    let mk = sel(c, &k[1], &m[..4], &m[4..8]);
    let mk = sel(c, &k[2], &mk, &m[8..]);
    let msg = hk_in(c, "msg", &[A::W(&mk), A::W(&[mask.clone()])]).1;

    for j in 0..2 {
        let (nf, cm) = (&x[6 + 4 * j..10 + 4 * j], &x[14 + 4 * j..18 + 4 * j]);
        let (q, value) = spend(c, vp, &v.input[j], A::N(&v.input[j].pol), nf, root, &v.free[j]);
        let paid = create(c, vp, j, &v.output[j], nf, cm, &v.free[j]);
        if j == 0 {
            for (name, a) in ["gate.le1", "gate.le2"].into_iter().zip(&e) {
                let over = less(c, &paid, a);
                zero_if(c, name, &first, &over);
            }
        }
        let s = add(c, &u, &value);
        u = sub(c, &s, &paid);
        range(c, "balance.range", &u, 63);
        let checked = check(c, p, &w.seats[j]);
        let at = crate::signer::place(c, p, &w.seats[j], &checked, &msg);
        let begun;
        (begun, need, last) = count(c, &w.seats[j], &at, &need, &last, &pol);
        pol = base::seld(c, &begun, &pol, &at.pol);
        equal(c, "action.pol", &q, &pol);
        let (low, top) = (Fv::pack(&pol), pol[3].f().clone());
        let (a, b) = if !low.v.is_zero() { (low.v.inv(), F::ZERO) } else { (F::ZERO, top.v.inv()) };
        let (a, b, unit) = (c.elem(a), c.elem(b), c.cf(F::ONE));
        base::chk(c, "action.nonzero", |c| c.dot_is(&[(&low, &a), (&top, &b)], &unit));
    }

    // the mask stays open exactly if it has a higher cell
    let upto = place.xor(&below);
    let open = less(c, &upto, &mask);
    let shut = not(c, &open);
    zero_if(c, "close.need", &shut, &need);
    zero_if(c, "end.open", &last_cell, &open);
    if raise {
        let b = c.word(w.boundary);
        let (lowered, high) = (less(c, &b, &last), andc(c, &b, !31));
        is_zero(c, "boundary.raise", &lowered);
        is_zero(c, "boundary.range", &high);
        last = b;
    }
    let kept = sel(c, &open, &vec![z.clone(); 7], &[&[last, class, mask][..], &pol].concat());
    let state = [&[u.clone(), open, need][..], &kept].concat();
    let inner = hk_in(c, "ls", &[A::W(&state)]).1;
    let y = com_in(c, su, "lk", "", &inner, A::N(&v.next_mask));
    zero_if(c, "end.sum", &last_cell, &u.xor(&offset));
    equal_if(c, "end.zero", &last_cell, &zero_digest(), lk_next);
    equal_if(c, "end.link", &more, &y, lk_next);
    let s: Vec<u64> = state.iter().map(|x| x.v()).collect();
    (digest, Carried { u: s[0], open: s[1], need: s[2], last: s[3], class: s[4], mask: s[5], pol: base::val(&dv(&state[6..])) })
}

/// Turns the cells of P into cells of this variant. plan gives, for each cell, its class, mask, boundary
/// and a function from the message to its two seats.
pub fn chain(vp: &value::Params, p: &Params, raise: bool, cells: &[value::Witness], m: &[Dg; 3],
    plan: &dyn Fn(usize, &dyn Fn(usize, u64) -> Dg) -> (usize, u64, u64, [Seat; 2])) -> Vec<Witness> {
    let mut v: Vec<Witness> = vec![];
    let mut entering = Carried { u: OFFSET.wrapping_sub(cells[0].fact.out), ..Default::default() };
    for (i, cell) in cells.iter().enumerate() {
        let (k, mask, boundary, seats) = plan(i, &|k, mask| message(&m[k], mask));
        let class = [0, 1, 2].map(|j| (j == k) as u64);
        let mut w = Witness { cell: cell.clone(), m: *m, place: 1 << i, entering, class, mask, seats, boundary };
        if let Some(b) = v.last() {
            w.cell.fact.lk = b.cell.fact.lk_next;
        }
        entering = relation(&mut Cx::native(), vp, p, raise, &w).1;
        base::failed();
        w.cell.fact.lk_next = if i + 1 == cells.len() { Z } else { entering.link(p.suite, &cell.next_mask) };
        v.push(w);
    }
    v
}

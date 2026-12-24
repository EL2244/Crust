//! The applications of Au0, Au, J and Arr (A.3), without the trapdoor branch, which the step adds.
use crate::signer::*;
use base::{bit, chk, hk_in, not, sel, seld, val, Dg, A};
use prover::circuit::*;
use prover::field::F;
use values::gadget::*;
use values::*;

#[derive(Clone, Debug, Default)]
pub struct Start {
    pub msg: Dg,
    pub seats: [Seat; 4],
    pub keep: u64,
}

impl Start {
    /// The witness of NULL.
    pub fn null(p: &Params) -> Start {
        Start { msg: Z, seats: std::array::from_fn(|_| Seat::idle(p)), keep: 0 }
    }
}

/// Au0: four Signers from the zero state. With copies, the signature checks are laid out in parallel
/// above the given number of shared blocks.
pub fn au0(c: &mut Cx, p: &Params, shared: Option<usize>, w: &Start) -> Dv {
    if let (Some(n), false) = (shared, c.mode == Mode::Native) {
        c.parallel(n, 4);
    }
    let msg = c.digest(&w.msg);
    let mut st = State::default();
    for (i, s) in w.seats.iter().enumerate() {
        let checked = c.copy(i, |c| check(c, p, s));
        st = signer(c, p, s, &checked, &msg, &st);
    }
    let o = st.fact(c, &msg);
    let zero = zero_digest();
    let root = sn_in(c, tie("au0.left", &zero, &w.seats[0].free), A::W(&o));
    let keep = bit(c, "au0.keep", w.keep);
    seld(c, &keep, &zero, &root)
}

/// How one cell's rk is opened: a place in ak' for each policy, as two selector words, and the mask.
#[derive(Clone, Debug, Default)]
pub struct Opening {
    pub pick: [[u64; 2]; 2],
    pub mask: Mask,
    /// test hook: the policies that are hashed
    pub raw: Option<[Dg; 2]>,
    pub bridge: Bridge,
}

/// One cell's part of the bridge (K.3): the public nu, gamma_0..2 and y-bar, and the pad.
#[derive(Clone, Debug, Default)]
pub struct Bridge {
    pub public: [u64; 15],
    pub pad: [u64; 15],
}

#[derive(Clone, Debug, Default)]
pub struct Step {
    pub m: [Dg; 3],
    /// one entry for each of the 32 slots, Z for an absent cell
    pub rk: Vec<Dg>,
    pub on_p: u64,
    pub on_o: u64,
    /// the halves of the child's root
    pub p: Dg,
    pub o: Dg,
    pub cov: u64,
    pub state: Tally,
    pub msg: Dg,
    pub seat: Seat,
    pub close: [u64; 3],
    /// one selector word for each slot
    pub mask: Vec<u64>,
    pub replace: [u64; 3],
    pub open: Vec<Opening>,
    pub keep: u64,
    pub free: Dg,
}

/// The form of Au: the number of cells that a step can close, and whether it has its half of the bridge.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Form {
    pub cells: usize,
    pub bridge: bool,
}

impl Form {
    pub const STANDARD: Form = Form { cells: MAX_CELLS, bridge: false };
}

fn part_in(c: &mut Cx, cov: &Kv, m: A, r: A) -> (Vec<Kv>, Dv) {
    let head = [c.ck(4).xor(&cov.scale(1 << 32))];
    hk_in(c, "st", &[A::W(&head), m, r])
}

/// g = 0, or d is not Z
fn nonzero_if(c: &mut Cx, name: &'static str, g: &Kv, d: &Dv) {
    let (low, top) = (Fv::pack(d), d[3].f().clone());
    let (a, b) = if !low.v.is_zero() { (low.v.inv(), F::ZERO) } else { (F::ZERO, top.v.inv()) };
    let (a, b) = (c.elem(a * g.f().v), c.elem(b * g.f().v));
    chk(c, name, |c| c.dot_is(&[(&low, &a), (&top, &b)], g.f()));
}

/// y is the digest that two bits pick among four
fn picked(c: &mut Cx, among: &[Dv; 4], pick: [u64; 2], y: &[Kv]) {
    let (b0, b1) = (bit(c, "close.pick.bit", pick[0]), bit(c, "close.pick.bit", pick[1]));
    let both = c.mulk(&b0, &b1);
    let x = |i: &[usize]| -> Dv {
        std::array::from_fn(|q| i.iter().fold(Kv::default(), |s, j| s.xor(&among[*j][q])))
    };
    let (d0, d1, d2) = (x(&[0, 1]), x(&[0, 2]), x(&[0, 1, 2, 3]));
    let rest: Dv = std::array::from_fn(|q| y[q].xor(&among[0][q]));
    chk(c, "close.pick", |c| {
        let low = [&d0, &d1, &d2].map(|d| Fv::pack(d));
        c.dot_is(&[(b0.f(), &low[0]), (b1.f(), &low[1]), (both.f(), &low[2])], &Fv::pack(&rest));
        c.dot_is(&[(b0.f(), d0[3].f()), (b1.f(), d1[3].f()), (both.f(), d2[3].f())], rest[3].f());
    });
}

/// R over slots of 152 bytes: five chunks under R, and their digests under a second key.
pub fn bridged_list(rk: &[Dg], public: &[[u64; 15]]) -> Dg {
    let mut w: Vec<u64> = rk.iter().zip(public).flat_map(|(r, b)| [&r[..], b].concat()).collect();
    w.resize(19 * MAX_CELLS, 0);
    kh("R2", &w.chunks(128).flat_map(|x| kh("R", x)).collect::<Vec<_>>())
}

/// The five equations of the bridge, combined by powers of nu: sum nu^l pad_l + sum gamma_w z_w = y-bar.
fn bridge_test(c: &mut Cx, on: &Kv, public: &[Kv], hashed: &[Kv]) {
    let e: Vec<Fv> = public.chunks(3).map(Fv::pack).collect();
    let pad: Vec<Fv> = hashed[8..].chunks(3).map(Fv::pack).collect();
    let z = [&hashed[..8], &[Kv::default()]].concat();
    let z: Vec<Fv> = z.chunks(3).map(Fv::pack).collect();
    let mut s = pad[4].clone();
    for l in (1..4).rev() {
        s = c.mul_add(&e[0], &s, &pad[l]);
    }
    let sum = c.dot([(&e[0], &s), (&e[1], &z[0]), (&e[2], &z[1]), (&e[3], &z[2])], &pad[0].add(&e[4]));
    chk(c, "bridge.test", |c| c.enforce(on.f(), &sum, &Fv::default()));
}

/// Au
pub fn au(c: &mut Cx, p: &Params, form: Form, child: &Dv, w: &Step) -> Dv {
    let (zero, slot) = (zero_digest(), |v: &[u64], i: usize| *v.get(i).unwrap_or(&0));
    let open = |i: usize| w.open.get(i).cloned().unwrap_or_default();
    let rk_v = |i: usize| w.rk.get(i).copied().unwrap_or(Z);
    let (slots, r): (Vec<Vec<Kv>>, Dv) = if form.bridge {
        let v: Vec<u64> = (0..MAX_CELLS).flat_map(|i| [&rk_v(i)[..], &open(i).bridge.public].concat()).collect();
        let (x, d): (Vec<_>, Vec<_>) = v.chunks(128).map(|x| hk_in(c, "R", &[A::N(x)])).unzip();
        (x.concat().chunks(19).map(|s| s.to_vec()).collect(), hk_in(c, "R2", &[A::W(&d.concat())]).1)
    } else {
        let v: Vec<u64> = (0..form.cells).flat_map(rk_v).collect();
        let (x, d) = hk_in(c, "R", &[A::N(&v)]);
        (x.chunks(4).map(|s| s.to_vec()).collect(), d)
    };
    let (m, big_m) = hk_in(c, "sc", &[A::N(&w.m.concat())]);

    // read the child
    let (on_p, on_o) = (bit(c, "au.on_p", w.on_p), bit(c, "au.on_o", w.on_o));
    let (halves, node) = hk_in(c, "st", &[A::N(&w.p), A::N(&w.o)]);
    let either = c.mulk(&on_p, &on_o).xor(&on_p).xor(&on_o);
    equal_if(c, "au.child", &either, &node, child);
    let cov = c.word(w.cov);
    range(c, "au.cov.range", &cov, 32);
    let (m_in, r_in) = (tie("au.part.m", &big_m, &w.free), tie("au.part.r", &r, &w.free));
    let part = part_in(c, &cov, m_in, r_in).1;
    equal_if(c, "au.part", &on_p, &part, &halves[..4]);
    let off_p = not(c, &on_p);
    zero_if(c, "au.cov.zero", &off_p, &cov);
    let msg = c.digest(&w.msg);
    let (need, last) = (c.word(w.state.need), c.word(w.state.last));
    range(c, "au.need.range", &need, 8);
    range(c, "au.last.range", &last, 8);
    let st = State { need, last, ak: w.state.ak.map(|d| c.digest(&d)) };
    let o = st.fact(c, &msg);
    equal_if(c, "au.ok", &on_o, &o, &halves[4..]);
    let off_o = not(c, &on_o);
    let all = [&st.ak.concat()[..], &[st.need.clone(), st.last.clone()]].concat();
    equal_if(c, "au.state.zero", &off_o, &all, &vec![Kv::default(); 18]);

    // count
    let checked = check(c, p, &w.seat);
    let st = signer(c, p, &w.seat, &checked, &msg, &st);

    // close, or not
    let k = w.close.map(|b| bit(c, "close.bit", b));
    zero_if(c, "close.one", &k[0], &k[1]);
    zero_if(c, "close.one", &k[0].xor(&k[1]), &k[2]);
    let close = k[0].xor(&k[1]).xor(&k[2]);
    let bits: Vec<Kv> = (0..form.cells).map(|i| bit(c, "close.mask.bit", slot(&w.mask, i))).collect();
    let mask = bits.iter().enumerate().fold(Kv::default(), |s, (i, b)| s.xor(&b.scale(1 << i)));
    let open_on = not(c, &close);
    zero_if(c, "close.mask.zero", &open_on, &mask);
    zero_if(c, "close.need", &close, &st.need);
    let mk = sel(c, &k[1], &m[..4], &m[4..8]);
    let mk = sel(c, &k[2], &mk, &m[8..]);
    let signed_mask = [mask.clone()];
    let (mk, signed_mask) = (tie("close.msg.m", &mk, &w.free), tie("close.msg.mask", &signed_mask, &w.free));
    let signed = hk_in(c, "msg", &[mk, signed_mask]).1;
    equal_if(c, "close.msg", &close, &signed, &msg);
    let mut ak = st.ak.clone();
    for j in 1..4 {
        let b = bit(c, "close.replace.bit", w.replace[j - 1]);
        ak[j] = seld(c, &b, &st.ak[j], &st.ak[0]);
    }
    for d in &ak {
        nonzero_if(c, "close.nonzero", &close, d);
    }
    for (i, b) in bits.iter().enumerate() {
        let o = open(i);
        let y = o.raw.unwrap_or(o.pick.map(|q| val(&ak[(q[0] & 1 | q[1] << 1 & 2) as usize])));
        let pad: &[u64] = if form.bridge { &o.bridge.pad } else { &[] };
        let (hashed, inner) = hk_in(c, "rk", &[A::N(&y.concat()), A::N(pad)]);
        for j in 0..2 {
            picked(c, &ak, o.pick[j], &hashed[4 * j..]);
        }
        let rk = com_in(c, p.suite, "rk", if i == 0 { "com.rk" } else { "" }, &inner, A::N(&o.mask));
        equal_if(c, "close.rk", b, &rk, &slots[i][..4]);
        if form.bridge {
            bridge_test(c, b, &slots[i][4..], &hashed);
        }
    }

    // output
    let both = base::and(c, &cov, &mask);
    is_zero(c, "out.disjoint", &both);
    let union = cov.xor(&mask).xor(&both);
    let part = part_in(c, &union, tie("out.m", &big_m, &w.free), tie("out.r", &r, &w.free)).1;
    let o = st.fact(c, &msg);
    let keep = bit(c, "out.keep", w.keep);
    let o = seld(c, &keep, &zero, &o);
    sn_in(c, A::W(&part), A::W(&o))
}

#[derive(Clone, Debug, Default)]
pub struct Join {
    pub m: Dg,
    pub r: Dg,
    pub cov: [u64; 2],
    pub o: [Dg; 2],
    pub free: Dg,
}

/// J
pub fn join(c: &mut Cx, kids: &[Dv], w: &Join) -> Dv {
    let (m, r) = (c.digest(&w.m), c.digest(&w.r));
    let cov = w.cov.map(|v| c.word(v));
    for i in 0..2 {
        range(c, "join.cov.range", &cov[i], 32);
        let (mi, ri) = if i == 0 { (A::W(&m), A::W(&r)) } else { (tie("join.m", &m, &w.free), tie("join.r", &r, &w.free)) };
        let part = part_in(c, &cov[i], mi, ri).1;
        let node = sn_in(c, A::W(&part), A::N(&w.o[i]));
        equal(c, "join.child", &node, &kids[i]);
    }
    let both = base::and(c, &cov[0], &cov[1]);
    is_zero(c, "join.disjoint", &both);
    let union = cov[0].xor(&cov[1]).xor(&both);
    let part = part_in(c, &union, tie("join.out.m", &m, &w.free), tie("join.out.r", &r, &w.free)).1;
    let zero = zero_digest();
    sn_in(c, A::W(&part), tie("join.right", &zero, &w.free))
}

/// The joined variant: P and then Au in one step, with the root sn(d, au(y)).
pub fn joined(c: &mut Cx, vp: &value::Params, p: &Params, child: &Dv, w: &(value::Witness, Step)) -> Dv {
    let d = value::relation(c, vp, &w.0).digest;
    let y = au(c, p, Form::STANDARD, child, &w.1);
    let kind = [c.ck(5)];
    let a = hk_in(c, "st", &[A::W(&kind), A::W(&y)]).1;
    sn_in(c, A::W(&d), A::W(&a))
}

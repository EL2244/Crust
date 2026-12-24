//! The Signer gadget: counts one signature toward a quorum.
use base::{bit, hk_in, not, sel, val, Dg, A, Z};
use prover::circuit::*;
use values::gadget::*;
use values::signature::*;
use values::*;

#[derive(Clone, Copy, Debug)]
pub struct Params {
    pub suite: Suite,
    pub scheme: Scheme,
    pub alg: u64,
}

impl Params {
    pub fn new(scheme: Scheme) -> Params {
        Params { suite: Suite::Sealed, scheme, alg: ALG_AP }
    }
}

/// The witness of one Signer. Selectors are words, so that tests can feed other values than bits.
#[derive(Clone, Debug, Default)]
pub struct Seat {
    pub act: u64,
    pub new: u64,
    pub t: u64,
    pub kr: Dg,
    pub mask: Mask,
    pub idx: u64,
    pub path: [Dg; 4],
    pub kd: Dg,
    pub uw: Dg,
    /// the message on which the signature check runs
    pub msg: Dg,
    pub sig: Signature,
    /// read only where a tie is deleted
    pub free: Dg,
    /// test hook: the selector word and both children of the top node
    pub raw: Option<(u64, [Dg; 2])>,
}

impl Seat {
    pub fn idle(p: &Params) -> Seat {
        let (kd, sig) = p.scheme.filler().clone();
        Seat { kd, sig, msg: Z, ..Default::default() }
    }
    pub fn signed(pol: &Policy, idx: usize, new: bool, msg: &Dg, sig: &Signature) -> Seat {
        let (kd, uw) = pol.members[idx];
        let (kr, path) = (pol.tree.root(), pol.tree.path(idx));
        Seat { act: 1, new: new as u64, t: pol.t, kr, mask: pol.mask, idx: idx as u64, path, kd, uw, msg: *msg,
            sig: sig.clone(), free: Z, raw: None }
    }
}

#[derive(Clone, Default)]
pub struct State {
    pub need: Kv,
    pub last: Kv,
    pub ak: [Dv; 4],
}

impl State {
    pub fn value(&self) -> Tally {
        Tally { need: self.need.v(), last: self.last.v(), ak: std::array::from_fn(|i| val(&self.ak[i])) }
    }
    /// The fact OK of this state.
    pub fn fact(&self, c: &mut Cx, msg: &Dv) -> Dv {
        let head = [c.ck(8).xor(&self.need.scale(1 << 8)).xor(&self.last.scale(1 << 16))];
        hk_in(c, "st", &[A::W(&head), A::W(msg), A::W(&self.ak.concat())]).1
    }
}

/// The signature check, on a key digest and a message of its own: 330 hash calls.
pub fn check(c: &mut Cx, p: &Params, s: &Seat) -> (Dv, Dv) {
    let (kd, msg) = (c.digest(&s.kd), c.digest(&s.msg));
    p.scheme.check_in(c, &kd, &msg, &s.sig);
    (kd, msg)
}

/// The member's place: the bit act, the policy, its threshold and the index. 8 hash calls.
pub struct Place {
    pub act: Kv,
    pub pol: Dv,
    pub t: Kv,
    pub idx: Kv,
}

pub fn place(c: &mut Cx, p: &Params, s: &Seat, checked: &(Dv, Dv), msg: &Dv) -> Place {
    let act = bit(c, "signer.act", s.act);
    let alg = [c.ck(p.alg)];
    let (w, inner) = hk_in(c, "pol", &[tie("signer.alg", &alg, &s.free), A::N(&[s.t]), A::N(&s.kr)]);
    let pol = com_in(c, p.suite, "pol", "com.pol", &inner, A::N(&s.mask));
    range(c, "signer.t", &w[1], 4);
    let mut cur = hk_in(c, "pl", &[tie("signer.kd", &checked.0, &s.free), A::N(&s.uw)]).1;
    let mut idx = Kv::default();
    for l in 0..4 {
        let raw = s.raw.filter(|_| l == 3);
        let b = bit(c, "signer.idx", raw.map_or(s.idx >> l & 1, |x| x.0));
        idx.acc(&b.scale(1 << l));
        cur = node(c, PN[l], &cur, &b, &s.path[l], raw.map(|x| x.1));
    }
    equal_if(c, "signer.path", &act, &cur, &w[2..]);
    equal_if(c, "signer.msg", &act, &checked.1, msg);
    Place { act, pol, t: w[1].clone(), idx }
}

/// Steps 2 and 3 on need and last. Returns the bit that a new policy starts, and the new counters.
pub fn count(c: &mut Cx, s: &Seat, at: &Place, need: &Kv, last: &Kv, ak1: &Dv) -> (Kv, Kv, Kv) {
    let new = bit(c, "signer.new", s.new);
    let start = c.mulk(&at.act, &new);
    let keep = at.act.xor(&start);
    zero_if(c, "signer.need.zero", &start, need);
    equal_if(c, "signer.same", &keep, &at.pol, ak1);
    let need = c.selk(&start, need, &at.t);
    let go_on = not(c, &start);
    let last = c.mulk(&go_on, last);
    let one = c.ck(1);
    let none = less(c, &need, &one);
    zero_if(c, "signer.need.some", &at.act, &none);
    let behind = less(c, &at.idx, &last);
    zero_if(c, "signer.order", &at.act, &behind);
    let next = add(c, &at.idx, &one);
    (start, sub(c, &need, &at.act), c.selk(&at.act, &last, &next))
}

/// A Signer, given its signature check.
pub fn signer(c: &mut Cx, p: &Params, s: &Seat, checked: &(Dv, Dv), msg: &Dv, st: &State) -> State {
    let at = place(c, p, s, checked, msg);
    let (start, need, last) = count(c, s, &at, &st.need, &st.last, &st.ak[0]);
    let pushed = [&at.pol[..], &st.ak[..3].concat()].concat();
    let ak = sel(c, &start, &st.ak.concat(), &pushed);
    State { need, last, ak: std::array::from_fn(|i| dv(&ak[4 * i..])) }
}

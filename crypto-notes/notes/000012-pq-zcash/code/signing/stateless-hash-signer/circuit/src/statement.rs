//! The statement S of the tower design: clauses S1 to S3 in Appendix B of proof-tower-machine-checks.
use crate::{gadget::*, signer::*};
use base::{bit, chk};
use prover::{circuit::*, hash::Dg};

const PREFIX: u64 = 0x00687361682d7170; // "pq-hash"
const NETWORK: u64 = 1;
pub const DEPTH: usize = 4;
pub fn chain_id() -> Dg { tail(&first_block(&[PREFIX, 2, 0, NETWORK], &[0; 4]), &[0, 12, 25, 32, 2100000000000000, 0, 0, 0]) }
fn tag(t: u64) -> Dg { first_block(&[PREFIX, 0, t, NETWORK], &chain_id()) }
pub fn hash(t: u64, w: &[Dg]) -> Dg { tail(&tag(t), &w.concat()) }
fn hash_in(c: &mut Cx, t: u64, w: &[Vec<Word>]) -> (Vec<Kv>, Dv) { let k = c.cd(&tag(t)); tail_in(c, &k, &w.concat()) }

#[derive(Clone)]
pub struct Slot { pub vk: Dg, pub uw: Dg, pub seat: u64, pub path: Vec<Dg>, pub signature: Signature }
#[derive(Clone)]
pub struct Witness {
    pub tx: Dg, pub k: u64, pub before: Dg, pub gamma: Dg, pub blinds: [Dg; 4], pub rest: Dg,
    pub lo: u64, pub hi: u64, pub thr: u64, pub root: Dg, pub hv: Dg, pub slots: [Slot; 2],
}
pub fn message(tx: &Dg, lo: u64, hi: u64) -> Dg { hash(20, &[*tx, [lo, hi, 0, 0]]) }
/// The tree of seats over the given leaves, with 0 for an empty subtree: its root and the path of one seat.
pub fn seats(leaves: &[Dg], seat: usize) -> (Dg, Vec<Dg>) {
    let (mut level, mut path) = (leaves.to_vec(), vec![]);
    level.resize(1 << DEPTH, [0; 4]);
    for j in 0..DEPTH {
        path.push(level[seat >> j ^ 1]);
        level = level.chunks(2).map(|p| if p.concat() == [0; 8] { [0; 4] } else { hash(193, p) }).collect();
    }
    (level[0], path)
}
impl Witness {
    /// The public item, computed without the circuit.
    pub fn item(&self) -> Dg {
        let avk = hash(192, &[[self.thr, 1, 4, 0], self.root, self.hv]);
        let owners: Vec<Dg> = [self.gamma].into_iter().chain(self.blinds.iter().map(|b| hash(1, &[avk, *b]))).collect();
        hash(26, &[hash(16, &[hash(13, &owners), self.rest]), self.tx, [self.k, 0, 0, 0], self.before])
    }
}
pub fn statement(c: &mut Cx, layout: Layout, w: &Witness) {
    let (id, zeros) = (make_id(&chain_id()), |n| vec![Word::Const(0); n]);
    let (opened, avk) = hash_in(c, 192, &[vec![Word::New(w.thr), Word::Const(1), Word::Const(4), Word::Const(0)], new(&w.root), new(&w.hv)]);
    let (signed, msg) = hash_in(c, 20, &[new(&w.tx), new(&[w.lo, w.hi]), zeros(2)]);
    let mut owners = new(&w.gamma);
    for b in &w.blinds { owners.extend(wires(&hash_in(c, 1, &[wires(&avk), new(b)]).1)); }
    let rk = hash_in(c, 13, &[owners]).1;
    let descriptor = hash_in(c, 16, &[wires(&rk), new(&w.rest)]).1;
    let (public, item) = hash_in(c, 26, &[wires(&descriptor), wires(&signed[..4]), new(&[w.k]), zeros(3), new(&w.before)]);
    let (zero, one) = (Kv::default(), c.ck(1));
    chk(c, "range", |c| {
        let (below, inside) = (c.less(&public[8..9], &signed[4..5]), c.less(&public[8..9], &signed[5..6]));
        c.eqk(&below, &zero);
        c.eqk(&inside, &one);
    });
    let t = [0, 1].map(|i| c.bit(w.thr >> i & 1 == 1));
    chk(c, "threshold", |c| { c.eqk(&t[0].xor(&t[1].scale(2)), &opened[0]); c.enforce(t[0].f(), t[1].f(), zero.f()); });
    let mut seat = vec![];
    for s in &w.slots {
        let (leaf, mut x) = hash_in(c, 194, &[new(&s.vk), new(&s.uw)]);
        let mut number = zero.clone();
        for j in 0..DEPTH {
            let (b, k) = (bit(c, "seat bit", s.seat >> j & 1), c.cd(&tag(193)));
            number.acc_bit(&b, 1 << j);
            x = wide_node(c, &k, &x, &b, &s.path[j]);
        }
        chk(c, "root", |c| for i in 0..4 { c.eqk(&x[i], &opened[4 + i]); });
        verify_in(c, layout, &id, &std::array::from_fn(|i| leaf[i].clone()), &msg, &s.signature);
        seat.push(number);
    }
    chk(c, "seats rise", |c| { let rise = c.less(&seat[..1], &seat[1..]); c.enforce(t[1].f(), rise.xor(&one).f(), zero.f()); });
    c.publish(&item);
}

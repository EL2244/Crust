//! Witnesses for the statements of the circuits; the one for mg comes from the shared library. Variables are numbered
//! as in the Lean definition that each function names.
use crate::registry::*;
use inner::Read;
use tower::history::{History, Row};
use tower::net::Net as Ledger;
use tower::signer::{Scheme, Signature};
use tower::statement::{SPub, SWit, VPub, VWit};
use tower::word::{bits, num2, W, ZERO};
use trees::chain::Anchor;
use trees::net::{tag, Net};
use trees::witness::{self as shared, Book, Inner, Kid, Vars, Witness, MV_PICKS};

/// The tag under which null and sgx hash their outputs, so that no count is an item.
const PRIVATE_ITEM: u64 = 1024;

fn vars(v: tower::vars::Vars, moved: W) -> Vars {
    Vars { w: v.ws, n: v.ns, b: v.bs, moved }
}

/// A read of the ledger's history evidence, in the form that the history prover takes.
fn read(depth: usize, r: &Row) -> Read {
    let levels = 1 + r.bs[2 * depth + 5..3 * depth + 5].iter().filter(|idle| !**idle).count();
    let quad = |l: usize| std::array::from_fn(|j| r.ws[1 + 4 * l + j]);
    Read {
        epoch: r.ns[1],
        prev: r.ws[0],
        leaf: bits(r.bs[3..2 * depth + 5].iter().copied()),
        at: r.bs[1] as usize + 2 * r.bs[2] as usize,
        quads: (0..=levels).map(quad).collect(),
    }
}
/// The reads, by port. A run of reads ends at the read that names its port.
fn inner(ledger: &Ledger, hist: W, h: &History) -> Inner {
    let (d, mut reads, mut run) = (ledger.p.depth, vec![vec![]; h.ports.len()], vec![]);
    for r in &h.reads {
        run.push(read(d, r));
        if let Some(j) = r.bs[3 * d + 6..].iter().position(|b| *b) {
            reads[j] = std::mem::take(&mut run);
        }
    }
    let ports = std::array::from_fn(|j| (h.ports[j].bs[0], h.ports[j].ws[0], h.ports[j].ns[0]));
    Inner { service: false, hist, ports, words: vec![], reads }
}

/// `pay`: V (`cutQuad`) with its history proof.
pub fn pay(ledger: &Ledger, x: &VPub, w: &VWit) -> Witness {
    let out = x.item(ledger);
    let file = vars(tower::vars::Vars::of_v(x, w), out);
    Witness { inner: Some(inner(ledger, w.hist, &w.history)), ..Witness::new(PAY as usize, out, vec![("file", file)]) }
}

/// The variables of one signature check.
fn check(ledger: &Ledger, row: &Row, msg: &W, s: &Signature) -> Vec<u64> {
    Scheme::new(&ledger.chain_id).circuit_vars(&row.ws[0], msg, s).expect("a signature as the signer makes it")
}

/// `sig`: S (`sR`) with two rows of the quorum.
pub fn sig(ledger: &Ledger, x: &SPub, w: &SWit, signatures: &[Signature]) -> Witness {
    let (item, msg) = (x.item(ledger), ledger.msg(x.txid, w.lo, w.hi));
    let two = SWit { auth: w.auth[..3].to_vec(), ..w.clone() };
    let file = vars(tower::vars::Vars::of_s(x, &two), item);
    let sigs = two.auth[1..].iter().zip(signatures).map(|(r, s)| check(ledger, r, &msg, s)).collect();
    Witness { sigs, ..Witness::new(SIG as usize, ledger.item(item, ZERO), vec![("file", file)]) }
}

/// Signatures counted so far: how many are still needed, and the least seat that may sign next.
#[derive(Clone, Copy)]
pub struct Count {
    pub need: u64,
    pub next: u64,
    pub msg: W,
    pub avk: W,
}
impl Count {
    fn word(&self, net: &Net) -> W {
        net.h(tag::OK, &[num2(self.need, self.next), self.msg, self.avk])
    }
    /// The output of null or sgx.
    pub fn root(&self, net: &Net) -> W {
        net.h2(PRIVATE_ITEM, &self.word(net), &ZERO)
    }
}

/// `glueR` for null, sgx or sgt: checks the signatures of these rows, starting afresh or from the child's count.
/// `head` is the quorum's first row: the root of the keys, hv and the threshold.
fn glue(ledger: &Ledger, net: &Net, id: u64, from: Count, head: &Row, signed: &[(&Row, &Signature)]) -> (Witness, Count) {
    let (mut wit, mut v, mut c) = (Witness::new(id as usize, ZERO, vec![]), Vars::default(), from);
    if id != NULL {
        v.b(0, true);
        v.w(1, from.root(net));
        v.w(2, from.word(net));
        v.n(0, from.need);
        v.n(1, from.next);
    }
    v.b(2, id == NULL);
    v.n(2, head.ns[0]);
    for (i, x) in [c.msg, c.avk, head.ws[0], head.ws[1]].into_iter().enumerate() {
        v.w(4 + i, x);
    }
    for (i, (row, s)) in signed.iter().enumerate() {
        let (o, public) = (8 + i * (4 + ledger.p.d), net.h2(tag::ROW, &row.ws[0], &c.msg));
        for (j, x) in [row.ws[0], row.ws[1], c.msg, public].into_iter().enumerate() {
            v.w(o + j, x);
        }
        v.b(o, true);
        v.path(o + 4, &row.path);
        (c.need, c.next) = (c.need.wrapping_sub(1), bits(row.path.iter().map(|s| s.0)) + 1);
        wit.parts.push((format!("row{i}"), Vars { w: vec![row.ws[0], c.msg], moved: public, ..Default::default() }));
        wit.sigs.push(check(ledger, row, &c.msg, s));
    }
    wit.parts.push(("glue".into(), v));
    wit.out = c.root(net);
    (wit, c)
}
/// `null`: the first two signatures.
pub fn null(ledger: &Ledger, net: &Net, x: &SPub, w: &SWit, s: &[Signature]) -> (Witness, Count) {
    let fresh = Count { need: w.auth[0].ns[0], next: 0, msg: ledger.msg(x.txid, w.lo, w.hi), avk: w.avk };
    glue(ledger, net, NULL, fresh, &w.auth[0], &[(&w.auth[1], &s[0]), (&w.auth[2], &s[1])])
}
/// `sgx`: signature number i.
pub fn sgx(ledger: &Ledger, net: &Net, from: Count, w: &SWit, i: usize, s: &Signature) -> (Witness, Count) {
    glue(ledger, net, SGX, from, &w.auth[0], &[(&w.auth[1 + i], s)])
}
/// `sgt`: signature number i, which is the last, and S.
pub fn sgt(ledger: &Ledger, net: &Net, from: Count, x: &SPub, w: &SWit, i: usize, s: &Signature) -> Witness {
    let (mut wit, item) = (glue(ledger, net, SGT, from, &w.auth[0], &[(&w.auth[1 + i], s)]).0, x.item(ledger));
    wit.parts.push(("file".into(), vars(tower::vars::Vars::of_s(x, &SWit { auth: vec![], ..w.clone() }), item)));
    wit.out = ledger.item(item, ZERO);
    wit
}

/// What the output of `mv` is built on: what is left of the first chain, of the second, or nothing.
#[derive(Clone, Copy, PartialEq)]
pub enum Base {
    First,
    Second,
    Empty,
}
/// One step of `mv`: takes the last word off the first chain or off the second, and keeps it or drops it.
#[derive(Clone, Copy)]
pub struct Pop {
    pub first: bool,
    pub keep: bool,
}
/// A word to pick. If it is to be unwound, `words` lists the members of the chain that it ends.
#[derive(Clone, Copy)]
pub struct Picked<'a> {
    pub top: W,
    pub words: &'a [W],
}
/// L_0 to L_n.
pub fn prefixes(net: &Net, book: &mut Book, words: &[W]) -> Vec<W> {
    let mut p = vec![ZERO];
    words.iter().for_each(|x| p.push(book.ls(net, *p.last().unwrap(), *x)));
    p
}

/// `mv` (`mvR`): picks `first`, `second` and `singles` out of the child's tree, extends the second chain by the singles,
/// makes the pops, and hashes the kept words onto the base. None if a pick is too deep or the sizes are exceeded.
#[allow(clippy::too_many_arguments)]
pub fn mv(
    net: &Net,
    book: &mut Book,
    a: &Anchor,
    k: &Kid,
    first: Picked,
    second: Option<Picked>,
    singles: &[W],
    pops: &[Pop],
    base: Base,
) -> Option<(Witness, W)> {
    if singles.len() > MV_PICKS || pops.len() > MV_STEPS {
        return None;
    }
    let mut v = Vars::default();
    shared::anchor(&mut v, a);
    shared::kid(&mut v, 5, k);
    let (slots, registers, find) = (net.lg_e + 9, net.lg_e + 315, book.picks(k.y, 5));
    let optional = |x: Option<W>| (x.unwrap_or(k.y), x.is_some());
    let more = (0..MV_PICKS).map(|i| optional(singles.get(i).copied()));
    for (i, (x, on)) in [(first.top, true), optional(second.map(|s| s.top))].into_iter().chain(more).enumerate() {
        shared::slot(&mut v, slots + 17 * i, x, on, &find(&x)?);
    }
    // each chain as a stack of (what lies below, word), and its current end
    let longer = [second.map_or(&[][..], |s| s.words), singles].concat();
    let (pa, pb) = (prefixes(net, book, first.words), prefixes(net, book, &longer));
    let (mut ends, mut left) = ([first.top, pb[longer.len()]], [first.words.len(), longer.len()]);
    let mut popped = vec![];
    for (step, p) in pops.iter().enumerate() {
        let (o, side) = (registers + 6 * step, !p.first as usize);
        left[side] = left[side].checked_sub(1)?;
        let (below, x) = if p.first { (pa[left[0]], first.words[left[0]]) } else { (pb[left[1]], longer[left[1]]) };
        v.w(o, ends[0]);
        v.w(o + 1, ends[1]);
        v.w(o + 3, below);
        v.w(o + 4, x);
        [p.first, !p.first, p.keep].into_iter().enumerate().for_each(|(i, b)| v.b(o + i, b));
        ends[side] = below;
        popped.push(x);
    }
    let mut y = match base {
        Base::First => ends[0],
        Base::Second => ends[1],
        Base::Empty => ZERO,
    };
    v.b(0, base == Base::First);
    v.b(1, base == Base::Second);
    for step in pops.len()..=MV_STEPS {
        [ends[0], ends[1], y].into_iter().enumerate().for_each(|(i, x)| v.w(registers + 6 * step + i, x));
    }
    for step in (0..pops.len()).rev() {
        if pops[step].keep {
            v.w(registers + 6 * step + 5, y);
            y = book.ls(net, y, popped[step]);
        }
        v.w(registers + 6 * step + 2, y);
    }
    Some((Witness::new(MV as usize, net.item(&y, &a.word), vec![("app", v)]), y))
}

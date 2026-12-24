//! The aggregator of the tree (moraine-tree.md).
use super::common::*;
use super::inner::InnerProof;
use super::inner::check_one;
use crate::forms::common::inner_words;
use crate::forms::common::salt_of;
use crate::forms::pinned::pinned_tree;
use crate::forms::tree::CHILDREN;
use crate::forms::tree::CLASSES;
use crate::forms::tree::Class;
use crate::forms::tree::JOIN_CODE;
use crate::forms::tree::MOST_INDICES;
use crate::forms::tree::MOST_PROOFS;
use crate::forms::tree::MiddleProver;
pub use crate::forms::tree::ParamSet;
use crate::forms::tree::SUM_WORDS;
use crate::forms::tree::TUPLES;
use crate::forms::tree::TreeProver;
use crate::forms::tree::acc_words;
use crate::forms::tree::code_at;
use crate::forms::tree::depth_of;
use crate::forms::tree::put_acc;
use crate::forms::tree::rules::JOIN_MAX;
use crate::forms::tree::rules::MIDDLE_MASK;
use crate::forms::tree::rules::WRAP_LEVEL;
use crate::outer::field::ED;
use crate::outer::hash::SALT_WORDS;
use crate::outer::most_words::most_words;
use crate::outer::system::Format;
use crate::outer::system::Proof;
use aggregate_verify::Check;
use aggregate_verify::Header;
use aggregate_verify::Id;
use aggregate_verify::Message;
use aggregate_verify::Need;
use aggregate_verify::Refusal;
use aggregate_verify::Version;
use aggregate_verify::prover as read;
use aggregate_verify::tree::MAX_DEPTH;
use aggregate_verify::tree::Systems;
use aggregate_verify::tree::load_for;
use aggregate_verify::tree::verify;
use core::num::NonZeroU64;
use core::num::NonZeroUsize;

#[cfg(feature = "cheat")]
mod forge;

/// The words of a tuple after its bitmap: two counts and the digest.
const SUMS: usize = 2 + SUM_WORDS;
/// The first byte of a middle proof that sends both tuples.
const BOTH: u8 = 2;

/// The bytes of a middle proof.
pub fn middle_bytes(a: &MiddleProver, n: usize, pf: &Proof) -> Vec<u8> {
    let (payload, tuples) = (&pf.stmt[a.m().fmt.payload_at()..], [a.class.tuple(0), a.class.tuple(1)]);
    let both = payload[tuples[1].bitmap..tuples[1].proofs].iter().any(|&w| w != 0);
    let sent = &tuples[..1 + usize::from(both)];
    let mut b = vec![if both { BOTH } else { pf.ty as u8 }, pf.stmt[Format::LEVEL] as u8];
    sent.iter().for_each(|x| put_bitmap(&mut b, n, &payload[x.bitmap..]));
    sent.iter().for_each(|x| put_words(&mut b, &payload[x.proofs..][..SUMS]));
    put_words(&mut b, &acc_words(&a.m().fmt, &pf.stmt));
    put_words(&mut b, &pf.words);
    b
}
/// The bytes of an aggregate: system byte, depth, bitmap, accumulator and proof.
pub fn aggregate_bytes(
    top: &TreeProver,
    param_set: ParamSet,
    depth: u8,
    n: usize,
    pf: &Proof,
) -> Option<Vec<u8>> {
    let (form, kind, _) = top.at(param_set)?;
    let mut b = vec![form.byte(), depth];
    put_bitmap(&mut b, n, &pf.stmt[kind.fmt.payload_at()..]);
    put_words(&mut b, &acc_words(&kind.fmt, &pf.stmt));
    put_words(&mut b, &pf.words);
    Some(b)
}

/// How a join pairs the tuples of its children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// First with first.
    Straight,
    /// First with second.
    Crossed,
}

/// A middle proof that passed its check.
#[derive(Clone, Debug)]
pub struct MiddleProof {
    id: Id,
    message: Message,
    class: Class,
    at: usize,
    proof: Proof,
}
impl MiddleProof {
    fn payload(&self) -> &[u64] {
        &self.proof.stmt[self.at..]
    }
    fn bits(&self) -> [&[u64]; TUPLES] {
        [0, 1].map(|r| &self.payload()[self.class.tuple(r).bitmap..][..self.class.bitmap()])
    }
    /// The indices of its signers.
    pub fn indices(&self) -> impl Iterator<Item = u32> + use<> {
        let [x, y] = self.bits();
        let union: Vec<u64> = x.iter().zip(y).map(|(a, b)| a | b).collect();
        indices_in(&union, 0).collect::<Vec<_>>().into_iter()
    }
    /// The indices in each tuple.
    pub fn tuples(&self) -> [Vec<u32>; TUPLES] {
        self.bits().map(|b| indices_in(b, 0).collect())
    }
    /// The count of inner proofs in each tuple.
    pub fn inner_proofs(&self) -> [u64; TUPLES] {
        [0, 1].map(|r| self.payload()[self.class.tuple(r).proofs])
    }
    fn counts(&self) -> [u64; TUPLES] {
        [0, 1].map(|r| self.payload()[self.class.tuple(r).indices])
    }
    /// The level that its statement holds.
    pub fn level(&self) -> u8 {
        self.proof.level() as u8
    }
    /// The depth of an aggregate over it alone.
    pub fn depth(&self) -> u8 {
        depth_of(&[&self.proof])
    }
}

/// Checks, wraps and joins proofs, and proves aggregates. It holds no key and no signature.
pub struct Aggregator {
    header: Header,
    class: Class,
    middle: MiddleProver,
    tops: Vec<TreeProver>,
    loaded: Systems,
    inner_words: usize,
    middle_words: usize,
    threads: Threads,
}
fn class_of(c: &Header) -> Option<Class> {
    let class = Class { lc: read::lc(c).into(), ln: read::ln(c).into() };
    (read::version(c) == Version::Tree && CLASSES.contains(&class)).then_some(class)
}
impl Aggregator {
    /// An aggregator for the header.
    pub fn new(c: &Header, threads: NonZeroUsize) -> Result<Self, Fault> {
        let class = class_of(c).ok_or(Fault::System)?;
        let threads = Threads::new(threads)?;
        let build = || {
            let (systems, loaded) = rayon::join(|| pinned_tree(class), || load_for(c));
            let (a, tops) = systems.ok().filter(|_| loaded.serves(c)).ok_or(Fault::System)?;
            let middle_words = ED * (a.sys.st.vars() + 1) + most_words(&a.sys.st, a.m());
            Ok((inner_words(&a.base.sys), middle_words, a, tops, loaded))
        };
        let (inner_words, middle_words, middle, tops, loaded) =
            threads.call(|| Fault::Panic, |pool| pool.install(build))?;
        Ok(Self { header: c.clone(), class, middle, tops, loaded, inner_words, middle_words, threads })
    }
    /// CheckInner.
    pub fn check_inner(&self, m: &Message, bytes: &[u8]) -> Result<InnerProof, Refusal> {
        check_one(&self.threads, &self.header, &self.middle.base.sys, self.inner_words, m.into(), bytes)
    }
    /// CheckMiddle. It takes any depth: anyone can raise a middle proof by joins, so the caller compares
    /// [MiddleProof::depth] with the cap of its verifiers, less the joins that are still to come, its own among
    /// them, before it joins or aggregates.
    pub fn check_middle(&self, m: &Message, bytes: &[u8]) -> Result<MiddleProof, Refusal> {
        let check_one = || self.middle_in(m, bytes);
        self.threads.call(|| refused(Check::MiddleProof), |pool| pool.install(check_one))
    }
    fn middle_in(&self, m: &Message, bytes: &[u8]) -> Result<MiddleProof, Refusal> {
        let (c, class) = (&self.header, self.class);
        let n = read::indices(c) as usize;
        let sent = if bytes.first() == Some(&BOTH) { TUPLES } else { 1 };
        if bytes.len() != 2 + sent * n.div_ceil(8) + 8 * (sent * SUMS + self.middle_words) {
            return Err(Refusal::Length);
        }
        let (first, level) = (bytes[0], u64::from(bytes[1]));
        let (maps, rest) = bytes[2..].split_at(sent * n.div_ceil(8));
        let read = |map| bitmap(map, n, class.bitmap());
        let bits = maps.chunks(n.div_ceil(8)).map(read).collect::<Result<Vec<_>, _>>()?;
        let a = &self.middle;
        let rest = words(rest);
        let (sums, rest) = rest.split_at(sent * SUMS);
        let code = code_at(level);
        let named = usize::from(first) == code || first == BOTH && code == JOIN_CODE;
        let possible = |(bits, sums): (&Vec<u64>, &[u64])| {
            let weight: u64 = bits.iter().map(|w| u64::from(w.count_ones())).sum();
            (1..=MOST_PROOFS).contains(&sums[0]) && sums[1] == weight && weight <= MOST_INDICES
        };
        if level & MIDDLE_MASK != WRAP_LEVEL || !named || !bits.iter().zip(sums.chunks(SUMS)).all(possible) {
            return Err(refused(Check::MiddleProof));
        }
        let f = &a.m().fmt;
        let (acc, proof) = rest.split_at(ED * (f.acc_vars + 1));
        let mut stmt = vec![0; f.payload_at() + f.payload];
        (stmt[0], stmt[Format::LEVEL]) = (1, level);
        stmt[Format::KEY..Format::ROOT].copy_from_slice(&a.sys.key);
        stmt[Format::ROOT..Format::MSG].copy_from_slice(read::root(c));
        stmt[Format::MSG..][..SALT_WORDS].copy_from_slice(&salt_of(&read::sigma(c)));
        put_acc(f, &mut stmt, acc);
        let payload = &mut stmt[f.payload_at()..];
        payload[class.bitmap()..class.proofs()].copy_from_slice(read::words_of(m));
        for (r, (bits, sums)) in bits.iter().zip(sums.chunks(SUMS)).enumerate() {
            payload[class.tuple(r).bitmap..][..bits.len()].copy_from_slice(bits);
            payload[class.tuple(r).proofs..][..SUMS].copy_from_slice(sums);
        }
        let proof = Proof { ty: code, stmt, words: proof.to_vec() };
        a.check(&proof).map_err(|_| refused(Check::MiddleProof))?;
        Ok(MiddleProof { id: c.id(), message: m.clone(), class, at: f.payload_at(), proof })
    }

    /// The bytes of a proof, once they pass CheckMiddle.
    fn prove_middle(
        &self,
        m: &Message,
        prove: impl Fn(&MiddleProver, u64) -> Result<Proof, &'static str> + Sync,
    ) -> Result<Vec<u8>, ProveError> {
        let a = &self.middle;
        let attempt = |counter| {
            let pf = prove(a, counter).map_err(|_| Fault::Prover)?;
            let b = middle_bytes(a, read::indices(&self.header) as usize, &pf);
            self.middle_in(m, &b).map_err(|_| Fault::Refused)?;
            Ok(b)
        };
        self.threads.call(|| ProveError::Fault(Fault::Panic), |pool| pool.install(|| attempts(attempt)))
    }
    /// Wrap: a middle proof over one inner proof.
    pub fn wrap(&self, inner: &InnerProof) -> Result<Vec<u8>, ProveError> {
        if *inner.id() != self.header.id() {
            return Err(ProveError::Mismatch);
        }
        let salt = salt_of(&read::sigma(&self.header));
        self.prove_middle(inner.message(), |a, counter| a.wrap(&salt, inner.witness(), counter))
    }
    /// Join: a middle proof over two.
    pub fn join(&self, x: &MiddleProof, y: &MiddleProof, order: Order) -> Result<Vec<u8>, ProveError> {
        self.same(&[x, y])?;
        let swap = order == Order::Crossed;
        let other = |r: usize| r ^ usize::from(swap);
        let share = |r: usize| x.bits()[r].iter().zip(y.bits()[other(r)]).any(|(a, b)| a & b != 0);
        if (0..TUPLES).any(share) {
            return Err(ProveError::Overlap);
        }
        let over = |a: [u64; TUPLES], b: [u64; TUPLES], most| (0..TUPLES).any(|r| a[r] + b[other(r)] > most);
        if over(x.inner_proofs(), y.inner_proofs(), MOST_PROOFS) || over(x.counts(), y.counts(), MOST_INDICES)
        {
            return Err(ProveError::TooMany);
        }
        if [x, y].iter().any(|l| l.proof.level() == JOIN_MAX) {
            return Err(ProveError::TooDeep);
        }
        self.prove_middle(&x.message, |a, counter| a.join([&x.proof, &y.proof], swap, counter))
    }
    fn same(&self, middles: &[&MiddleProof]) -> Result<(), ProveError> {
        let first = middles.first().ok_or(ProveError::Empty)?;
        if middles.iter().any(|l| l.id != self.header.id() || l.message != first.message) {
            return Err(ProveError::Mismatch);
        }
        Ok(())
    }
    /// Aggregate, over one to four middle proofs. The depth of the result is the greatest depth among them.
    pub fn aggregate(&self, middles: &[&MiddleProof], param_set: ParamSet) -> Result<Vec<u8>, ProveError> {
        self.same(middles)?;
        let mut kids: Vec<&Proof> = middles.iter().map(|l| &l.proof).collect();
        let depth = depth_of(&kids);
        if middles.len() > CHILDREN[CHILDREN.len() - 1] {
            return Err(ProveError::TooMany);
        }
        let top =
            self.tops.iter().find(|t| t.form.k >= middles.len()).ok_or(ProveError::Fault(Fault::System))?;
        kids.resize(top.form.k, kids[middles.len() - 1]);
        let c = &self.header;
        let attempt = |counter| {
            let pf = top
                .prove(&self.middle, param_set, depth, &kids, read::id_words(c), counter)
                .map_err(|_| Fault::Prover)?;
            let b = aggregate_bytes(top, param_set, depth, read::indices(c) as usize, &pf)
                .ok_or(Fault::System)?;
            verify(&self.loaded, c, &middles[0].message, &b, Need::AtLeast(NonZeroU64::MIN), MAX_DEPTH)
                .map_err(|_| Fault::Refused)?;
            Ok(b)
        };
        self.threads.call(|| ProveError::Fault(Fault::Panic), |pool| pool.install(|| attempts(attempt)))
    }
}

#[cfg(test)]
mod tests {
    use super::super::inner::Prover;
    use super::super::inner::cheats::{Pool, mu, pair, signed};
    use super::*;
    use aggregate_verify::{PublicKey, Salt, tree};

    /// A wrap that is true for its own statement leaves only if a receiver builds this statement from the bytes.
    #[test]
    fn a_middle_proof_leaves_as_a_receiver_reads_it() {
        let ((pk, key), threads) = (pair(1), std::thread::available_parallelism().unwrap());
        let keys = tree::register(&[(PublicKey::new(&pk), NonZeroU64::MIN)], Salt::Hashed, &Pool).unwrap();
        let [m, other] = [b"yes", b"not"].map(|x| Message::new(b"c", x).unwrap());
        let vote = tree::check_signature(&keys, &m, 0, &signed(&key, &mu(&pk, &m))).unwrap();
        let inner = Prover::new(&keys, threads).unwrap().prove_inner(&[vote]).unwrap();
        let a = Aggregator::new(keys.header(), threads).unwrap();
        let (inner, salt) = (a.check_inner(&m, &inner).unwrap(), salt_of(&read::sigma(keys.header())));
        let wrap = |_: &_| a.middle.wrap(&salt, inner.witness(), 0);
        let pf = a.threads.call(|| "panic", wrap).unwrap();
        let sent = |m| a.prove_middle(m, |_, _| Ok(pf.clone()));
        assert!(a.middle.check(&pf).is_ok() && a.check_middle(&m, &sent(&m).unwrap()).is_ok());
        assert_eq!(sent(&other), Err(ProveError::Fault(Fault::Refused)))
    }
}

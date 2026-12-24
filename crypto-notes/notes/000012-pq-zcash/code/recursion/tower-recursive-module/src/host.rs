//! The sequences of steps that pay, lift, merge, unmerge and seal.
use crate::registry::*;
use crate::witness::{self as wt, Base, Count, Picked, Pop};
use std::collections::HashMap;
use std::rc::Rc;
use tower::archive::Archive;
use tower::bundle::Body;
use tower::net::Net as Ledger;
use tower::signer::Signature;
use tower::statement::{SPub, SWit};
use tower::wallet::Version;
use tower::word::{cmp, WordSet, W, ZERO};
use trees::chain::Anchor;
use trees::net::{tag, Net};
pub use trees::stamp::Prover;
use trees::witness::{self as shared, Book, Kid, Witness, MV_PICKS};

/// A bundle as the validator sees it: its txid, and the words D_0, f_0, D_1, ...
#[derive(Clone, PartialEq)]
pub struct Bundle {
    pub txid: W,
    pub words: Vec<W>,
}
impl Bundle {
    pub fn of(ledger: &Ledger, b: &Body) -> Bundle {
        let txid = b.head.txid(ledger);
        let group = |j| [b.v_pub(ledger, ZERO, j).digest(ledger), b.head.s_pub(txid, j).item(ledger)];
        Bundle { txid, words: (0..b.head.descriptors.len()).flat_map(group).collect() }
    }
}

/// The root that a validator demands of a proof for these bundles, if the list is well formed (Lean's `form` and `tree1`).
pub fn root(net: &Net, bundles: &[Bundle], anchor: &W) -> Option<W> {
    let mut seen = WordSet::from_iter([ZERO]);
    let distinct = bundles.iter().flat_map(|b| &b.words).all(|w| seen.insert(*w));
    let even = bundles.iter().all(|b| !b.words.is_empty() && b.words.len() % 2 == 0);
    (distinct && even && *anchor != ZERO && (1..=4095).contains(&bundles.len())).then(|| {
        let tree = |b: &Bundle| {
            let mut l = b.words.clone();
            while l.len() > 1 {
                l = l.chunks(2).map(|p| if let [x, y] = p { net.h2(tag::SN, x, y) } else { p[0] }).collect();
            }
            l[0]
        };
        let chain = || bundles.iter().fold(ZERO, |y, b| net.h2(tag::LS, &y, &tree(b)));
        net.item(&if let [b] = bundles { tree(b) } else { chain() }, anchor)
    })
}

/// A proof with the opening of its root. The anchor is given by the length of the chain; None stands for the anchor 0.
pub struct Node<O> {
    pub id: u64,
    pub y: W,
    pub anchor: Option<u64>,
    pub object: Rc<O>,
}
impl<O> Clone for Node<O> {
    fn clone(&self) -> Self {
        Node { object: self.object.clone(), ..*self }
    }
}
/// Bundles in the order of their txids, under one proof.
pub struct Stamp<O> {
    pub bundles: Vec<Bundle>,
    pub node: Node<O>,
}
impl<O> Clone for Stamp<O> {
    fn clone(&self) -> Self {
        Stamp { bundles: self.bundles.clone(), node: self.node.clone() }
    }
}
/// A proof whose word ends the chain of these words, or (`bare`) is the one word itself.
struct List<O> {
    node: Node<O>,
    words: Vec<W>,
    bare: bool,
}
impl<O> List<O> {
    fn picked(&self) -> Picked<'_> {
        Picked { top: self.node.y, words: &self.words }
    }
}

/// Unwinds two lists towards the target for up to MV_STEPS steps. Words that the rest of the target lacks are dropped
/// first. Returns the pops and, if they suffice, the base. None if the lists do not hold the target in its order.
fn schedule(a: &[W], b: &[W], target: &[W]) -> Option<(Vec<Pop>, Option<Base>)> {
    let place: HashMap<&W, usize> = target.iter().zip(0..).collect();
    let common = |l: &[W]| l.iter().zip(target).take_while(|(x, y)| x == y).count();
    let (common_a, common_b) = (common(a), common(b));
    let (mut i, mut j, mut t, mut pops) = (a.len(), b.len(), target.len(), vec![]);
    loop {
        let base = match t {
            0 => Some(Base::Empty),
            _ if i == t && t <= common_a => Some(Base::First),
            _ if j == t && t <= common_b => Some(Base::Second),
            _ => None,
        };
        if base.is_some() || pops.len() == MV_STEPS {
            return Some((pops, base));
        }
        let spare = |l: &[W]| l.last().is_some_and(|x| place.get(x).is_none_or(|p| *p >= t));
        let next = |l: &[W]| l.last() == Some(&target[t - 1]);
        let (first, keep) = match (&a[..i], &b[..j]) {
            (x, _) if spare(x) => (true, false),
            (_, y) if spare(y) => (false, false),
            (x, _) if next(x) => (true, true),
            (_, y) if next(y) => (false, true),
            _ => return None,
        };
        (i, j, t) = (i - first as usize, j - !first as usize, t - keep as usize);
        pops.push(Pop { first, keep });
    }
}

/// A wallet's host, a merger or a block prover.
pub struct Host<'a, P: Prover> {
    pub ledger: &'a Ledger,
    pub net: &'a Net,
    pub chain: &'a Archive,
    pub prover: P,
    book: Book,
    /// The ids of the steps made so far.
    pub steps: Vec<u64>,
}
type N<P> = Node<<P as Prover>::Object>;
type S<P> = Stamp<<P as Prover>::Object>;
type L<P> = List<<P as Prover>::Object>;

impl<'a, P: Prover> Host<'a, P> {
    pub fn new(ledger: &'a Ledger, net: &'a Net, chain: &'a Archive, prover: P) -> Self {
        Host { ledger, net, chain, prover, book: Book::default(), steps: vec![] }
    }
    pub fn step(&mut self, kids: &[&N<P>], wit: &Witness, y: W, anchor: Option<u64>) -> N<P> {
        self.steps.push(wit.id as u64);
        let objects: Vec<&P::Object> = kids.iter().map(|n| &*n.object).collect();
        Node { id: wit.id as u64, y, anchor, object: Rc::new(self.prover.step(&objects, wit)) }
    }
    pub fn anchor(&self, len: u64) -> Option<Anchor> {
        let a = self.chain.anchor(len)?;
        Some(Anchor { word: a.word, e: self.ledger.ep(len), rt: a.rt, hist: a.hist, span: a.span })
    }
    /// A child under the anchor of length a.
    fn kid(&self, n: &N<P>, a: u64) -> Option<Kid> {
        let Some(low) = n.anchor else { return Some(Kid { y: n.y, anchor: ZERO, lift: None }) };
        let lift = if low == a { None } else { Some(self.chain.lift(self.ledger, low, a)?.path) };
        Some(Kid { y: n.y, anchor: self.chain.anchor(low)?.word, lift })
    }
    /// `mg`: the join of two proofs, or with one proof the same word again.
    fn mg(&mut self, a: u64, l: &N<P>, r: Option<&N<P>>) -> Option<N<P>> {
        let (kl, kr) = (self.kid(l, a)?, self.kid(r.unwrap_or(l), a)?);
        let anchor = self.anchor(a)?;
        let (wit, y) = shared::mg(self.net, &mut self.book, &anchor, [&kl, &kr], r.is_some());
        Some(self.step(&[l, r.unwrap_or(l)], &wit, y, Some(a)))
    }
    /// The tree over the proofs' words.
    fn join(&mut self, a: u64, mut l: Vec<N<P>>) -> Option<N<P>> {
        while l.len() > 1 {
            let pair = |p: &[N<P>]| if p.len() == 2 { self.mg(a, &p[0], Some(&p[1])) } else { Some(p[0].clone()) };
            l = l.chunks(2).map(pair).collect::<Option<_>>()?;
        }
        l.pop()
    }
    #[allow(clippy::too_many_arguments)]
    fn mv(
        &mut self,
        a: u64,
        n: &N<P>,
        x: Option<Picked>,
        y: Option<Picked>,
        more: &[W],
        pops: &[Pop],
        base: Base,
    ) -> Option<N<P>> {
        let (first, anchor, kid) = (x.unwrap_or(Picked { top: n.y, words: &[] }), self.anchor(a)?, self.kid(n, a)?);
        let (wit, out) = wt::mv(self.net, &mut self.book, &anchor, &kid, first, y, more, pops, base)?;
        Some(self.step(&[n], &wit, out, Some(a)))
    }

    /// Before approval: `pay` for each group.
    pub fn prove_value(&mut self, v: &Version) -> Vec<N<P>> {
        let ledger = self.ledger;
        let group = |(j, w): (usize, &(_, _))| {
            let x = v.body.v_pub(ledger, v.anchor.word, j);
            self.step(&[], &wt::pay(ledger, &x, &w.0), x.digest(ledger), Some(v.anchor.len))
        };
        v.witnesses.iter().enumerate().map(group).collect()
    }
    /// All signatures but the last, for a quorum of more than two.
    fn count(&mut self, x: &SPub, w: &SWit, signatures: &[Signature]) -> (N<P>, Count) {
        let (wit, mut count) = wt::null(self.ledger, self.net, x, w, signatures);
        let mut n = self.step(&[], &wit, ZERO, None);
        for i in 2..w.auth[0].ns[0] as usize - 1 {
            let (wit, next) = wt::sgx(self.ledger, self.net, count, w, i, &signatures[i]);
            (n, count) = (self.step(&[&n], &wit, ZERO, None), next);
        }
        (n, count)
    }
    /// After approval: S for each group, and the tree over all statements. `signatures` follow the quorum's rows. The
    /// groups are signed in one message, so they share one count.
    pub fn release(&mut self, v: &Version, value: Vec<N<P>>, signatures: &[Signature]) -> Option<S<P>> {
        let (ledger, txid, mut counted, mut leaves) = (self.ledger, v.body.head.txid(self.ledger), None, vec![]);
        for (j, n) in value.into_iter().enumerate() {
            let (x, w) = (v.body.head.s_pub(txid, j), &v.witnesses[j].1);
            let last = w.auth[0].ns[0] as usize - 1;
            let signed = if last < 2 {
                self.step(&[], &wt::sig(ledger, &x, w, signatures), x.item(ledger), None)
            } else {
                let (child, count) = counted.get_or_insert_with(|| self.count(&x, w, signatures)).clone();
                self.step(&[&child], &wt::sgt(ledger, self.net, count, &x, w, last, &signatures[last]), x.item(ledger), None)
            };
            leaves.extend([n, signed]);
        }
        Some(Stamp { bundles: vec![Bundle::of(ledger, &v.body)], node: self.join(v.anchor.len, leaves)? })
    }

    fn words(&mut self, bundles: &[Bundle]) -> Vec<W> {
        bundles.iter().map(|b| self.book.join(self.net, &b.words)).collect()
    }
    fn list(&mut self, s: &S<P>) -> L<P> {
        let words = self.words(&s.bundles);
        wt::prefixes(self.net, &mut self.book, &words);
        List { node: s.node.clone(), bare: words.len() == 1, words }
    }
    /// One `mv` on a list, or on the join of two.
    fn unwind(&mut self, a: u64, x: &L<P>, y: Option<&L<P>>, pops: &[Pop], base: Base) -> Option<N<P>> {
        let Some(y) = y else { return self.mv(a, &x.node, Some(x.picked()), None, &[], pops, base) };
        let both = self.mg(a, &x.node, Some(&y.node))?;
        let (second, more) = if y.bare { (None, &y.words[..]) } else { (Some(y.picked()), &[][..]) };
        self.mv(a, &both, Some(x.picked()), second, more, pops, base)
    }
    /// The list without its last n words.
    fn shorten(&mut self, a: u64, x: &L<P>, n: usize) -> Option<L<P>> {
        let node = if n == 0 {
            x.node.clone()
        } else {
            self.unwind(a, x, None, &vec![Pop { first: true, keep: false }; n], Base::First)?
        };
        Some(List { node, words: x.words[..x.words.len() - n].to_vec(), bare: x.bare })
    }
    /// The chain of `target`, from the chain x and a chain or bare word y. If one `mv` cannot unwind far enough, the lists
    /// are shortened by the words that it reaches, and those that it keeps go back on top of the result for the rest.
    fn rearrange(&mut self, a: u64, x: &L<P>, y: Option<&L<P>>, target: &[W]) -> Option<L<P>> {
        let (pops, base) = schedule(&x.words, y.map_or(&[], |y| &y.words), target)?;
        let (from_x, kept) = (pops.iter().filter(|p| p.first).count(), pops.iter().filter(|p| p.keep).count());
        let from_y = pops.len() - from_x;
        let list = |node, words: &[W]| List { node, words: words.to_vec(), bare: false };
        if let Some(base) = base {
            return Some(list(self.unwind(a, x, y.filter(|_| from_y > 0 || base == Base::Second), &pops, base)?, target));
        }
        let (low, high) = target.split_at(target.len() - kept);
        let short_y = match y.filter(|y| from_y < y.words.len()) {
            Some(y) => Some(self.shorten(a, y, from_y)?),
            None => None,
        };
        let bottom = match short_y {
            Some(y) if from_x == x.words.len() && y.bare => list(self.mv(a, &y.node, None, None, low, &[], Base::Second)?, low),
            Some(y) if from_x == x.words.len() => self.rearrange(a, &y, None, low)?,
            y => {
                let x = self.shorten(a, x, from_x)?;
                self.rearrange(a, &x, y.as_ref(), low)?
            }
        };
        let again: Vec<Pop> = pops.iter().map(|p| Pop { first: true, ..*p }).collect();
        let node = match y {
            _ if kept == 0 => return Some(bottom),
            Some(y) if from_x == 0 => self.unwind(a, y, Some(&bottom), &again, Base::Second)?,
            Some(y) if from_y > 0 => {
                // the kept words come from both lists, and are first made a chain of their own
                let top = list(self.unwind(a, x, Some(y), &pops, Base::Empty)?, high);
                self.unwind(a, &top, Some(&bottom), &vec![Pop { first: true, keep: true }; kept], Base::Second)?
            }
            _ => self.unwind(a, x, Some(&bottom), &again, Base::Second)?,
        };
        Some(list(node, target))
    }
    /// A proof for the one word y, out of a list that holds it. It must come from `mg`.
    fn single(&mut self, a: u64, x: &L<P>, y: W) -> Option<N<P>> {
        if x.bare {
            return self.mg(a, &x.node, None);
        }
        let pick = Some(Picked { top: y, words: &[] });
        let picked = match self.mv(a, &x.node, pick, None, &[], &[], Base::First) {
            Some(n) => n,
            None => {
                // shorten the list until y is among its last five words
                let mut x = List { node: x.node.clone(), words: x.words.clone(), bare: false };
                let place = x.words.iter().position(|w| *w == y)?;
                while x.words.len() > place + 5 {
                    x = self.shorten(a, &x, (x.words.len() - place - 1).min(MV_STEPS))?;
                }
                self.mv(a, &x.node, pick, None, &[], &[], Base::First)?
            }
        };
        self.mg(a, &picked, None)
    }

    /// The bundles of one or two stamps that `keep` selects, each once, under the anchor a. This lifts, rerandomizes,
    /// merges and unmerges.
    pub fn merge(&mut self, a: u64, s: &S<P>, t: Option<&S<P>>, keep: impl Fn(&Bundle) -> bool) -> Option<S<P>> {
        let mut bundles: Vec<Bundle> =
            s.bundles.iter().chain(t.iter().flat_map(|t| &t.bundles)).filter(|b| keep(b)).cloned().collect();
        bundles.sort_by(|x, y| cmp(&x.txid, &y.txid));
        bundles.dedup();
        let target = self.words(&bundles);
        let (x, y) = (self.list(s), t.map(|t| self.list(t)));
        let (x, y) = match y {
            Some(y) if y.words.len() > x.words.len() => (y, Some(x)),
            y => (x, y),
        };
        let node = match (&target[..], &y) {
            ([], _) => return None,
            ([w], Some(y)) if y.words.contains(w) => self.single(a, y, *w)?,
            ([w], _) => self.single(a, &x, *w)?,
            (_, Some(y)) if x.bare => {
                let both = self.mg(a, &x.node, Some(&y.node))?;
                self.mv(a, &both, None, None, &target, &[], Base::Second)?
            }
            _ => self.rearrange(a, &x, y.as_ref(), &target)?.node,
        };
        Some(Stamp { bundles, node })
    }
    /// Merges stamps of one bundle each: sixteen are joined in a tree, and one `mv` appends them to the chain so far.
    pub fn gather(&mut self, a: u64, stamps: &[S<P>]) -> Option<S<P>> {
        let mut sorted: Vec<&S<P>> = stamps.iter().collect();
        sorted.sort_by(|x, y| cmp(&x.bundles[0].txid, &y.bundles[0].txid));
        let bundles: Vec<Bundle> = sorted.iter().map(|s| s.bundles[0].clone()).collect();
        let words = self.words(&bundles);
        let mut chain: Option<N<P>> = None;
        for (i, c) in sorted.chunks(MV_PICKS).enumerate() {
            let (before, more) = words[..i * MV_PICKS + c.len()].split_at(i * MV_PICKS);
            let tree = self.join(a, c.iter().map(|s| s.node.clone()).collect())?;
            chain = Some(match chain {
                None => self.mv(a, &tree, None, None, more, &[], Base::Second)?,
                Some(n) => {
                    let both = self.mg(a, &n, Some(&tree))?;
                    self.mv(a, &both, None, Some(Picked { top: n.y, words: before }), more, &[], Base::Second)?
                }
            });
        }
        (stamps.len() > 1).then_some(Stamp { bundles, node: chain? })
    }
    /// The block proof for a stamp that this host has just made or rerandomized.
    pub fn seal(&mut self, s: &S<P>) -> Option<S<P>> {
        let wit = Witness::new(SEAL as usize, self.net.item(&s.node.y, &self.anchor(s.node.anchor?)?.word), vec![]);
        Some(Stamp { bundles: s.bundles.clone(), node: self.step(&[&s.node], &wit, s.node.y, s.node.anchor) })
    }
}

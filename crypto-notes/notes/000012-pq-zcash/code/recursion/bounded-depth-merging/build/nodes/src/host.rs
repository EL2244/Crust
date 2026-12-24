//! First releases, moves and closes, by the constructions in the proofs of Lemmas 3 to 5, and Check.
use crate::{
    base::need,
    witness::{GROUPS, *},
    *,
};
use ledger::{
    bundle::*,
    chain::*,
    keys::*,
    net::*,
    witness::{self as wt, Auth, Book, Check, Count, Kid, Witness},
    W,
};
use rayon::prelude::*;
use std::sync::Mutex;
/// A bundle in a list: its place in the order of transaction ids, its word and its width.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Entry {
    pub txid: W,
    pub word: W,
    pub width: u64,
}
impl Entry {
    pub fn new(net: &Net, b: &Body) -> Entry {
        Entry {
            txid: b.head.txid(net),
            word: Book::default().join(net, &b.words(net)),
            width: (b.head.cells.len().next_power_of_two() as u64 / 4).max(1),
        }
    }
}
/// An object with the opening of its root, and the list that it proves if it is a finish, gather, walk or seal.
#[derive(Clone)]
pub struct Node {
    pub o: Obj,
    pub y: W,
    pub anchor: W,
    pub list: Vec<Entry>,
}
/// A step before it is proved.
pub struct Job {
    pub name: &'static str,
    pub rank: u64,
    pub kids: Vec<Obj>,
    pub wit: Wit,
    pub y: W,
    pub anchor: W,
    pub list: Vec<Entry>,
}
fn lg(x: u64) -> u64 {
    x.next_power_of_two().trailing_zeros() as u64
}
fn ws(l: &[Entry]) -> Vec<W> {
    l.iter().map(|e| e.word).collect()
}
/// the circuit and rank of a list's stamp
pub fn canonical(l: &[Entry]) -> Option<(&'static str, u64)> {
    let mu = (l.iter().filter(|e| e.width == 1).count() as u64).div_ceil(4)
        + l.iter().filter(|e| e.width > 1).map(|e| e.width).sum::<u64>();
    match l.len() {
        0 | 3601.. => None,
        1 => Some(("finish", 5 + lg(l[0].width))),
        n => {
            let r = if n > OPENED { 16 } else { 6 + lg(mu).min(10) };
            Some((if r == 6 { "gather" } else { "walk" }, r))
        }
    }
}
pub fn union(s: &[&Node], keep: &dyn Fn(&Entry) -> bool) -> Vec<Entry> {
    let mut l: Vec<Entry> = s.iter().flat_map(|n| &n.list).filter(|e| keep(e)).copied().collect();
    l.sort_by(|x, y| ledger::cmp(&x.txid, &y.txid));
    l.dedup();
    l
}
pub struct Host<'a> {
    pub net: &'a Net,
    pub reg: &'a Registry,
    pub chain: &'a Chain,
    book: Mutex<Book>,
    /// a key and a signature for a check that is switched off
    idle: (Policy, Approval),
    pub steps: Mutex<Vec<&'static str>>,
    /// independent steps at once
    pub parallel: bool,
}
impl<'a> Host<'a> {
    pub fn new(net: &'a Net, reg: &'a Registry, chain: &'a Chain) -> Host<'a> {
        let k = HostKey::new(net, &Z);
        let s = k.sign(Z);
        Host {
            net,
            reg,
            chain,
            book: Default::default(),
            idle: (k.account.policy.clone(), s),
            steps: Default::default(),
            parallel: false,
        }
    }
    pub fn prove(&self, j: Job, o: &Opt) -> Option<Node> {
        self.steps.lock().unwrap().push(j.name);
        Some(Node {
            o: self.reg.step(j.name, j.rank, &j.kids.iter().collect::<Vec<_>>(), &j.wit, o).ok()?,
            y: j.y,
            anchor: j.anchor,
            list: j.list,
        })
    }
    pub fn go(&self, j: Job) -> Option<Node> {
        self.prove(j, &Opt { fresh: os(), ..Default::default() })
    }
    fn each<T: Sync>(&self, v: &[T], f: impl Fn(&T) -> Option<Node> + Sync + Send) -> Option<Vec<Node>> {
        if self.parallel {
            v.par_iter().map(f).collect()
        } else {
            v.iter().map(f).collect()
        }
    }
    fn kid(&self, n: &Node, a: &Anchor) -> Option<Kid> {
        let c = self.chain;
        Some(Kid {
            y: n.y,
            anchor: n.anchor,
            lift: if n.anchor == a.word || n.anchor == Z {
                None
            } else {
                Some(c.lift(self.net, c.height_of(&n.anchor)?, c.height_of(&a.word)?)?)
            },
        })
    }
    fn job(&self, name: &'static str, rank: u64, kids: &[&Node], (w, y): (Witness, W), a: W, list: Vec<Entry>) -> Job {
        Job { name, rank, kids: kids.iter().map(|k| k.o.clone()).collect(), wit: Wit { w, history: None }, y, anchor: a, list }
    }
    pub fn pay(&self, plan: &Plan, body: &Body, k: usize, a: &Anchor) -> Option<Job> {
        let (net, l) = (self.net, self.chain.height_of(&a.word)?);
        let paths: Option<Vec<_>> =
            plan.groups[k]
                .pos
                .iter()
                .map(|p| {
                    if let Act::Spend { note, .. } = &p.act {
                        self.chain.path(net, &note.cm(net), l).map(Some)
                    } else {
                        Some(None)
                    }
                })
                .collect();
        let w = wt::pay(net, plan, body, k, a, &paths?, &self.chain.epochs)?;
        Some(Job {
            name: "pay",
            rank: 0,
            kids: vec![],
            wit: Wit::new(net, w)?,
            y: body.vpub(net, k).digest(net),
            anchor: a.word,
            list: vec![],
        })
    }
    pub fn sign(&self, policy: &Policy, s: &[Approval]) -> (Job, Count) {
        let (w, c) = wt::null(
            self.net,
            s[0].msg,
            policy,
            [0, 1].map(|i| Check { active: i < s.len(), policy, approval: &s[i.min(s.len() - 1)] }),
            true,
        );
        (self.job("sign", 0, &[], (w, c.word(self.net)), Z, vec![]), c)
    }
    pub fn join(&self, rank: u64, a: &Anchor, l: &Node, r: &Node, both: bool) -> Option<Job> {
        let w = wt::mg(self.net, &mut self.book.lock().unwrap(), a, [&self.kid(l, a)?, &self.kid(r, a)?], both);
        Some(self.job("join", rank, &[l, r], w, a.word, vec![]))
    }
    /// pairs, level by level, at least ranks
    fn join_all(&self, a: &Anchor, mut l: Vec<Node>) -> Option<Node> {
        while l.len() > 1 {
            l = self.each(&l.chunks(2).collect::<Vec<_>>(), |p| {
                if p.len() == 2 {
                    self.go(self.join(p[0].o.rank.max(p[1].o.rank) + 1, a, &p[0], &p[1], true)?)
                } else {
                    Some(p[0].clone())
                }
            })?;
        }
        l.pop()
    }
    /// a finish that adds nothing, and passes on the value y in its child's tree
    pub fn pass(&self, rank: u64, a: &Anchor, n: &Node, y: W, list: Vec<Entry>) -> Option<Job> {
        let p = &self.idle.0;
        let w = finish(
            self.net,
            &mut self.book.lock().unwrap(),
            a,
            &self.kid(n, a)?,
            &[],
            p,
            Check { active: false, policy: p, approval: &self.idle.1 },
            &[y],
            &[],
        )?;
        Some(self.job("finish", rank, &[n], w, a.word, list))
    }
    /// Before the last approval: the ledger items in one run of up to 13 groups or else in runs of eight, each joined with the records of the earlier approvals.
    pub fn prepare(
        &self,
        plan: &Plan,
        body: &Body,
        a: &Anchor,
        policy: &Policy,
        early: &[Approval],
    ) -> Option<(Vec<Node>, Vec<Count>)> {
        let pays = self.each(&(0..plan.groups.len()).collect::<Vec<_>>(), |k| self.go(self.pay(plan, body, *k, a)?))?;
        let records: Vec<Count> = early.chunks(2).map(|s| self.sign(policy, s).1).collect();
        let signed = if early.is_empty() {
            None
        } else {
            Some(self.join_all(a, self.each(&early.chunks(2).collect::<Vec<_>>(), |s| self.go(self.sign(policy, s).0))?)?)
        };
        Some((
            self.each(&pays.chunks(if pays.len() <= GROUPS { GROUPS } else { 8 }).collect::<Vec<_>>(), |c| {
                let v = self.join_all(a, c.to_vec())?;
                match &signed {
                    Some(s) => self.go(self.join(v.o.rank.max(s.o.rank) + 1, a, &v, s, true)?),
                    None => Some(v),
                }
            })?,
            records,
        ))
    }
    /// a finish over run i, with the last approval
    pub fn authorize(
        &self,
        rank: u64,
        plan: &Plan,
        body: &Body,
        a: &Anchor,
        policy: &Policy,
        (runs, records): &(Vec<Node>, Vec<Count>),
        last: &Approval,
        i: usize,
    ) -> Option<Job> {
        let (net, items) = (self.net, body.words(self.net));
        let (leaves, auths): (Vec<W>, Vec<Auth>) =
            (8 * i..if runs.len() == 1 { plan.groups.len() } else { plan.groups.len().min(8 * i + 8) })
                .map(|k| (items[2 * k], Auth::new(net, plan, k)))
                .unzip();
        let w = finish(
            net,
            &mut self.book.lock().unwrap(),
            a,
            &self.kid(&runs[i], a)?,
            records,
            policy,
            Check { active: true, policy, approval: last },
            &leaves,
            &auths,
        )?;
        Some(self.job("finish", rank, &[&runs[i]], w, a.word, vec![Entry::new(net, body)]))
    }
    /// After it: the single stamp (Lemma 4(a)).
    pub fn release(
        &self,
        plan: &Plan,
        body: &Body,
        a: &Anchor,
        policy: &Policy,
        p: &(Vec<Node>, Vec<Count>),
        last: &Approval,
    ) -> Option<Node> {
        let list = vec![Entry::new(self.net, body)];
        let (top, n) = (canonical(&list)?.1, p.0.len());
        let done = self.each(&(0..n).collect::<Vec<_>>(), |&i| {
            self.go(self.authorize(if n == 1 { top } else { 5 }, plan, body, a, policy, p, last, i)?)
        })?;
        if n == 1 {
            return done.into_iter().next();
        }
        let all = self.join_all(a, done)?;
        self.go(self.pass(top, a, &all, all.y, list)?)
    }
    /// up to four single stamps
    pub fn gather(&self, rank: u64, a: &Anchor, s: &[&Node]) -> Option<Job> {
        let list = union(s, &|_| true);
        let mut k: Vec<&Node> = list.iter().map(|e| *s.iter().find(|n| n.list[0] == *e).unwrap()).collect();
        k.resize(4, s[0]);
        let w = gather(self.net, a, &k.iter().map(|n| self.kid(n, a)).collect::<Option<Vec<_>>>()?, list.len());
        Some(self.job("gather", rank, &k, w, a.word, list))
    }
    pub fn walk(&self, rank: u64, a: &Anchor, l: &Node, r: Option<&Node>, list: Vec<Entry>) -> Option<Job> {
        let s = r.unwrap_or(l);
        let w = walk(
            self.net,
            a,
            [&self.kid(l, a)?, &self.kid(s, a)?],
            &ws(&l.list),
            &r.map_or(vec![], |r| ws(&r.list)),
            &ws(&list),
        )?;
        Some(self.job("walk", rank, &[l, s], w, a.word, list))
    }
    /// A tree of walks with top rank r over list objects, keeping the chosen words (Lemma 3).
    pub fn kraft(&self, r: u64, a: &Anchor, s: &[&Node], keep: &(dyn Fn(&Entry) -> bool + Sync)) -> Option<Node> {
        let mut s = s.to_vec();
        s.sort_by_key(|n| std::cmp::Reverse(n.o.rank));
        if s[0].o.rank >= r {
            return None;
        }
        if s.len() == 1 {
            return self.go(self.walk(r, a, s[0], None, union(&s, keep))?);
        }
        let mut sum = 0;
        let n = s[..s.len() - 1]
            .iter()
            .take_while(|x| {
                sum += 1u64 << x.o.rank;
                sum <= 1 << (r - 1)
            })
            .count();
        let p =
            self.each(&[&s[..n], &s[n..]], |p| if p.len() == 1 { Some(p[0].clone()) } else { self.kraft(r - 1, a, p, keep) })?;
        self.go(self.walk(r, a, &p[0], Some(&p[1]), union(&s, keep))?)
    }
    /// single stamps, by falling width, gathered in fours
    fn fours(&self, a: &Anchor, s: &[&Node]) -> Option<Vec<Node>> {
        let mut s = s.to_vec();
        s.sort_by_key(|n| std::cmp::Reverse(n.o.rank));
        self.each(&s.chunks(4).collect::<Vec<_>>(), |c| self.go(self.gather(c[0].o.rank + 1, a, c)?))
    }
    /// The stamp of the chosen words of the inputs, at its canonical rank. None if the move is not possible (Lemma 5(a)).
    pub fn merge(&self, a: &Anchor, s: &[&Node], keep: &(dyn Fn(&Entry) -> bool + Sync)) -> Option<Node> {
        let (name, r) = canonical(&union(s, keep))?;
        let (one, many): (Vec<&Node>, Vec<&Node>) = s.iter().partition(|n| n.o.id == 4);
        let one: Vec<&Node> = one.into_iter().filter(|n| keep(&n.list[0])).collect();
        if name == "gather" {
            return if many.is_empty() { self.go(self.gather(r, a, &one)?) } else { None };
        }
        let g = self.fours(a, &one)?;
        let all: Vec<&Node> = many.into_iter().chain(&g).collect();
        if name == "finish" || all.iter().map(|n| 1u64 << n.o.rank).sum::<u64>() > 1 << r {
            return None;
        }
        self.kraft(r, a, &all, keep)
    }
    pub fn seal(&self, n: &Node) -> Option<Node> {
        self.go(self.job("seal", 20, &[n], (Witness::new(8, n.o.root, vec![]), n.y), n.anchor, n.list.clone()))
    }
    /// The block proof for the chosen words of the inputs, if no walk has to open more than 1,800 words.
    pub fn close(&self, a: &Anchor, s: &[&Node], keep: &(dyn Fn(&Entry) -> bool + Sync)) -> Option<Node> {
        let (one, many): (Vec<&Node>, Vec<&Node>) = s.iter().partition(|n| n.o.id == 4);
        let g = self.fours(a, &one)?;
        self.seal(&self.kraft(19, a, &many.into_iter().chain(&g).collect::<Vec<_>>(), keep)?)
    }
    /// The block proof for the chosen words of one long stamp (Lemma 5(b)).
    pub fn close_long(&self, a: &Anchor, s: &Node, keep: &dyn Fn(&Entry) -> bool) -> Option<Node> {
        let head = self.go(self.walk(17, a, s, None, s.list[..s.list.len() - OPENED].to_vec())?)?;
        let cut = self.go(self.walk(18, a, &head, None, union(&[&head], keep))?)?;
        self.seal(&self.go(self.walk(19, a, &cut, Some(s), union(&[s], keep))?)?)
    }
    /// Check: id, rank and root come from the list and the anchor, and only the accumulator and the proof from the sender.
    pub fn check(&self, list: &[Entry], anchor: &W, block: bool, o: &Obj) -> bool {
        let Some((name, rank)) = (if block { Some(("seal", 20)) } else { canonical(list) }) else { return false };
        let y = if name == "finish" { list[0].word } else { prefixes(self.net, &ws(list))[list.len()] };
        need("list.some", !list.is_empty())
            && need("list.order", list.windows(2).all(|p| ledger::cmp(&p[0].txid, &p[1].txid).is_lt()))
            && self.reg.check(&Obj {
                id: self.reg.cfg.get(name).id,
                rank,
                root: self.net.item(&y, anchor),
                acc: o.acc.clone(),
                proof: o.proof.clone(),
            })
    }
}

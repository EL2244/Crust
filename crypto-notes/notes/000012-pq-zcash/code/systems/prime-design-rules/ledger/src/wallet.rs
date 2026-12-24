//! A host's side of a payment: it lays out a plan as a transaction, and makes the witnesses of the steps that prove,
//! merge, cut and wrap stamps.
use crate::archive::{tachygram_name, Archive, Target};
use crate::coin::{owner_word, record_message, CoinKey, Policy, Record, Signer};
use crate::notes::{self, FeeNote, Link, Note};
use crate::proof::{stamp_header, Object, Prover};
use crate::tx::*;
use crate::validator::Seen;
use crate::word::{byte_key, sorted, Word, ZERO};
use prime_rows::auth::{self, Sw};
use prime_rows::circuits::{filler, PAR, READS, SYNC, WALK, WC, WR};
use prime_rows::gadgets::{find, hd, hx, levels, lg, name, Mem, ACT, ACTS, AUTHS, BUN, CH, LIVE, WD};
use prime_rows::history::{Gw, Rl};
use prime_rows::large::{Bw, Kw};
use prime_rows::small::{eval, kind, Wt};
use prime_rows::wide::{Kid, Ww};

/// The public side of an account with one key (K1), under the scheme 1 of the circuits.
#[derive(Clone, Debug)]
pub struct Account {
    pub key: Word,
    pub uw: Word,
    pub hv: Word,
    tree: Vec<Vec<Word>>,
}

impl Account {
    pub fn new(key: Word, uw: Word, hv: Word) -> Account {
        Account { key, uw, hv, tree: notes::seat_tree(&[notes::key_leaf(&key, &uw)]) }
    }

    pub fn avk(&self) -> Word {
        notes::avk(1, 1, &self.tree[4][0], &self.hv)
    }
}

/// A note with the secrets that spend it, and the epoch that published it.
#[derive(Clone, Copy, Debug)]
pub struct Owned {
    pub note: Note,
    pub beta: Word,
    pub nk: Word,
    pub epoch: u64,
}

/// One action of a plan. The account approves it under `ak(avk, beta)`.
#[derive(Clone, Copy, Debug)]
pub enum Action {
    Spend {
        owned: Owned,
        theta: Word,
    },
    /// The note's `psi` is set when the txid is known.
    Output {
        note: Note,
        theta: Word,
        beta: Word,
    },
}

impl Action {
    fn alpha(&self) -> Word {
        match self {
            Action::Spend { owned, theta } => owned.note.spend_alpha(theta),
            Action::Output { note, theta, .. } => note.output_alpha(theta),
        }
    }

    fn beta(&self) -> Word {
        match self {
            Action::Spend { owned, .. } => owned.beta,
            Action::Output { beta, .. } => *beta,
        }
    }
}

/// A payment from one account.
#[derive(Clone, Debug)]
pub struct Plan {
    pub account: Account,
    pub actions: Vec<Action>,
    pub fee_note: FeeNote,
    pub fee_beta: Word,
    pub vbal: i64,
    pub memo: Vec<u8>,
    /// Everything outside the bundle. Records may lack their signatures.
    pub clear: Tx,
    /// Lists the actions against the order of X1, for tests.
    pub descending: bool,
}

/// A plan with its digests and the chain of words that the account approves, in wire order.
#[derive(Clone, Debug)]
pub struct Laid {
    pub plan: Plan,
    pub tx: Tx,
    pub txid: Word,
    pub m: Word,
    chain: Word,
    links: Vec<(Link, Word, Word, Word)>,
}

impl Plan {
    fn au(&self, beta: &Word) -> Word {
        notes::ak(&self.account.avk(), beta)
    }

    fn rk(&self, a: &Action) -> Word {
        notes::rk(&a.alpha(), &self.au(&a.beta()))
    }

    pub fn lay(mut self) -> Laid {
        let mut keyed: Vec<_> = self.actions.iter().map(|a| (self.rk(a), *a)).collect();
        keyed.sort_by_key(|x| byte_key(&x.0));
        if self.descending {
            keyed.reverse();
        }
        self.actions = keyed.iter().map(|x| x.1).collect();
        let fcw = self.fee_note.fcw(&self.au(&self.fee_beta));
        let rks = keyed.iter().map(|x| x.0).collect();
        let effects = Effects { vbal: self.vbal, rks, fcw, memo: self.memo.clone() };
        let body = Body { effects, ..Default::default() };
        let tx = Tx { bundle: Some(Bundle { body, stamp: None }), ..self.clear.clone() };
        let txid = tx.txid();
        let m = tx.sighash(&txid);
        let words = keyed.iter().map(|(rk, a)| (Link::Rk, *rk, a.alpha(), a.beta()));
        let (mut chain, mut links) = (notes::chain_start(), vec![]);
        for (kind, word, x, beta) in words.chain([(Link::Fcw, fcw, self.fee_note.terms(), self.fee_beta)]) {
            links.push((kind, chain, x, beta));
            chain = notes::chain_step(&chain, kind, &word);
        }
        Laid { plan: self, tx, txid, m, chain, links }
    }
}

/// How a spent note's history enters the proof.
enum Past<P> {
    /// The note is in a stamp's list under the target: the path, and the anchor before the stamp.
    New(Mem, Word),
    /// The release reads the epoch trees itself.
    Read(Gw),
    /// A Live object at the target's entry.
    Synced(Object<P>),
}

/// An action as the circuits take it.
struct Slot<P> {
    words: [Word; 7],
    numbers: [u64; 2],
    root: Word,
    past: Option<Past<P>>,
}

impl<P> Slot<P> {
    fn synced(&self) -> Option<&Object<P>> {
        match &self.past {
            Some(Past::Synced(o)) => Some(o),
            _ => None,
        }
    }

    fn reads(&self) -> bool {
        matches!(self.past, Some(Past::Read(_)))
    }

    fn membership(&self, target: &Target) -> Mem {
        match &self.past {
            Some(Past::New(m, _)) => m.clone(),
            Some(_) => Mem { jn: target.path(&target.entry()), ..Default::default() },
            None => Mem::default(),
        }
    }
}

/// The words and numbers of four slots.
fn four<P>(slots: &[&Slot<P>]) -> (Vec<Word>, Vec<u64>) {
    let mut words: Vec<Word> = slots.iter().flat_map(|s| s.words).collect();
    let mut numbers: Vec<u64> = slots.iter().flat_map(|s| s.numbers).collect();
    words.resize(28, ZERO);
    numbers.resize(8, 0);
    (words, numbers)
}

/// One step of the small circuit.
fn small<R: Prover>(prover: &R, row: &str, kids: [Option<&Object<R::Proof>>; 2], w: Wt) -> Option<Object<R::Proof>> {
    let header = |i: usize| kids[i].map_or([0; 24], |o| o.header);
    let w = Wt { k: kind(row), l: header(0), r: header(1), ..w };
    prover.step("p", &kids, &w, eval(PAR, &w).0)
}

/// A stamp with the stripped transactions that it covers and their bundle words.
#[derive(Clone)]
pub struct Stamped<P> {
    pub object: Object<P>,
    pub epoch: u64,
    pub anchor: Word,
    pub txs: Vec<(Tx, Word)>,
}

impl Laid {
    /// The message that the account signs (K13).
    pub fn message(&self) -> Word {
        notes::message(&self.m, &self.chain, &self.plan.account.avk())
    }

    /// The notes that the outputs create.
    pub fn outputs(&self) -> Vec<Note> {
        let output = |a: &Action| match a {
            Action::Output { note, .. } => Some(Note { psi: self.txid, ..*note }),
            _ => None,
        };
        self.plan.actions.iter().filter_map(output).collect()
    }

    /// The body of the version with this fee at anchor epoch `e`.
    pub fn body(&self, fee: u64, e: u64) -> Body {
        let effects = self.tx.body().unwrap().effects.clone();
        let pair = |(a, rk): (&Action, &Word)| match a {
            Action::Spend { owned, .. } => [e, e + 1].map(|e| notes::nf(&owned.note.mk(&owned.nk), e)),
            Action::Output { note, .. } => [Note { psi: self.txid, ..*note }.cm(), note.pad(rk)],
        };
        let pairs = self.plan.actions.iter().zip(&effects.rks).map(pair).collect();
        Body { pairs, fee, change: self.plan.fee_note.change(fee, e, &self.txid).cm(), effects }
    }

    /// The evidence that a note is published and was unspent before the target's epoch.
    fn past<R: Prover>(
        &self,
        prover: &R,
        archive: &Archive,
        target: &Target,
        o: &Owned,
        may_read: bool,
    ) -> Option<Past<R::Proof>> {
        let (cm, mk) = (o.note.cm(), o.note.mk(&o.nk));
        if o.epoch >= target.epoch {
            return archive.birth(target, &cm).map(|(m, before)| Past::New(m, before));
        }
        let gaps: Vec<_> = (o.epoch..target.epoch).map(|e| archive.gap(e, &notes::nf(&mk, e))).collect();
        let d = [self.plan.au(&o.beta), o.nk, o.note.rcm, o.note.psi];
        let w = Gw { own: 1, d, v: o.note.v, b: archive.gap(o.epoch, &cm), ..Default::default() };
        if may_read && gaps.len() <= READS {
            return Some(Past::Read(Gw { g: gaps, ..w }));
        }
        let mut live: Option<Object<R::Proof>> = None;
        for g in gaps.chunks(SYNC) {
            let e = g.last().unwrap().e + 1;
            let (on, h) = live.as_ref().map_or((0, [0; 24]), |o| (1, o.header));
            let header = hd(LIVE, [e, 0, 0], [ZERO, archive.entry(e), cm, ZERO, ZERO]);
            live = Some(prover.step("sync", &[live.as_ref()], &Gw { on, h, g: g.to_vec(), ..w.clone() }, header)?);
        }
        live.map(Past::Synced)
    }

    /// The witness of the signature and of the walk over the approved words.
    fn approval(&self, signature: &[u64], roots: Vec<Word>) -> Sw {
        let a = &self.plan.account;
        let link = |l: &(Link, Word, Word, Word)| auth::Link { kind: l.0 as u64, below: l.1, x: l.2, beta: l.3 };
        Sw {
            t: 1,
            left: 1,
            hv: a.hv,
            key: a.key,
            uw: a.uw,
            up: (0..4).map(|h| (0, a.tree[h][1])).collect(),
            m: self.m,
            c: self.chain,
            sig: signature.to_vec(),
            links: self.links.iter().rev().map(link).collect(),
            tx: self.txid,
            y: roots,
            ..Default::default()
        }
    }

    /// Proves and releases the version with this fee at the target. `signature` is on [`Laid::message`], and
    /// `self.tx` should by now have its records signed.
    pub fn prove<R: Prover>(
        &self,
        prover: &R,
        archive: &Archive,
        target: &Target,
        fee: u64,
        signature: &[u64],
    ) -> Option<Stamped<R::Proof>> {
        let (plan, e, f) = (&self.plan, target.epoch, &self.plan.fee_note);
        let body = self.body(fee, e);
        let roots = body.value_roots(&self.txid, e);
        let all = body.roots(&self.txid, &self.m, e);
        let word = notes::bundle_word(&name(ACT, &all));
        let approval = self.approval(signature, all);
        let fee_words = [f.pk, f.rcm, plan.au(&plan.fee_beta)];
        let header = stamp_header(&target.anchor, &name(WD, &[word]));

        let object = if plan.actions.is_empty() {
            let d = [&fee_words[..], &[ZERO, target.anchor]].concat();
            let w =
                Wt { d, n: vec![0, 0, 0, e, f.emax], y: [roots.clone(), vec![]], t: self.txid, ..Default::default() };
            let bun = small(prover, "FeeStart", [None, None], w)?;
            let w = Rl { s: Sw { h: bun.header, l: roots, ..approval }, ..Default::default() };
            prover.step("r", &[Some(&bun)], &w, header)?
        } else {
            let age = |a: &Action| if let Action::Spend { owned, .. } = a { e.saturating_sub(owned.epoch) } else { 0 };
            let old = plan.actions.iter().filter(|a| age(a) > 0).count();
            let readable = plan.actions.iter().filter(|a| (1..=READS as u64).contains(&age(a))).count().min(2);
            let in_release = plan.actions.len() < CH && old - readable <= 5;
            let fee_root = *roots.last().unwrap();
            let mut slots = vec![];
            for (a, root) in plan.actions.iter().zip(roots) {
                let au = plan.au(&a.beta());
                slots.push(match a {
                    Action::Spend { owned: o, theta } => {
                        let may_read = in_release && slots.iter().filter(|s: &&Slot<_>| s.reads()).count() < 2;
                        let past = self.past(prover, archive, target, o, may_read)?;
                        let before = if let Past::New(_, before) = past { before } else { ZERO };
                        let words = [au, o.nk, o.note.rcm, o.note.pk, o.note.psi, before, *theta];
                        Slot { words, numbers: [o.note.v, o.epoch], root, past: Some(past) }
                    }
                    Action::Output { note, theta, .. } => {
                        let words = [au, ZERO, note.rcm, note.pk, self.txid, ZERO, *theta];
                        Slot { words, numbers: [note.v, 0], root, past: None }
                    }
                });
            }
            let numbers = [f.w, fee, plan.vbal as u64, e, f.emax, f.feemax];
            if in_release {
                self.pay(prover, target, &slots, approval, fee_words, numbers, header)?
            } else {
                let bun = self.balance(prover, target, &slots, fee_root, fee_words, numbers)?;
                self.close(prover, target, bun, approval, header)?
            }
        };
        let tx = Tx { bundle: Some(Bundle { body, stamp: None }), ..self.tx.clone() };
        Some(Stamped { object, epoch: e, anchor: target.anchor, txs: vec![(tx, word)] })
    }

    /// Proves actions four at a time until the rest fit the release, which has one child and two slots that read.
    #[allow(clippy::too_many_arguments)]
    fn pay<R: Prover>(
        &self,
        prover: &R,
        target: &Target,
        slots: &[Slot<R::Proof>],
        approval: Sw,
        fee_words: [Word; 3],
        fee_numbers: [u64; 6],
        header: [u64; 24],
    ) -> Option<Object<R::Proof>> {
        let (reads, rest): (Vec<_>, Vec<_>) = slots.iter().partition(|s| s.reads());
        let (mut synced, mut plain): (Vec<_>, Vec<_>) = rest.into_iter().partition(|s| s.synced().is_some());
        let mut act: Option<Listed<R::Proof>> = None;
        while synced.len() + reads.len() + plain.len() > 4
            || synced.len() + act.is_some() as usize > 1
            || synced.len() + reads.len() > 2
        {
            act = Some(self.cell(prover, target, act, &mut synced, &mut plain)?);
        }
        let last: Vec<_> = [synced, reads, plain].concat();
        let child = act.as_ref().map(|a| &a.object).or(last.first().and_then(|s| s.synced()));
        let (d, n) = four(&last);
        let input = |s: &Slot<R::Proof>| match &s.past {
            Some(Past::New(..)) => 1,
            None => 2,
            Some(Past::Read(_)) => 3,
            Some(Past::Synced(_)) => 4,
        };
        let old = |s: &Slot<R::Proof>| if let Some(Past::Read(g)) = &s.past { g.clone() } else { Gw::default() };
        let w = Rl {
            md: if act.is_some() {
                5
            } else if child.is_some() {
                6
            } else {
                3
            },
            lift: if act.is_some() { 2 } else { 3 },
            inp: std::array::from_fn(|j| last.get(j).map_or(0, |s| input(s))),
            old: std::array::from_fn(|j| last.get(j).map_or(Gw::default(), |s| old(s))),
            new: std::array::from_fn(|j| last.get(j).map_or(Mem::default(), |s| s.membership(target))),
            s: Sw {
                h: child.map_or([0; 24], |o| o.header),
                l: act.iter().flat_map(|a| a.list.clone()).collect(),
                ..approval
            },
            a: target.opening(&ZERO),
            d: [&d[..], &fee_words].concat(),
            n: [&n[..], &fee_numbers].concat(),
            ..Default::default()
        };
        prover.step("r", &[child], &w, header)
    }

    /// Adds up to four actions to an Act of at most twelve places, in one small step with two children.
    fn cell<'a, R: Prover>(
        &self,
        prover: &R,
        target: &Target,
        act: Option<Listed<R::Proof>>,
        synced: &mut Vec<&'a Slot<R::Proof>>,
        plain: &mut Vec<&'a Slot<R::Proof>>,
    ) -> Option<Listed<R::Proof>> {
        let k = synced.len().min(2 - act.is_some() as usize);
        let cell: Vec<_> = synced.drain(..k).chain(plain.drain(..plain.len().min(4 - k))).collect();
        let row = [["Cell", "CellS", "CellSS"], ["CellA", "CellAS", ""]][act.is_some() as usize][k];
        let mut kids = act.iter().map(|a| &a.object).chain(cell.iter().filter_map(|s| s.synced()));
        let kids = [kids.next(), kids.next()];
        let (d, mut n) = four(&cell);
        n.extend(cell.iter().map(|s| if s.past.is_some() { 1 } else { 2 }));
        let m = [target.opening(&ZERO)].into_iter().chain(cell.iter().map(|s| s.membership(target))).collect();
        let below: Vec<Word> = act.iter().flat_map(|a| a.list.clone()).collect();
        let list = (0..4).map(|j| cell.get(j).map_or(ZERO, |s| s.root)).chain(below.clone()).collect();
        let w = Wt { d, n, m, x: [below, vec![]], t: self.txid, ..Default::default() };
        Some(Listed { object: small(prover, row, kids, w)?, list })
    }

    /// Proves all actions in chains of four cells, adds the chains up and joins the fee. No approval is needed yet.
    fn balance<R: Prover>(
        &self,
        prover: &R,
        target: &Target,
        slots: &[Slot<R::Proof>],
        fee_root: Word,
        fee_words: [Word; 3],
        n: [u64; 6],
    ) -> Option<Listed<R::Proof>> {
        let (mut synced, mut plain): (Vec<_>, Vec<_>) = slots.iter().partition(|s| s.synced().is_some());
        let mut level = vec![];
        while synced.len() + plain.len() > 0 {
            let mut act = self.cell(prover, target, None, &mut synced, &mut plain)?;
            while act.list.len() < CH && synced.len() + plain.len() > 0 {
                act = self.cell(prover, target, Some(act), &mut synced, &mut plain)?;
            }
            level.push(act);
        }
        while level.len() > 1 {
            let add = |pair: &[Listed<R::Proof>]| {
                let [l, r] = pair else { return Some(pair[0].clone()) };
                let list: Vec<Word> = l.list.iter().chain(&r.list).copied().filter(|w| *w != ZERO).collect();
                if l.list.len().div_ceil(CH) + r.list.len().div_ceil(CH) <= SMALL_LIST / CH {
                    let x = [l.list.clone(), r.list.clone()];
                    let w = Wt { y: [list.clone(), vec![]], x, ..Default::default() };
                    return Some(Listed {
                        object: small(prover, "ActSum", [Some(&l.object), Some(&r.object)], w)?,
                        list,
                    });
                }
                let net = (l.object.header[1] as i64 + r.object.header[1] as i64) as u64;
                let header = hd(ACTS, [net, 255 * (net >> 63), 0], [ZERO, target.anchor, name(ACT, &list), ZERO, ZERO]);
                large(prover, Bw { m: 2, ..Default::default() }, l, Some(r), list, header)
            };
            level = level.chunks(2).map(add).collect::<Option<_>>()?;
        }
        let act = &level[0];
        let list: Vec<Word> = act.list.iter().copied().filter(|w| *w != ZERO).chain([fee_root]).collect();
        if list.len() <= SMALL_LIST {
            let (y, x) = ([list.clone(), vec![]], [act.list.clone(), vec![]]);
            let w = Wt { d: fee_words.into(), n: n.into(), y, x, t: self.txid, ..Default::default() };
            return Some(Listed { object: small(prover, "FeeJoin", [Some(&act.object), None], w)?, list });
        }
        let cell = [&fee_words[..], &[[n[0], n[1], n[2], n[3]], [n[4], n[5], 0, 0], self.txid]].concat();
        let header = hd(BUN, [0; 3], [ZERO, target.anchor, name(ACT, &list), ZERO, ZERO]);
        large(prover, Bw { m: 4, cells: vec![cell], ..Default::default() }, act, None, list, header)
    }

    /// Checks the signature, walks the approved words, joins their roots and closes the bundle.
    fn close<R: Prover>(
        &self,
        prover: &R,
        target: &Target,
        bun: Listed<R::Proof>,
        approval: Sw,
        header: [u64; 24],
    ) -> Option<Object<R::Proof>> {
        if approval.links.len() <= CH {
            let w = Rl { s: Sw { h: bun.object.header, l: bun.list, ..approval }, ..Default::default() };
            return prover.step("r", &[Some(&bun.object)], &w, header);
        }
        let (avk, m, none) = (self.plan.account.avk(), self.m, name(ACT, &[]));
        let mark = hx("on", &[&avk, &m]);
        let auths = |list: Word, state: Word| hd(AUTHS, [0; 3], [ZERO, ZERO, list, state, mark]);
        let start = Sw { h: hd(AUTHS, [0; 3], [ZERO, ZERO, none, ZERO, ZERO]), links: vec![], ..approval.clone() };
        let signed = hx("as", &[&avk, &m, &self.chain, &[1, 0, 0, 0]]);
        let mut walk = prover.step("sg", &[None], &start, auths(none, signed))?;
        let mut roots = self.tx.body().unwrap().approval_roots(&m);
        roots.reverse();
        let (mut cursor, mut old, mut height, stride) = (self.chain, vec![], 0, CH << WALK);
        for (i, links) in approval.links.chunks(stride).enumerate() {
            let end = links.last().unwrap().below;
            let done = end == notes::chain_start();
            let (h, q, dp) = (walk.header, [avk, m, cursor], [height, lg(i + 1)]);
            let w = Kw { h, q, p1: 1, from: (i > 0) as u64, done: done as u64, links: links.to_vec(), old, at: i, dp };
            height = lg(i + 1);
            let tree = levels(&roots[..i * stride + links.len()], WALK + height);
            let list = hx("list", &[&[ACT, (WALK + height) as u64, 0, 0], &tree[WALK + height][0]]);
            let state = if done { ZERO } else { hx("aw", &[&avk, &m, &end]) };
            walk = prover.step("wk", &[Some(&walk)], &w, auths(list, state))?;
            (cursor, old) = (end, tree[WALK].clone());
        }
        let joined = hd(BUN, [0; 3], [ZERO, target.anchor, name(ACT, &approval.y), mark, ZERO]);
        let w = Bw { m: 3, d: [0, (WALK + height + 1) as u64, 0, 0], ..Default::default() };
        let bun = large(prover, w, &bun, Some(&Listed { object: walk, list: roots }), approval.y, joined)?;
        let w = Rl { md: 1, s: Sw { h: joined, ..filler() }, ..Default::default() };
        prover.step("r", &[Some(&bun.object)], &w, header)
    }
}

/// The longest list that a small step adds up.
const SMALL_LIST: usize = CH << PAR.d;

/// An object with the list that it names.
#[derive(Clone)]
struct Listed<P> {
    object: Object<P>,
    list: Vec<Word>,
}

/// One step of the large circuit for sums, and the import of its proof.
fn large<R: Prover>(
    prover: &R,
    w: Bw,
    left: &Listed<R::Proof>,
    right: Option<&Listed<R::Proof>>,
    list: Vec<Word>,
    header: [u64; 24],
) -> Option<Listed<R::Proof>> {
    let (l, r) = (left.object.header.to_vec(), right.map_or([0; 24], |r| r.object.header).to_vec());
    let i = [left.list.clone(), right.map_or(vec![], |r| r.list.clone())];
    let w = Bw { l, r, i, o: [list.clone(), vec![]], ..w };
    let sum = prover.step("ga", &[Some(&left.object), right.map(|r| &r.object)], &w, header)?;
    Some(Listed { object: prover.step("im", &[Some(&sum)], &(), header)?, list })
}

impl<P: Clone> Stamped<P> {
    /// An upload that a mempool has accepted, whose anchor lies in epoch `e`.
    pub fn read<R: Prover<Proof = P>>(prover: &R, upload: &[Seen], e: u64) -> Option<Stamped<P>> {
        let stamp = upload.iter().find_map(|t| t.tx.stamp())?;
        let strip = |t: &Seen| {
            let body = t.tx.body()?.clone();
            let word = body.word(&t.txid, &t.m, e).ok()?;
            Some((Tx { bundle: Some(Bundle { body, stamp: None }), ..t.tx.clone() }, word))
        };
        let txs: Vec<_> = upload.iter().map(strip).collect::<Option<_>>()?;
        let header = stamp_header(&stamp.anchor, &name(WD, &sorted(txs.iter().map(|t| t.1).collect())));
        Some(Stamped { object: prover.read(header, &stamp.proof)?, epoch: e, anchor: stamp.anchor, txs })
    }

    fn words(&self) -> Vec<Word> {
        sorted(self.txs.iter().map(|t| t.1).collect())
    }

    fn with(&self, object: Object<P>) -> Stamped<P> {
        Stamped { object, ..self.clone() }
    }

    /// Masks the stamp afresh.
    fn release<R: Prover<Proof = P>>(&self, prover: &R) -> Option<Stamped<P>> {
        let w = Rl { md: 7, s: Sw { h: self.object.header, ..filler() }, ..Default::default() };
        Some(self.with(prover.step("r", &[Some(&self.object)], &w, self.object.header)?))
    }

    fn lift<R: Prover<Proof = P>>(&self, prover: &R, target: &Target) -> Option<Stamped<P>> {
        if self.anchor == target.anchor {
            return Some(self.clone());
        }
        let w = Wt { up: target.path(&self.anchor), m: vec![target.opening(&self.anchor)], ..Default::default() };
        let object = small(prover, "LiftStamp", [Some(&self.object), None], w)?;
        Some(Stamped { anchor: target.anchor, ..self.with(object) })
    }

    /// Gathers the stamps, and releases the result.
    pub fn merge<R: Prover<Proof = P>>(prover: &R, target: &Target, stamps: &[Stamped<P>]) -> Option<Stamped<P>> {
        Stamped::gather(prover, target, stamps)?.release(prover)
    }

    /// Lifts stamps of one epoch to the target, and gathers them two at a time up to 128 bundles.
    pub fn gather<R: Prover<Proof = P>>(prover: &R, target: &Target, stamps: &[Stamped<P>]) -> Option<Stamped<P>> {
        let mut sum = stamps[0].lift(prover, target)?;
        for next in &stamps[1..] {
            let next = next.lift(prover, target)?;
            let x = [sum.words(), next.words()];
            let w = Wt { y: [sorted(x.concat()), vec![]], x, ..Default::default() };
            sum.object = small(prover, "Gather", [Some(&sum.object), Some(&next.object)], w)?;
            sum.txs.extend(next.txs);
        }
        Some(sum)
    }

    /// A merge by the wide circuits, for stamps of at most 32 bundles each. The target must lie above every anchor.
    pub fn merge_wide<R: Prover<Proof = P>>(prover: &R, target: &Target, stamps: &[Stamped<P>]) -> Option<Stamped<P>> {
        let step = |circuit: &str, slots: usize, group: &[Stamped<P>]| {
            let at = |i: usize| &group[i.min(group.len() - 1)];
            let kid = |i: usize| Kid {
                h: at(i).object.header,
                on: i < group.len(),
                l: at(i).words(),
                m: target.opening(&at(i).anchor),
            };
            let txs: Vec<_> = group.iter().flat_map(|s| s.txs.clone()).collect();
            let y = sorted(txs.iter().map(|t| t.1).collect());
            let header = stamp_header(&target.anchor, &name(WD, &y));
            let kids: Vec<_> = (0..slots).map(|i| Some(&at(i).object)).collect();
            let object = prover.step(circuit, &kids, &Ww { kids: (0..slots).map(kid).collect(), y }, header)?;
            Some(Stamped { object, epoch: target.epoch, anchor: target.anchor, txs })
        };
        let mut level: Vec<_> = stamps.chunks(WR.k).map(|g| step("wr", WR.k, g)).collect::<Option<_>>()?;
        while level.len() > 1 {
            level = level.chunks(WC.k).map(|g| step("wc", WC.k, g)).collect::<Option<_>>()?;
        }
        let header = level[0].object.header;
        let down = prover.step("dn", &[Some(&level[0].object)], &(), header)?;
        level[0].with(prover.step("imp", &[Some(&down)], &(), header)?).release(prover)
    }

    /// Cuts the stamp to the transactions that `keep` selects, and releases it.
    pub fn cut<R: Prover<Proof = P>>(&self, prover: &R, keep: impl Fn(&Tx) -> bool) -> Option<Stamped<P>> {
        let (kept, dropped): (Vec<_>, Vec<_>) = self.txs.iter().cloned().partition(|t| keep(&t.0));
        let cut = Stamped { txs: kept, ..self.clone() };
        if let [(_, word)] = cut.txs[..] {
            let m = find(WD, &self.words(), &word);
            let w = Rl { md: 2, s: Sw { h: self.object.header, ..filler() }, m, ..Default::default() };
            let header = stamp_header(&self.anchor, &name(WD, &[word]));
            return Some(cut.with(prover.step("r", &[Some(&self.object)], &w, header)?));
        }
        let y = [cut.words(), dropped.iter().map(|t| t.1).collect()];
        let w = Wt { y, x: [self.words(), vec![]], ..Default::default() };
        cut.with(small(prover, "Gather1", [Some(&self.object), None], w)?).release(prover)
    }

    /// Turns a released stamp into one with a block proof.
    pub fn wrap<R: Prover<Proof = P>>(&self, prover: &R) -> Option<Stamped<P>> {
        Some(self.with(prover.step("wrap", &[Some(&self.object)], &(), self.object.header)?))
    }

    /// The transactions as they travel: the first carries the stamp and lists the others.
    pub fn transactions<R: Prover<Proof = P>>(&self, prover: &R) -> Vec<Tx> {
        let txs: Vec<Tx> = self.txs.iter().map(|t| t.0.clone()).collect();
        carry(txs, self.anchor, prover.bytes(&self.object))
    }
}

/// Gives the first transaction a stamp part that covers all of them.
pub fn carry(mut txs: Vec<Tx>, anchor: Word, proof: Vec<u8>) -> Vec<Tx> {
    let ct = tachygram_name(txs.iter().flat_map(|t| t.body().unwrap().tachygrams()).collect());
    let guests = sorted(txs[1..].iter().map(Tx::txid).collect());
    txs[0].bundle.as_mut().unwrap().stamp = Some(StampPart { anchor, ct, guests, proof });
    txs
}

/// A transparent address: a policy with its salt and upgrade word.
#[derive(Clone, Debug)]
pub struct Address {
    pub policy: Policy,
    pub salt: Word,
    pub uw: Word,
}

impl Address {
    pub fn owner(&self) -> Word {
        owner_word(&self.salt, &self.policy.word(), &self.uw)
    }

    /// An input that spends a coin of this address, before signing.
    pub fn input(&self, id: Word, amount: u64) -> Input {
        let record = Record { amount, salt: self.salt, uw: self.uw, policy: self.policy.clone(), signers: vec![] };
        Input { id, record: Some(record) }
    }
}

/// Signs input `i` with keys at the given seats.
pub fn sign_input(tx: &mut Tx, i: usize, keys: &[(u8, &CoinKey)]) {
    let message = record_message(&tx.sighash(&tx.txid()), &tx.inputs[i].id);
    let sign =
        |(seat, key): &(u8, &CoinKey)| Signer { seat: *seat, key: key.public.clone(), signature: key.sign(&message) };
    tx.inputs[i].record.as_mut().unwrap().signers = keys.iter().map(sign).collect();
}

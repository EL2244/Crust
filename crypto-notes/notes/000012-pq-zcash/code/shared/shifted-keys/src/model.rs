//! What the host tests share: accounts and groups in the words of Lean's DeviceSpec, a toy ledger, devices, sealing and ideal proofs.
use crate::{
    keccak::*,
    many,
    signer::{self, B64},
    words::*,
};
use std::{
    cell::{Cell as Count, RefCell},
    collections::{BTreeMap, BTreeSet},
};
pub const DEPTH: usize = 4;
const ACTS: u64 = 14;
pub type Path = [(bool, Word); DEPTH];
/// The names of checks that a test has switched off.
#[derive(Clone, Copy, Default)]
pub struct Off<'a>(pub &'a [&'a str]);
impl Off<'_> {
    pub fn has(&self, r: &str) -> bool {
        self.0.contains(&r)
    }
    pub fn need(&self, r: &str, b: bool) -> Option<()> {
        (b || self.has(r)).then_some(())
    }
}

/// A threshold, and the two words of each seat.
#[derive(Clone, PartialEq)]
pub struct Account {
    pub t: u64,
    pub seats: Vec<[Word; 2]>,
    pub hv: Word,
}
pub fn leaf(c: &Chain, s: &[Word; 2]) -> Word {
    c.h(tag::KEYLEAF, &[&s[0], &s[1]])
}
pub fn policy(c: &Chain, t: u64, root: &Word, hv: &Word) -> Word {
    c.h(tag::POLICY, &[&nums([t, 1, DEPTH as u64, 0]), root, hv])
}
pub fn climb(c: &Chain, x: Word, p: &Path) -> Word {
    p.iter().fold(x, |x, (s, y)| if *s { c.h(tag::MEMBER, &[y, &x]) } else { c.h(tag::MEMBER, &[&x, y]) })
}
pub fn seat(p: &Path) -> usize {
    p.iter().rev().fold(0, |s, b| 2 * s + b.0 as usize)
}
impl Account {
    fn levels(&self, c: &Chain) -> Vec<Vec<Word>> {
        let mut l = vec![self.seats.iter().map(|s| leaf(c, s)).collect::<Vec<_>>()];
        for i in 0..DEPTH {
            l.push(l[i].chunks(2).map(|p| c.h(tag::MEMBER, &[&p[0], p.get(1).unwrap_or(&ZERO)])).collect())
        }
        l
    }
    pub fn root(&self, c: &Chain) -> Word {
        self.levels(c)[DEPTH][0]
    }
    pub fn key(&self, c: &Chain) -> Word {
        policy(c, self.t, &self.root(c), &self.hv)
    }
    pub fn path(&self, c: &Chain, p: usize) -> Path {
        let l = self.levels(c);
        std::array::from_fn(|i| (p >> i & 1 == 1, *l[i].get(p >> i ^ 1).unwrap_or(&ZERO)))
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Note {
    pub id: Word,
    pub owner: Word,
    pub value: u64,
}
/// A group of the toy ledger spends at most one note, pays an amount and allows a fee. cover is a word for the token, or zero.
#[derive(Clone, PartialEq, Debug)]
pub struct Group {
    pub zeta: Word,
    pub beta: [Word; 4],
    pub note: Option<Note>,
    pub pay: u64,
    pub feemax: u64,
    pub cover: Word,
}
/// An opening of a group's word.
#[derive(Clone, PartialEq)]
pub struct Open {
    pub zeta: Word,
    pub al: Word,
    pub os: [Word; 4],
    pub beta: [Word; 4],
    pub rest: Word,
}
pub fn range(c: &Chain, zeta: &Word, lo: u64, hi: u64) -> Word {
    c.h(tag::RANGE, &[zeta, &nums([lo, hi, 0, 0])])
}
pub fn own(c: &Chain, au: &Word, b: &Word) -> Word {
    c.h(tag::OWN, &[au, b])
}
impl Open {
    pub fn word(&self, c: &Chain) -> Word {
        c.h(tag::CELL, &[&c.h(tag::RK, &[&self.al, self.os.as_flattened()]), &self.rest])
    }
}
impl Group {
    pub fn new(x: &mut Xof, note: Option<Note>, pay: u64, feemax: u64) -> Group {
        Group { zeta: x.take(), beta: std::array::from_fn(|_| x.take()), note, pay, feemax, cover: ZERO }
    }
    pub fn nf(&self) -> Word {
        self.note.map_or(ZERO, |n| n.id)
    }
    pub fn rest(&self, c: &Chain) -> Word {
        c.h(ACTS, &[&self.nf(), &nums([self.pay, self.feemax, 0, 0]), &self.cover])
    }
    pub fn open(&self, c: &Chain, au: &Word, lo: u64, hi: u64) -> Open {
        Open { zeta: self.zeta, al: range(c, &self.zeta, lo, hi), os: self.beta.map(|b| own(c, au, &b)), beta: self.beta, rest: self.rest(c) }
    }
}
/// The signed part of a transaction. extra has one word a group in scheme 3, and none otherwise.
#[derive(Clone, PartialEq, Debug)]
pub struct Body {
    pub cells: Vec<Word>,
    pub nfs: Vec<Word>,
    pub extra: Vec<Word>,
    pub memo: Word,
    pub expiry: u64,
    pub branch: u64,
}
impl Body {
    fn digest(&self, c: &Chain, e: u64, b: u64) -> Word {
        c.h(
            tag::TXID,
            &[
                &nums([self.cells.len() as u64, self.extra.len() as u64, e, b]),
                self.cells.as_flattened(),
                self.nfs.as_flattened(),
                self.extra.as_flattened(),
                &self.memo,
            ],
        )
    }
    pub fn sighash(&self, c: &Chain) -> Word {
        self.digest(c, self.expiry, self.branch)
    }
    /// The sighash without expiry and branch, which a bound link reads.
    pub fn bound(&self, c: &Chain) -> Word {
        self.digest(c, 0, 0)
    }
    pub fn prev(&self, l: usize) -> Word {
        self.cells[(l + self.cells.len() - 1) % self.cells.len()]
    }
    pub fn item(&self, c: &Chain, m: &Word, l: usize) -> Word {
        item(c, &self.cells[l], m, l as u64, &self.prev(l))
    }
}
pub fn item(c: &Chain, a: &Word, m: &Word, l: u64, prev: &Word) -> Word {
    c.h(tag::ITEM, &[a, m, &nums([l, 0, 0, 0]), prev])
}

/// A proof system for one relation. The real provers implement this.
pub trait Proofs<W> {
    fn prove(&self, public: &[u8], w: &W) -> Option<Vec<u8>>;
    fn verify(&self, public: &[u8], proof: &[u8]) -> bool;
}
/// An ideal proof: issued only for a witness that satisfies the relation, fresh each time, and showing nothing else.
pub struct Ideal<'a, W> {
    holds: Box<dyn Fn(&[u8], &W) -> bool + 'a>,
    key: Word,
    pub count: Count<usize>,
}
impl<'a, W> Ideal<'a, W> {
    pub fn new(key: u8, holds: impl Fn(&[u8], &W) -> bool + 'a) -> Self {
        Ideal { holds: Box::new(holds), key: [key; 32], count: Count::new(0) }
    }
}
impl<W> Proofs<W> for Ideal<'_, W> {
    fn prove(&self, x: &[u8], w: &W) -> Option<Vec<u8>> {
        if !(self.holds)(x, w) {
            return None;
        }
        self.count.set(self.count.get() + 1);
        let n = blake3::keyed_hash(&self.key, &self.count.get().to_le_bytes());
        Some([*n.as_bytes(), *blake3::keyed_hash(&self.key, &[n.as_bytes(), x].concat()).as_bytes()].concat())
    }
    fn verify(&self, x: &[u8], p: &[u8]) -> bool {
        p.len() == 64 && blake3::keyed_hash(&self.key, &[&p[..32], x].concat()).as_bytes()[..] == p[32..]
    }
}

/// Notes by height, and spent nullifiers.
#[derive(Default)]
pub struct Ledger {
    pub notes: RefCell<BTreeMap<Word, (Note, u64)>>,
    pub spent: RefCell<BTreeSet<Word>>,
    pub height: Count<u64>,
}
pub struct Value {
    pub open: Open,
    pub group: Group,
}
pub fn value_public(cell: &Word, nf: &Word, anchor: u64, fee: u64) -> Vec<u8> {
    [*cell, *nf, nums([anchor, fee, 0, 0])].concat()
}
impl Ledger {
    pub fn mint(&self, x: &mut Xof, owner: Word, value: u64) -> Note {
        let n = Note { id: x.take(), owner, value };
        self.notes.borrow_mut().insert(n.id, (n, self.height.get()));
        n
    }
    /// The value relation: the group's word opens to the note's owner, and the sums are right.
    pub fn value(&self, c: &Chain, x: &[u8], w: &Value) -> bool {
        let (g, num) = (&w.group, |i: usize| u64::from_le_bytes(x[64 + 8 * i..72 + 8 * i].try_into().unwrap()));
        w.open.word(c) == x[..32]
            && w.open.rest == g.rest(c)
            && g.nf() == x[32..64]
            && num(1) <= g.feemax
            && match g.note {
                None => g.pay == 0 && g.feemax == 0,
                Some(n) => {
                    self.notes.borrow().get(&n.id).is_some_and(|e| e.0 == n && e.1 <= num(0))
                        && w.open.os[0] == own(c, &n.owner, &w.open.beta[0])
                        && g.pay.checked_add(g.feemax).is_some_and(|s| s <= n.value)
                }
            }
    }
    /// Spends the nullifiers of an accepted body, once.
    pub fn mine(&self, b: &Body) -> bool {
        let nf: Vec<Word> = b.nfs.iter().copied().filter(|n| *n != ZERO).collect();
        let twice = nf.iter().collect::<BTreeSet<_>>().len() < nf.len();
        if b.expiry < self.height.get() || twice || nf.iter().any(|n| self.spent.borrow().contains(n)) {
            return false;
        }
        self.spent.borrow_mut().extend(nf);
        true
    }
}

/// The ring part of a link, for either kind of key.
pub trait KeyLink {
    fn ring(&self) -> bool;
    fn ranges(&self) -> bool;
    fn lk(&self) -> Word;
    fn key(&self) -> Vec<u8>;
}
impl KeyLink for (&signer::Params, signer::Link) {
    fn ring(&self) -> bool {
        self.1.equation(self.0)
    }
    fn ranges(&self) -> bool {
        self.1.ranges()
    }
    fn lk(&self) -> Word {
        self.1.lk(self.0)
    }
    fn key(&self) -> Vec<u8> {
        self.1.key()
    }
}
impl KeyLink for (&many::Params, many::Link) {
    fn ring(&self) -> bool {
        self.1.equation(self.0)
    }
    fn ranges(&self) -> bool {
        self.1.ranges() && self.1.capped()
    }
    fn lk(&self) -> Word {
        self.1.lk(self.0)
    }
    fn key(&self) -> Vec<u8> {
        many::key_bytes(&self.1.t1)
    }
}
#[derive(Clone)]
pub struct RowLink<K> {
    pub k: K,
    pub uw: Word,
    pub path: Path,
}
/// The witness of the tower's link relation (LWit in Lean). Its public input is the item and the shifted keys.
#[derive(Clone)]
pub struct GroupLink<K> {
    pub a: Word,
    pub ap: Word,
    pub m: Word,
    pub l: u64,
    pub lo: u64,
    pub hi: u64,
    pub t: u64,
    pub cur: Open,
    pub prev: Open,
    pub au: Word,
    pub root: Word,
    pub hv: Word,
    pub rows: Vec<RowLink<K>>,
}
impl<K: KeyLink> GroupLink<K> {
    pub fn public(&self, c: &Chain) -> Vec<u8> {
        [item(c, &self.a, &self.m, self.l, &self.ap).to_vec(), self.rows.iter().flat_map(|r| r.k.key()).collect()].concat()
    }
    /// (L1) to (L3), under the names of Lean's rules.
    pub fn holds(&self, c: &Chain, x: &[u8], off: Off) -> bool {
        self.check(c, x, off).is_some()
    }
    fn check(&self, c: &Chain, x: &[u8], off: Off) -> Option<()> {
        let w = self;
        off.need("keys", self.rows.len() == 2 && x[32..] == self.public(c)[32..])?;
        off.need("l_item", x[..32] == self.public(c)[..32])?;
        off.need("l_cell", w.a == w.cur.word(c))?;
        off.need("l_h", w.cur.os == w.cur.beta.map(|b| own(c, &w.au, &b)))?;
        off.need("l_al", w.cur.al == range(c, &w.cur.zeta, w.lo, w.hi))?;
        off.need("l_lo", w.lo <= w.l)?;
        off.need("l_hi", w.l < w.hi)?;
        off.need("l_au", w.au == policy(c, w.t, &w.root, &w.hv))?;
        off.need("l_thT", w.t <= 2)?;
        off.need("l_ring", w.rows.iter().all(|r| r.k.ring()))?;
        off.need("l_rng", w.rows.iter().all(|r| r.k.ranges()))?;
        if w.l == w.lo {
            let real = &w.rows[..w.t.max(!off.has("l_th1") as u64).min(2) as usize];
            off.need("l_root", real.iter().all(|r| climb(c, leaf(c, &[r.k.lk(), r.uw]), &r.path) == w.root))?;
            off.need("l_rise", real.windows(2).all(|p| seat(&p[0].path) < seat(&p[1].path)))
        } else {
            off.need("l_pcell", w.ap == w.prev.word(c))?;
            off.need("l_prng", w.prev.al == range(c, &w.prev.zeta, w.lo, w.hi))?;
            off.need("l_pau", w.prev.os[0] == own(c, &w.au, &w.prev.beta[0]))
        }
    }
}

/// What a device is shown besides the signer's inputs.
#[derive(Clone)]
pub struct Shown {
    pub label: Word,
    pub au: Word,
    pub tag: Word,
    pub body: Body,
    pub lo: u64,
    pub groups: Vec<Group>,
}
/// A device keeps a seed. Its user's approvals are logged for the tests.
pub struct Device {
    pub seed: Word,
    pub build: Count<Word>,
    pub log: RefCell<Vec<(Word, Word, u64, u64)>>,
}
impl Device {
    pub fn new(seed: Word, build: Word) -> Device {
        Device { seed, build: Count::new(build), log: RefCell::default() }
    }
    pub fn signer_seed(&self, label: &Word) -> Word {
        signer::signer_seed(&signer::account_seed(&self.seed, label))
    }
    pub fn uw(&self, label: &Word) -> Word {
        signer::upgrade_word(&signer::account_seed(&self.seed, label))
    }
    fn tag(&self, au: &Word, label: &Word) -> Word {
        f("enrolled", &[&f("tag-key", &[&self.seed]).take::<32>(), au, label]).take()
    }
    /// Enrollment: a threshold of 1 or 2, and distinct seats that include this device's.
    pub fn enroll(&self, c: &Chain, label: &Word, a: &Account, mine: &[Word; 2]) -> Option<Word> {
        let l: BTreeSet<Word> = a.seats.iter().map(|s| leaf(c, s)).collect();
        ((1..=2).contains(&a.t) && a.t as usize <= l.len() && l.len() == a.seats.len() && l.len() <= 16 && a.seats.contains(mine))
            .then(|| self.tag(&a.key(c), label))
    }
    /// Rebuilds the range's words on the enrolled account, takes the approval and logs it.
    pub fn approve(&self, c: &Chain, s: &Shown, off: Off) -> Option<()> {
        let hi = s.lo + s.groups.len() as u64;
        off.need("d_tag", s.tag == self.tag(&s.au, &s.label))?;
        off.need("d_range", !s.groups.is_empty())?;
        off.need("d_cell", s.groups.iter().enumerate().all(|(i, g)| s.body.cells.get(s.lo as usize + i) == Some(&g.open(c, &s.au, s.lo, hi).word(c))))?;
        self.log.borrow_mut().push((s.au, s.body.sighash(c), s.lo, hi));
        Some(())
    }
    pub fn approvals(&self) -> usize {
        self.log.borrow().len()
    }
}

/// Encrypts and authenticates under a key that is used with a fresh nonce.
pub fn seal(key: &[u8], nonce: &Word, m: &[u8]) -> Vec<u8> {
    let c: Vec<u8> = m.iter().zip(f("seal", &[nonce, key]).vec(m.len())).map(|(a, b)| a ^ b).collect();
    let t = f("seal-tag", &[nonce, &f("seal-key", &[key]).take::<32>(), &c]).take::<32>();
    [nonce, &c[..], &t].concat()
}
pub fn unseal(key: &[u8], s: &[u8]) -> Option<Vec<u8>> {
    if s.len() < 64 {
        return None;
    }
    let (n, c) = (&s[..32], &s[32..s.len() - 32]);
    (f("seal-tag", &[n, &f("seal-key", &[key]).take::<32>(), c]).take::<32>() == s[s.len() - 32..])
        .then(|| c.iter().zip(f("seal", &[n, key]).vec(c.len())).map(|(a, b)| a ^ b).collect())
}
pub fn rng(s: &str, i: usize) -> Xof {
    shake256(&[s.as_bytes(), &(i as u64).to_le_bytes()])
}
pub fn below(x: &mut Xof, n: usize) -> usize {
    u32::from_le_bytes(x.take()) as usize % n
}
pub const ORDERS: [[u8; 3]; 6] = [*b"VLA", *b"VAL", *b"LVA", *b"LAV", *b"AVL", *b"ALV"];
pub fn arr64(b: &[u8]) -> B64 {
    b.try_into().unwrap()
}

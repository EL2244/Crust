//! What a process keeps in memory: its names, its count of Commits, its accounts and, for each key, the date, the
//! credits and the rests. Nothing here is written, loaded or copied.
use crate::Abort;
use crate::Account;
use crate::Digest;
use crate::Parties;
use crate::group::Group;
use crate::signer::Formed;
use crate::signer::Signer;
use crate::wipe::Wiped;
use core::hint::black_box;

/// The most signer sets whose rests a process keeps for a key.
const KEPT: usize = 64;
/// Bytes of the names of machine and process, and of a seat.
const NAMES: usize = 64;
pub(crate) const SEAT: usize = NAMES + 8 + 2;

/// A key in a process.
pub(crate) struct Held {
    s: Signer,
    date: u64,
    /// The credit of each account, in the order of the list. An account past the end has 0.
    credits: Vec<u64>,
    pub(crate) sets: Vec<Parties>,
    pub(crate) rests: Vec<Formed>,
    /// The check value of each kept set with the name, its rest and its share.
    pub(crate) checks: Wiped<[u64; KEPT]>,
    /// The place that the next rest takes once all are in use.
    next: usize,
}

/// One process of one party.
pub struct Process {
    names: [u8; NAMES],
    made: u64,
    accounts: Vec<Account>,
    pub(crate) keys: Vec<Held>,
}

/// The place of a set in the list, or its length.
fn place_of(sets: &[Parties], set: Parties) -> usize {
    let mut found = sets.len();
    for a in 0..sets.len() {
        if sets[a] == set {
            found = a;
        }
    }
    found
}
/// One more word in a check value. It permutes the values for each word, and the words for each value.
fn stir(check: u64, word: u64) -> u64 {
    let x = (check ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    x ^ (x >> 32)
}
/// The check value of a set with the name of its key, its rest and its share. A change of the set alone or of one
/// byte or value alone changes it. It is meant for faults of memory and never leaves.
fn check_of(set: Parties, gid: &Digest, x: &Formed) -> u64 {
    let mut check = !set;
    for a in 0..64 {
        check = stir(check, u64::from(gid[a]));
    }
    for a in 0..x.rest.0.len() {
        for p in 0..256 {
            check = stir(check, x.rest.0[a][p] as u64);
        }
    }
    for a in 0..x.answer.0.len() {
        for p in 0..256 {
            check = stir(check, i64::from(x.answer.0[a][p]) as u64);
        }
    }
    check
}
impl Held {
    fn keep(&mut self, set: Parties, x: Formed, check: u64) {
        if self.sets.len() < KEPT {
            self.checks.0[self.sets.len()] = check;
            self.sets.push(set);
            self.rests.push(x);
        } else {
            self.checks.0[self.next] = check;
            self.sets[self.next] = set;
            self.rests[self.next] = x;
            self.next = (self.next + 1) % KEPT;
        }
    }
    /// A copy of the rest and the share at a place, if they give the kept check value beside the asked set and name.
    fn kept(&self, at: usize, set: Parties, gid: &Digest) -> Result<Formed, Abort> {
        let x = self.rests[at].copy();
        if ct::open(black_box(check_of(set, gid, &x) ^ self.checks.0[at]) == 0) {
            Ok(x)
        } else {
            Err(Abort::Fault)
        }
    }
}

impl Process {
    /// A process with no key and no account, under a name of its machine and its name on this machine. No two
    /// processes of a party have both names alike at one date.
    pub fn new(machine: &[u8; 32], process: &[u8; 32]) -> Self {
        let mut names = [0; NAMES];
        names[..32].copy_from_slice(machine);
        names[32..].copy_from_slice(process);
        Self { names, made: 0, accounts: Vec::new(), keys: Vec::new() }
    }
    /// The place of an account, or the length of the list.
    fn account(&self, account: &Account) -> usize {
        let mut found = self.accounts.len();
        for a in 0..self.accounts.len() {
            if self.accounts[a] == *account {
                found = a;
            }
        }
        found
    }
    /// The place of a key, or the length of the list.
    fn key(&self, gid: &Digest) -> usize {
        let mut found = self.keys.len();
        for a in 0..self.keys.len() {
            if self.keys[a].s.g.gid == *gid {
                found = a;
            }
        }
        #[cfg(feature = "trial-rows")]
        let found = crate::hooks::slipped(found, self.keys.len());
        found
    }
    /// Admits an account for the life of the process. The host bounds their number.
    pub fn admit(&mut self, account: &Account) {
        if self.account(account) == self.accounts.len() {
            self.accounts.push(*account);
        }
    }
    /// Takes up a key at a date, in seconds since 1970, that the host reads now. All its credits start at 0. If the
    /// date is 0 or the process holds a key of this name, nothing changes and the call gives false.
    pub fn take_up(&mut self, s: Signer, date: u64) -> bool {
        if date == 0 || self.key(&s.g.gid) < self.keys.len() {
            return false;
        }
        let (sets, rests, checks) = (Vec::new(), Vec::new(), Wiped::new([0; KEPT]));
        self.keys.push(Held { s, date, credits: Vec::new(), sets, rests, checks, next: 0 });
        true
    }
    /// The key of a name, if the process holds it.
    pub fn signer(&self, gid: &Digest) -> Option<&Signer> {
        let a = self.key(gid);
        if a < self.keys.len() { Some(&self.keys[a].s) } else { None }
    }
    /// The group of a key that the process holds.
    pub fn group(&self, gid: &Digest) -> Option<&Group> {
        Some(self.signer(gid)?.group())
    }
    /// The credit of an account under a key, which is public.
    pub fn credit(&self, gid: &Digest, account: &Account) -> u64 {
        let (a, b) = (self.key(gid), self.account(account));
        if a < self.keys.len() && b < self.keys[a].credits.len() { self.keys[a].credits[b] } else { 0 }
    }
    /// The seat of the key at place a: the names, the date at which the key was taken up, and the party.
    fn seat_at(&self, a: usize) -> [u8; SEAT] {
        let mut out = [0; SEAT];
        out[..NAMES].copy_from_slice(&self.names);
        out[NAMES..NAMES + 8].copy_from_slice(&self.keys[a].date.to_le_bytes());
        out[NAMES + 8..].copy_from_slice(&self.keys[a].s.i.to_le_bytes());
        out
    }
    /// The seat of a held key, which each of its states keeps.
    pub(crate) fn seat(&self, gid: &Digest) -> Result<[u8; SEAT], Abort> {
        let a = self.key(gid);
        if a < self.keys.len() { Ok(self.seat_at(a)) } else { Err(Abort::Refused) }
    }
    /// The key of a state that was made at this seat. A key that the place gives under another name is a fault.
    pub(crate) fn home(&self, seat: &[u8; SEAT], gid: &Digest, account: &Account) -> Result<&Signer, Abort> {
        if *seat == self.seat(gid)? && self.account(account) < self.accounts.len() {
            let a = self.key(gid);
            #[cfg(feature = "trial-rows")]
            let a = a ^ usize::from(crate::hooks::strikes() == 98);
            let s = &self.keys[a].s;
            if *black_box(&s.g.gid) == *gid { Ok(s) } else { Err(Abort::Fault) }
        } else {
            Err(Abort::Refused)
        }
    }
    /// The stamp of a Commit under a held key for an admitted account, which raises the count.
    pub(crate) fn stamp(&mut self, gid: &Digest, account: &Account) -> Result<Vec<u8>, Abort> {
        let a = self.key(gid);
        if a == self.keys.len() || self.account(account) == self.accounts.len() {
            return Err(Abort::Refused);
        }
        let mut out = self.made.to_le_bytes().to_vec();
        out.extend_from_slice(&self.keys[a].date.to_le_bytes());
        out.extend_from_slice(&self.names);
        self.made = self.made.wrapping_add(1);
        Ok(out)
    }
    /// The rest and the answering share of a held key for a set that passed (C1), from memory or from the store.
    pub(crate) fn formed(&mut self, gid: &Digest, set: Parties) -> Result<Formed, Abort> {
        let a = self.key(gid);
        #[cfg(feature = "trial-rows")]
        let a = a ^ usize::from(crate::hooks::strikes() == 99);
        let at = place_of(&self.keys[a].sets, set);
        if at < self.keys[a].sets.len() {
            return self.keys[a].kept(at, set, gid);
        }
        let x = match self.keys[a].s.form(set) {
            Ok(x) => x,
            Err(_) => return Err(Abort::Fault),
        };
        if *black_box(&self.keys[a].s.g.gid) != *gid {
            return Err(Abort::Fault);
        }
        self.keys[a].keep(set, x.copy(), check_of(set, gid, &x));
        Ok(x)
    }
    fn set(&mut self, gid: &Digest, account: &Account, credit: u64) {
        let (a, b) = (self.key(gid), self.account(account));
        if self.keys[a].credits.len() <= b {
            self.keys[a].credits.resize(b + 1, 0);
        }
        self.keys[a].credits[b] = credit;
    }
    /// The rise at Open, for a state of this process.
    pub(crate) fn raise(&mut self, gid: &Digest, account: &Account) {
        let row = &self.keys[self.key(gid)].s.g.row;
        let (up, ceiling) = (self.credit(gid, account) + row.k as u64, row.ceiling);
        self.set(gid, account, if up < ceiling { up } else { ceiling });
    }
    /// (E1): whether the credit covers n responses. A key that the process does not hold has no price here.
    pub(crate) fn covers(&self, gid: &Digest, account: &Account, n: usize) -> bool {
        let a = self.key(gid);
        a == self.keys.len()
            || n as u128 * u128::from(self.keys[a].s.g.row.price) <= u128::from(self.credit(gid, account))
    }
    /// The charge for n responses, after (E1).
    pub(crate) fn charge(&mut self, gid: &Digest, account: &Account, n: usize) {
        let price = self.keys[self.key(gid)].s.g.row.price;
        self.set(gid, account, self.credit(gid, account) - n as u64 * price);
    }
}

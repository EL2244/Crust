//! A sample host for one process. It files states, replies, files and approvals, and meets the duties that lie in
//! memory. The transport, the clock, the source of fresh bytes and the application stay with its caller.
use crate::Abort;
use crate::Account;
use crate::Committed;
use crate::Digest;
use crate::File;
use crate::Flagged;
use crate::Opened;
use crate::Parties;
use crate::Process;
use crate::Refined;
use crate::Revealed;
use crate::Row;
use crate::Signer;
use crate::Stop;
use crate::frame::h;
use crate::group::Group;
use crate::process::SEAT;
use crate::wire;

/// The states lie in boxes, so that each place in the list of sessions takes at most one unset word from the stack.
enum State {
    Committed(Box<Committed>),
    Opened(Box<Opened>),
    Refined(Box<Refined>),
    Revealed(Box<Revealed>),
    Flagged(Box<Flagged>),
    Ended,
}
impl State {
    /// The step that the state waits for, or 0.
    fn waits_for(&self) -> u8 {
        match self {
            State::Committed(_) => wire::OPEN,
            State::Opened(_) => wire::REFINE,
            State::Refined(_) => wire::REVEAL,
            State::Revealed(_) => wire::SIGN,
            State::Flagged(_) => wire::RESPOND,
            State::Ended => 0,
        }
    }
    /// Whether the state waits for this file.
    fn needs(&self, file: &File) -> bool {
        match self {
            State::Opened(o) => *o.file() == *file.name(),
            _ => false,
        }
    }
}
/// What a step gives or gives back, as a state of the host.
trait Filed {
    fn state(self) -> State;
}
impl Filed for Committed {
    fn state(self) -> State {
        State::Committed(Box::new(self))
    }
}
impl Filed for Opened {
    fn state(self) -> State {
        State::Opened(Box::new(self))
    }
}
impl Filed for Refined {
    fn state(self) -> State {
        State::Refined(Box::new(self))
    }
}
impl Filed for Revealed {
    fn state(self) -> State {
        State::Revealed(Box::new(self))
    }
}
impl Filed for Flagged {
    fn state(self) -> State {
        State::Flagged(Box::new(self))
    }
}
/// A session: its state and the replies that left, each under the digest of its request.
struct Slot {
    account: Account,
    gid: Digest,
    cm: Digest,
    touched: u64,
    /// The set from Open on, and the digest of context and message from Reveal on.
    set: Parties,
    message: Option<Box<Digest>>,
    state: State,
    replies: Vec<(Digest, Vec<u8>)>,
}
/// The sessions that a call drops.
enum Gone {
    Message(Digest, Digest),
    Set(Digest, Parties),
    Handle(Account, Digest),
    Before(u64),
}
fn bound(message: &Option<Box<Digest>>, name: &Digest) -> bool {
    match message {
        Some(x) => **x == *name,
        None => false,
    }
}
impl Gone {
    fn spares(&self, s: &Slot) -> bool {
        match self {
            Gone::Message(gid, name) => !(s.gid == *gid && bound(&s.message, name)),
            Gone::Set(gid, set) => !(s.gid == *gid && s.set == *set),
            Gone::Handle(account, cm) => !(s.cm == *cm && s.account == *account),
            Gone::Before(before) => s.touched >= *before,
        }
    }
}
/// An approval of a context and a message under a key.
type Approval = (Digest, Vec<u8>, Vec<u8>);
/// did and tr of a key. A dealer can write the public key of another group into its record, so tr alone names no key.
type Key = [u8; 128];
/// A key, and the attempts that an account may still commit to under it.
type Ration = (Key, u64);
/// An admitted account, with a ration for each key that it may name, and its files.
struct Caller {
    account: Account,
    rations: Vec<Ration>,
    files: Vec<File>,
}
/// The bounds of a host.
#[derive(Clone, Copy)]
pub struct Limits {
    /// The accounts.
    pub accounts: usize,
    /// The sessions of one account, ended ones included until they expire.
    pub sessions: usize,
    /// The files of one account.
    pub files: usize,
    /// The bytes of a request.
    pub bytes: usize,
}

/// The host of one process.
pub struct Host {
    process: Process,
    limits: Limits,
    callers: Vec<Caller>,
    slots: Vec<Slot>,
    messages: Vec<Approval>,
    sets: Vec<(Digest, Parties)>,
    ended: bool,
}

/// The next state and the reply of a step, or the state that stays with a reply that is not stored, or the end.
enum Moved {
    On(State, Vec<u8>),
    Stays(State, Result<Vec<u8>, Abort>),
    Ended(Abort),
}
fn moved<N: Filed, S: Filed>(result: Result<(N, Vec<u8>), Stop<S>>) -> Moved {
    match result {
        Ok((next, reply)) => Moved::On(next.state(), reply),
        Err(Stop::Stranger(same)) => Moved::Stays(same.state(), Err(Abort::Refused)),
        Err(Stop::Wait(same, reply)) => Moved::Stays(same.state(), Ok(reply)),
        Err(Stop::Ended(why)) => Moved::Ended(why),
    }
}

fn message_name(ctx: &[u8], msg: &[u8]) -> Digest {
    h(b"filed").part(ctx).part(msg).public()
}
fn message_bound(row: &Row, request: &[u8]) -> Option<Box<Digest>> {
    let x = wire::message_named(row, request)?;
    Some(Box::new(message_name(&x.0, &x.1)))
}
/// The place at which a search stopped, if it lies in the list.
fn found(a: usize, len: usize) -> Result<usize, Abort> {
    if a < len { Ok(a) } else { Err(Abort::Refused) }
}
/// One turn of a pass that drops items. The items before place kept stay. If item a stays too, it joins them.
fn pass<T>(v: &mut [T], kept: usize, a: usize, stays: bool) -> usize {
    if !stays {
        return kept;
    }
    if kept < a {
        v.swap(kept, a);
    }
    kept + 1
}
fn is_file(f: &File, gid: &Digest, fd: &Digest) -> bool {
    *f.gid() == *gid && *f.name() == *fd
}
/// The place of a file, or the length of the list.
fn file_at(files: &[File], gid: &Digest, fd: &Digest) -> usize {
    let mut a = 0;
    while a < files.len() && !is_file(&files[a], gid, fd) {
        a += 1;
    }
    a
}
fn names(m: &Approval, gid: &Digest, ctx: &[u8], msg: &[u8]) -> bool {
    m.0 == *gid && m.1 == ctx && m.2 == msg
}
/// The place of an approval, or the length of the list.
fn approval_at(messages: &[Approval], gid: &Digest, ctx: &[u8], msg: &[u8]) -> usize {
    let mut a = 0;
    while a < messages.len() && !names(&messages[a], gid, ctx, msg) {
        a += 1;
    }
    a
}
fn is_set(s: &(Digest, Parties), gid: &Digest, set: Parties) -> bool {
    s.0 == *gid && s.1 == set
}
fn has_set(sets: &[(Digest, Parties)], gid: &Digest, set: Parties) -> bool {
    let mut a = 0;
    while a < sets.len() && !is_set(&sets[a], gid, set) {
        a += 1;
    }
    a < sets.len()
}
fn key_of(g: &Group) -> Key {
    let mut out = [0; 128];
    out[..64].copy_from_slice(&g.did);
    out[64..].copy_from_slice(&g.tr);
    out
}
/// The place of the ration under a key, or the length of the list.
fn ration_at(rations: &[Ration], key: &Key) -> usize {
    let mut a = 0;
    while a < rations.len() && rations[a].0 != *key {
        a += 1;
    }
    a
}
/// Sets the ration under a key.
fn put_ration(rations: &mut Vec<Ration>, key: &Key, attempts: u64) {
    let at = ration_at(rations, key);
    if at < rations.len() {
        rations[at] = (*key, attempts);
    } else {
        rations.push((*key, attempts));
    }
}
/// The date in a seat, at which the process took up the key.
fn date(seat: &[u8; SEAT]) -> u64 {
    let mut out = [0; 8];
    out.copy_from_slice(&seat[SEAT - 10..SEAT - 2]);
    u64::from_le_bytes(out)
}
fn faulted(reply: &Result<Vec<u8>, Abort>) -> bool {
    matches!(reply, Err(Abort::Fault))
}
/// The place of the reply under a digest, or the length of the list.
fn reply_at(replies: &[(Digest, Vec<u8>)], filed: &Digest) -> usize {
    let mut a = 0;
    while a < replies.len() && replies[a].0 != *filed {
        a += 1;
    }
    a
}
fn holds(s: &Slot, account: &Account, filed: &Digest) -> bool {
    s.account == *account && reply_at(&s.replies, filed) < s.replies.len()
}
fn awaits(s: &Slot, account: &Account, file: &File) -> bool {
    s.account == *account && s.state.needs(file)
}
fn waits(s: &Slot, account: &Account, name: &Digest, step: u8) -> bool {
    s.cm == *name && s.account == *account && s.state.waits_for() == step
}

impl Host {
    /// The host of a new process, with the names of Process::new.
    pub fn new(machine: &[u8; 32], process: &[u8; 32], limits: Limits) -> Self {
        let process = Process::new(machine, process);
        Self {
            process,
            limits,
            callers: Vec::new(),
            slots: Vec::new(),
            messages: Vec::new(),
            sets: Vec::new(),
            ended: false,
        }
    }
    /// The process.
    pub fn process(&self) -> &Process {
        &self.process
    }
    /// Takes up a key, as Process::take_up. No request starts this.
    pub fn take_up(&mut self, s: Signer, date: u64) -> bool {
        !self.ended && self.process.take_up(s, date)
    }
    fn caller(&self, account: &Account) -> Result<usize, Abort> {
        let mut a = 0;
        while a < self.callers.len() && self.callers[a].account != *account {
            a += 1;
        }
        found(a, self.callers.len())
    }
    /// Admits an account with no ration, if the list has room. Only a fault drops accounts.
    pub fn admit(&mut self, account: &Account) -> Result<(), Abort> {
        if self.caller(account).is_ok() {
            return Ok(());
        }
        if self.callers.len() >= self.limits.accounts {
            return Err(Abort::Refused);
        }
        self.callers.push(Caller { account: *account, rations: Vec::new(), files: Vec::new() });
        self.process.admit(account);
        Ok(())
    }
    /// Sets the attempts that an account may commit to from now on under a held key, and lets it name this key. Names
    /// of one public key under one description share the ration. The caller grants at a rate that keeps the sum over
    /// all accounts, all processes and the life of the key within the count that the row is sized for.
    pub fn grant(&mut self, account: &Account, gid: &Digest, attempts: u64) -> Result<(), Abort> {
        let a = self.caller(account)?;
        let key = key_of(self.process.group(gid).ok_or(Abort::Refused)?);
        put_ration(&mut self.callers[a].rations, &key, attempts);
        Ok(())
    }
    /// The ration of the account at place a under a key, if it has had a grant under it.
    fn ration(&self, a: usize, key: &Key) -> Result<u64, Abort> {
        let rations = &self.callers[a].rations;
        let at = found(ration_at(rations, key), rations.len())?;
        Ok(rations[at].1)
    }
    /// Installs a file for a held key on behalf of an account that has had a grant under it, and gives its name. If the
    /// account's files are at their bound, the oldest one that no session waits for leaves.
    pub fn install(&mut self, account: &Account, gid: &Digest, bytes: &[u8]) -> Result<Digest, Abort> {
        let a = self.caller(account)?;
        let g = self.process.group(gid).ok_or(Abort::Refused)?;
        self.ration(a, &key_of(g))?;
        let file = File::install(g, bytes)?;
        let fd = *file.name();
        if self.file(a, gid, &fd).is_err() {
            if self.callers[a].files.len() >= self.limits.files {
                let free = self.free(account, &self.callers[a].files)?;
                self.callers[a].files.remove(free);
            }
            self.callers[a].files.push(file);
        }
        Ok(fd)
    }
    fn awaited(&self, account: &Account, file: &File) -> bool {
        let mut a = 0;
        while a < self.slots.len() && !awaits(&self.slots[a], account, file) {
            a += 1;
        }
        a < self.slots.len()
    }
    /// The place of the first file that no session of the account waits for.
    fn free(&self, account: &Account, files: &[File]) -> Result<usize, Abort> {
        let mut a = 0;
        while a < files.len() && self.awaited(account, &files[a]) {
            a += 1;
        }
        found(a, files.len())
    }
    fn file(&self, a: usize, gid: &Digest, fd: &Digest) -> Result<usize, Abort> {
        found(file_at(&self.callers[a].files, gid, fd), self.callers[a].files.len())
    }
    /// Drops sessions with their states and replies. The others keep their order.
    fn drop_slots(&mut self, gone: Gone) {
        let mut kept = 0;
        for a in 0..self.slots.len() {
            let stays = gone.spares(&self.slots[a]);
            kept = pass(&mut self.slots, kept, a, stays);
        }
        self.slots.truncate(kept);
    }
    /// Files the application's approval of a context and a message under a key. Here and in each call that names a key,
    /// the caller takes gid from a signer that it loaded on the description that it means (of several, the one that the
    /// group names), and never from the group's word alone.
    pub fn approve_message(&mut self, gid: &Digest, ctx: &[u8], msg: &[u8]) {
        self.messages.push((*gid, ctx.to_vec(), msg.to_vec()));
    }
    /// Drops this approval, and each session that is bound to it.
    pub fn withdraw_message(&mut self, gid: &Digest, ctx: &[u8], msg: &[u8]) {
        self.drop_slots(Gone::Message(*gid, message_name(ctx, msg)));
        let mut kept = 0;
        for a in 0..self.messages.len() {
            let stays = !names(&self.messages[a], gid, ctx, msg);
            kept = pass(&mut self.messages, kept, a, stays);
        }
        self.messages.truncate(kept);
    }
    /// Files the application's approval of a signer set under a key. A fixed set needs one too.
    pub fn approve_set(&mut self, gid: &Digest, set: Parties) {
        if !has_set(&self.sets, gid, set) {
            self.sets.push((*gid, set));
        }
    }
    /// Drops this approval, and each session of this set.
    pub fn withdraw_set(&mut self, gid: &Digest, set: Parties) {
        self.drop_slots(Gone::Set(*gid, set));
        let mut kept = 0;
        for a in 0..self.sets.len() {
            let stays = !is_set(&self.sets[a], gid, set);
            kept = pass(&mut self.sets, kept, a, stays);
        }
        self.sets.truncate(kept);
    }
    /// The sessions of an account.
    pub fn sessions(&self, account: &Account) -> usize {
        let mut count = 0;
        for a in 0..self.slots.len() {
            if self.slots[a].account == *account {
                count += 1;
            }
        }
        count
    }
    /// Expire on a request: drops the session of a handle with its replies, if the caller is its account.
    pub fn expire(&mut self, account: &Account, cm: &Digest) {
        self.drop_slots(Gone::Handle(*account, *cm));
    }
    /// Expire on the word of the host: drops each session whose last step lies before this time.
    pub fn sweep(&mut self, before: u64) {
        self.drop_slots(Gone::Before(before));
    }

    /// Answers a request of the account that the transport names. fresh holds 48 bytes that the party has drawn, and
    /// only a new Commit reads them. now is the date in seconds, on the clock that gave the dates of take_up.
    pub fn request(
        &mut self,
        account: &Account,
        fresh: &[u8; 48],
        now: u64,
        request: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let a = self.caller(account)?;
        let (step, name) = wire::head(request).ok_or(Abort::Malformed)?;
        if request.len() > self.limits.bytes {
            return Err(Abort::Malformed);
        }
        let filed: Digest = h(b"filed").part(request).public();
        if let Some(reply) = self.stored(account, &filed) {
            return Ok(reply);
        }
        if step == wire::COMMIT {
            let reply = self.commit(a, &name, fresh, now, request, filed);
            if faulted(&reply) {
                self.end();
            }
            return reply;
        }
        let at = self.waiting(account, &name, step)?;
        let state = core::mem::replace(&mut self.slots[at].state, State::Ended);
        let gid = self.slots[at].gid;
        let (state, reply) = match self.step(a, &gid, state, request) {
            Moved::On(state, reply) => {
                self.slots[at].replies.push((filed, reply.clone()));
                self.slots[at].touched = now;
                self.note(at, step, request);
                (state, Ok(reply))
            }
            Moved::Stays(state, reply) => (state, reply),
            Moved::Ended(why) => (State::Ended, Err(why)),
        };
        self.slots[at].state = state;
        if faulted(&reply) {
            self.end();
        }
        reply
    }
    /// The first reply that a session of the account has stored under a digest.
    fn stored(&self, account: &Account, filed: &Digest) -> Option<Vec<u8>> {
        let mut a = 0;
        while a < self.slots.len() && !holds(&self.slots[a], account, filed) {
            a += 1;
        }
        if a == self.slots.len() {
            return None;
        }
        let replies = &self.slots[a].replies;
        Some(replies[reply_at(replies, filed)].1.clone())
    }
    /// The place of the first session of the account that has this handle and waits for this step.
    fn waiting(&self, account: &Account, name: &Digest, step: u8) -> Result<usize, Abort> {
        let mut a = 0;
        while a < self.slots.len() && !waits(&self.slots[a], account, name, step) {
            a += 1;
        }
        found(a, self.slots.len())
    }
    /// Keeps the set of an Open and the message of a Reveal that passed.
    fn note(&mut self, at: usize, step: u8, request: &[u8]) {
        let Some(g) = self.process.group(&self.slots[at].gid) else { return };
        if step == wire::OPEN {
            self.slots[at].set = wire::set_named(g.row(), request).unwrap_or(0);
        } else if step == wire::REVEAL {
            self.slots[at].message = message_bound(g.row(), request);
        }
    }
    /// Ends the process after a fault: keys, credits, states, replies and accounts are gone, and no request is served again.
    fn end(&mut self) {
        (self.process, self.limits.accounts) = (Process::new(&[0; 32], &[0; 32]), 0);
        (self.callers, self.slots, self.ended) = (Vec::new(), Vec::new(), true);
    }
    /// Whether a fault in a step has ended the process. The caller then ends all other processes of the party and keeps
    /// a lasting mark, which only a person clears, once a sound copy loads on a sound build.
    pub fn ended(&self) -> bool {
        self.ended
    }
    /// Commit needs a later second than the date of the key, room and a ration under the key, which it spends before it
    /// draws. Each Open follows one Commit, so the ration bounds both.
    fn commit(
        &mut self,
        a: usize,
        gid: &Digest,
        fresh: &[u8; 48],
        now: u64,
        request: &[u8],
        filed: Digest,
    ) -> Result<Vec<u8>, Abort> {
        let account = self.callers[a].account;
        let g = self.process.group(gid).ok_or(Abort::Refused)?;
        let (attempts, key) = (g.row().k as u64, key_of(g));
        let ration = self.ration(a, &key)?;
        if now <= date(&self.process.seat(gid)?) {
            return Err(Abort::Refused);
        }
        if self.sessions(&account) >= self.limits.sessions || ration < attempts {
            return Err(Abort::Refused);
        }
        put_ration(&mut self.callers[a].rations, &key, ration - attempts);
        let (state, reply) = self.process.commit(&account, fresh, request)?;
        let (cm, replies) = (*state.handle(), vec![(filed, reply.clone())]);
        self.slots.push(Slot {
            account,
            gid: *gid,
            cm,
            touched: now,
            set: 0,
            message: None,
            state: State::Committed(Box::new(state)),
            replies,
        });
        Ok(reply)
    }
    /// The set that a request of Open names, if it is approved.
    fn approved_set(&self, gid: &Digest, request: &[u8]) -> Option<Parties> {
        let set = wire::set_named(self.process.group(gid)?.row(), request)?;
        if has_set(&self.sets, gid, set) { Some(set) } else { None }
    }
    /// The place of the file that a request of Open names.
    fn named_file(&self, a: usize, gid: &Digest, request: &[u8]) -> Option<usize> {
        self.file(a, gid, &wire::file_named(request)?).ok()
    }
    /// The place of the approval of the context and the message in a request of Reveal.
    fn approved_message(&self, gid: &Digest, request: &[u8]) -> Option<usize> {
        let x = wire::message_named(self.process.group(gid)?.row(), request)?;
        found(approval_at(&self.messages, gid, &x.0, &x.1), self.messages.len()).ok()
    }
    /// Open needs the file and an approval of the set. A lack leaves the state.
    fn open(&mut self, a: usize, gid: &Digest, state: Committed, request: &[u8]) -> Moved {
        let (set, file) = (self.approved_set(gid, request), self.named_file(a, gid, request));
        let (Some(set), Some(file)) = (set, file) else {
            return Moved::Stays(State::Committed(Box::new(state)), Err(Abort::Refused));
        };
        let caller = &self.callers[a];
        moved(state.open(&mut self.process, &caller.account, &caller.files[file], set, request))
    }
    /// Reveal needs an approval that was filed ahead. Else the state is erased.
    fn reveal(&self, account: &Account, gid: &Digest, state: Refined, request: &[u8]) -> Moved {
        match self.approved_message(gid, request) {
            Some(at) => {
                let m = &self.messages[at];
                moved(state.reveal(&self.process, account, &m.0, &m.1, &m.2, request))
            }
            None => Moved::Ended(Abort::Refused),
        }
    }
    fn step(&mut self, a: usize, gid: &Digest, state: State, request: &[u8]) -> Moved {
        let account = self.callers[a].account;
        match state {
            State::Committed(x) => self.open(a, gid, *x, request),
            State::Opened(x) => match self.file(a, gid, x.file()) {
                Ok(file) => moved(x.refine(&self.process, &account, &self.callers[a].files[file], request)),
                Err(why) => Moved::Ended(why),
            },
            State::Refined(x) => self.reveal(&account, gid, *x, request),
            State::Revealed(x) => moved(x.sign(&self.process, &account, request)),
            State::Flagged(x) => moved(x.respond(&mut self.process, &account, request)),
            State::Ended => Moved::Ended(Abort::Refused),
        }
    }
}

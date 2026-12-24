//! The coordinator for one set of signers. It holds no secret.
use crate::Abort;
use crate::answer;
use crate::answer::Statistic;
use crate::attempts;
use crate::deposits;
use crate::deposits::Both;
use crate::key::Group;
use crate::kits;
use crate::nonces;
use crate::order::Name;
use crate::order::Order;
use crate::order::Task;
use crate::party;
use crate::party::CLOSE;
use crate::party::ENTRY;
use crate::party::MOST_DROPPED;
use crate::party::MOST_ENTRIES;
use crate::party::MOST_HELD;
use crate::party::NEXT;
use crate::party::REPLY;
use crate::party::START;
use crate::pool::State;
use crate::pool::WHOLE;
use crate::profile::Kind;
use crate::profile::MOST_ATTEMPTS;
use crate::profile::Part;
use crate::release;
use crate::rule;
use crate::sign;
use crate::view::Limits;
use crate::view::View;
use mldsa::PublicKey;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::prime;
use seed_engine::program::Plan;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::wire;

/// A block or a nonce (part 0), which names a pool and has deposits in the first kind.
struct Known {
    name: Name,
    part: usize,
    state: State,
    pool: Option<Digest>,
    sums: Both,
}

/// A pool, with its free kits. Deposits stand beside them in the first kind.
struct Kits {
    name: Digest,
    sums: Both,
    free: Vec<(usize, Both)>,
}

struct Ready {
    batch: Digest,
    k: usize,
    names: Vec<Name>,
    difference: Vec<u32>,
}

/// An attempt in flight, with the reply to its last step once it is in.
struct Live {
    of: Ready,
    view: View,
    d: Digest,
    sent: usize,
    common: Vec<u8>,
    private: Vec<Vec<u8>>,
    /// The pool of its kit, and the deposits for the kit and for the nonce.
    pool: Digest,
    kit: Both,
    nonce: Both,
}

struct Work {
    relay: Relay,
    layout: Option<attempts::Layout>,
    order: Order,
}

/// Counts of what signing has used.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Attempts whose top was asked for.
    pub started: u64,
    /// Attempts started with none in flight or taken up from ahead, and those ahead whose top did not pass.
    pub tried: u64,
    /// Stages that opened.
    pub stages: u64,
    /// Kits that served.
    pub kits: u64,
    /// Nonces that were tested.
    pub nonces: u64,
    /// Releases that gave a short response.
    pub passed: u64,
    /// Void attempts.
    pub void: u64,
    /// Nonces and kits that were dropped with their pool.
    pub lost: (u64, u64),
}

/// What a batch shall make.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Want {
    /// Attempts.
    Attempts,
    /// Nonces.
    Nonces,
    /// Kits.
    Kits,
}

/// What follows a round of signing.
pub enum Turn {
    /// A message for each signer.
    Send(Vec<Vec<u8>>),
    /// The signature.
    Signed(Vec<u8>),
    /// A batch must run first. Then resume goes on.
    Empty(Want),
}

/// The coordinator's state.
pub struct Coordinator {
    group: Group,
    key: PublicKey,
    terms: Terms,
    limits: Limits,
    signers: Set,
    /// The turn of the dealers in the next batch of attempts.
    turn: usize,
    items: Vec<Known>,
    pools: Vec<Kits>,
    /// Items that helpers may still hold, and items that signers may still hold too.
    spent: Vec<Name>,
    dropped: Vec<Name>,
    /// How many of each the last call for salts listed.
    asked: (usize, usize),
    ready: Vec<Ready>,
    work: Option<Work>,
    message: Option<Message>,
    current: Option<Box<Live>>,
    ahead: Option<Box<Live>>,
    /// Whether the last message started the attempt ahead.
    ahead_due: bool,
    /// Whether the answers to the last message are still to come.
    waits: bool,
    closing: Vec<(Digest, usize)>,
    /// The attempts that the last message closed and the kit that it named, until its answers have passed.
    told: Vec<(Digest, usize)>,
    named: Option<Name>,
    /// Whether the next attempt starts one round ahead.
    pub look_ahead: bool,
    /// What signing has used so far.
    pub counts: Counts,
    /// A change of the common part of each reply to the top or to a stage.
    #[cfg(feature = "lab")]
    pub lie: Option<fn(usize, &mut [u8])>,
}

/// With no attempt ready or in flight, this many closes or more go out alone. Runs with no lost message leave two at
/// most.
const PILE: usize = 8;

/// The digest of the formatted message, and mu.
type Message = (Digest, [u8; 64]);
/// What a batch makes, with the layout of attempts and the plan.
type Planned = (Task, Option<attempts::Layout>, Plan);

fn head(out: &mut Vec<u8>, kind: u8, batch: &Digest, k: usize) {
    out.push(kind);
    out.extend_from_slice(&batch[..8]);
    out.push(k as u8);
}

/// Appends one entry to the message for each signer.
fn heads(out: &mut [Vec<u8>], kind: u8, batch: &Digest, k: usize) {
    for i in 0..out.len() {
        head(&mut out[i], kind, batch, k);
    }
}

/// The first names of a list, in ten bytes each.
fn listed(names: &[Name], most: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..if names.len() < most { names.len() } else { most } {
        out.extend_from_slice(&names[i].batch[..8]);
        out.extend_from_slice(&(names[i].index as u16).to_le_bytes());
    }
    out
}

/// Whether an item comes from this batch.
fn made_in(items: &[Known], batch: &Digest) -> bool {
    let mut out = false;
    for i in 0..items.len() {
        out |= items[i].name.batch == *batch;
    }
    out
}

/// Whether a ready attempt comes from this batch.
fn ready_in(ready: &[Ready], batch: &Digest) -> bool {
    let mut out = false;
    for i in 0..ready.len() {
        out |= ready[i].batch == *batch;
    }
    out
}

/// Whether an attempt in flight comes from this batch.
fn flies_in(live: &Option<Box<Live>>, batch: &Digest) -> bool {
    match live {
        Some(live) => live.of.batch == *batch,
        None => false,
    }
}

/// Whether there are count messages of len bytes each.
fn sized(messages: &[Vec<u8>], count: usize, len: usize) -> bool {
    let mut good = messages.len() == count;
    for i in 0..messages.len() {
        good &= messages[i].len() == len;
    }
    good
}

/// Whether a request may ask for this count. The layouts test the counts of nonces and kits.
fn counts(want: Want, count: usize) -> bool {
    count > 0 && (want != Want::Attempts || count <= MOST_ATTEMPTS)
}

/// Salts of 64 bytes each.
fn digests(salts: &[Vec<u8>]) -> Vec<Digest> {
    let mut out = vec![[0; 64]; salts.len()];
    for i in 0..salts.len() {
        out[i].copy_from_slice(&salts[i]);
    }
    out
}

fn lists(batches: &[Digest], batch: &Digest) -> bool {
    let mut out = false;
    for b in 0..batches.len() {
        out |= batches[b] == *batch;
    }
    out
}

/// The place of an item.
fn find(items: &[Known], name: &Name) -> Option<usize> {
    let mut out = None;
    for i in 0..items.len() {
        if items[i].name == *name {
            out = Some(i);
        }
    }
    out
}

fn set(items: &mut [Known], from: State, to: State) {
    for i in 0..items.len() {
        if items[i].state == from {
            items[i].state = to;
        }
    }
}

/// The last pool with a free kit, among those with this name if there is one.
fn stocked(pools: &[Kits], name: &Option<Digest>) -> Option<usize> {
    let mut out = None;
    for i in 0..pools.len() {
        if !pools[i].free.is_empty() && (name.is_none() || *name == Some(pools[i].name)) {
            out = Some(i);
        }
    }
    out
}

/// The place of a pool.
fn pool_of(pools: &[Kits], name: &Digest) -> Option<usize> {
    let mut out = None;
    for i in 0..pools.len() {
        if pools[i].name == *name {
            out = Some(i);
        }
    }
    out
}

/// Nonces of the first kind name the last pool. Used if there is none.
fn newest(pools: &[Kits], first: bool) -> Result<Option<Digest>, Abort> {
    if !first {
        Ok(None)
    } else if pools.is_empty() {
        Err(Abort::Used)
    } else {
        Ok(Some(pools[pools.len() - 1].name))
    }
}

/// The nonces that name a pool.
fn naming(items: &[Known], pool: &Digest) -> usize {
    let mut count = 0;
    for i in 0..items.len() {
        count += (items[i].pool == Some(*pool)) as usize;
    }
    count
}

fn free_nonces(items: &[Known]) -> usize {
    let mut count = 0;
    for i in 0..items.len() {
        count += (items[i].part == 0 && items[i].state == State::Free) as usize;
    }
    count
}

/// Whether the last pool keeps two kits for each nonce that names it, and for this many more.
fn room(pools: &[Kits], items: &[Known], nonces: usize) -> bool {
    if pools.is_empty() {
        return false;
    }
    let last = &pools[pools.len() - 1];
    last.free.len() >= 2 * (naming(items, &last.name) + nonces)
}

/// Whether an item is a free nonce whose pool has no kit left.
fn stranded(item: &Known, pools: &[Kits]) -> bool {
    item.state == State::Free && item.pool.is_some() && stocked(pools, &item.pool).is_none()
}

/// Drops these nonces, and counts them.
fn drop_stranded(items: &mut Vec<Known>, pools: &[Kits], dropped: &mut Vec<Name>) -> u64 {
    let (mut at, mut count) = (0, 0);
    while at < items.len() {
        if stranded(&items[at], pools) {
            dropped.push(items.swap_remove(at).name);
            count += 1;
        } else {
            at += 1;
        }
    }
    count
}

/// Whether a pool has no further use. The pool of the attempt in flight stays.
fn idle(pool: &Kits, items: &[Known], used: &Option<Digest>, first: bool) -> bool {
    if *used == Some(pool.name) {
        false
    } else if first {
        naming(items, &pool.name) == 0
    } else {
        pool.free.is_empty()
    }
}

/// Drops these pools but the last one, and counts their kits.
fn drop_idle(
    pools: &mut Vec<Kits>,
    items: &[Known],
    used: &Option<Digest>,
    first: bool,
    dropped: &mut Vec<Name>,
) -> u64 {
    let (mut at, mut count) = (0, 0);
    while at + 1 < pools.len() {
        if idle(&pools[at], items, used, first) {
            let pool = pools.remove(at);
            count += pool.free.len() as u64;
            dropped.push(Name { batch: pool.name, index: WHOLE });
        } else {
            at += 1;
        }
    }
    count
}

/// Locks the first free items of a part, at most count, lists their batches and gives their names.
fn carry(items: &mut [Known], batches: &mut Vec<Digest>, part: usize, count: usize) -> Vec<Name> {
    let mut names = Vec::new();
    for i in 0..items.len() {
        let (name, free) = (items[i].name, items[i].part == part && items[i].state == State::Free);
        let listed = lists(batches, &name.batch);
        if names.len() < count && free && (listed || batches.len() < 255) {
            if !listed {
                batches.push(name.batch);
            }
            names.push(name);
            items[i].state = State::Locked;
        }
    }
    names
}

/// The names of all parts, part by part. One byte counts the listed batches, so nonces come first.
fn carried(items: &mut [Known], parts: usize, count: usize) -> Vec<Vec<Name>> {
    let (mut out, mut batches) = (Vec::new(), Vec::new());
    for part in 0..parts {
        out.push(carry(items, &mut batches, part, count));
    }
    out
}

/// The names of attempt k, with None for a new block.
fn row(columns: &[Vec<Name>], k: usize) -> Vec<Option<Name>> {
    let mut out = Vec::new();
    for part in 0..columns.len() {
        out.push(if k < columns[part].len() { Some(columns[part][k]) } else { None });
    }
    out
}

fn rows(columns: &[Vec<Name>], count: usize) -> Vec<Vec<Option<Name>>> {
    let mut out = Vec::new();
    for k in 0..count {
        out.push(row(columns, k));
    }
    out
}

/// The answers of the first count of these holders.
fn answers_of(answers: &[Vec<u8>], holders: &[usize], count: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for i in 0..count {
        out.push(answers[holders[i]].clone());
    }
    out
}

/// Takes the last sums, or none.
fn last(sums: &mut Vec<Both>) -> Both {
    match sums.pop() {
        Some(x) => x,
        None => Both::default(),
    }
}

/// Holds the nonces of a batch, the last one first.
fn hold_nonces(
    items: &mut Vec<Known>,
    batch: &Digest,
    count: usize,
    pool: Option<Digest>,
    sums: &mut Vec<Both>,
) {
    for i in 0..count {
        let name = Name { batch: *batch, index: count - 1 - i };
        items.push(Known { name, part: 0, state: State::Free, pool, sums: last(sums) });
    }
}

/// A new pool, which lists its last kit first.
fn new_pool(batch: &Digest, count: usize, sums: &mut Vec<Both>) -> Kits {
    let mut free = Vec::with_capacity(count);
    for i in 0..count {
        free.push((count - 1 - i, last(sums)));
    }
    Kits { name: *batch, sums: last(sums), free }
}

/// Takes an item out, if it is known, and lists its name.
fn remove(items: &mut Vec<Known>, name: &Name, list: &mut Vec<Name>) {
    if let Some(at) = find(items, name) {
        list.push(items.swap_remove(at).name);
    }
}

/// Takes the locked items out, and lists their names.
fn remove_locked(items: &mut Vec<Known>, list: &mut Vec<Name>) {
    let mut at = 0;
    while at < items.len() {
        if items[at].state == State::Locked {
            list.push(items.swap_remove(at).name);
        } else {
            at += 1;
        }
    }
}

/// Holds a part of attempt k, and binds it. The blocks of a void attempt are spent.
fn hold(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    batch: &Digest,
    names: &[Option<Name>],
    void: bool,
    k: usize,
    part: usize,
) -> Name {
    let (stages, old) = (names.len() - 1, names[part]);
    let name = old.unwrap_or(Name { batch: *batch, index: (k * stages + part).max(1) - 1 });
    if old.is_none() {
        items.push(Known { name, part, state: State::Free, pool: None, sums: Both::default() });
    }
    if void && part > 0 {
        remove(items, &name, spent);
    } else if let Some(at) = find(items, &name) {
        items[at].state = if void { State::Free } else { State::Bound(*batch, k) };
    }
    name
}

/// Holds all parts of attempt k, and gives their names.
fn hold_parts(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    batch: &Digest,
    names: &[Option<Name>],
    void: bool,
    k: usize,
) -> Vec<Name> {
    let mut out = Vec::new();
    for part in 0..names.len() {
        out.push(hold(items, spent, batch, names, void, k, part));
    }
    out
}

/// Holds all items of a batch of attempts that passed, and gives the attempts that are not void.
fn hold_all(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    batch: &Digest,
    order: &[Vec<Option<Name>>],
    seen: &mut [(bool, Vec<u32>)],
) -> Vec<Ready> {
    let mut new = Vec::new();
    for k in 0..order.len() {
        let void = seen[k].0;
        let names = hold_parts(items, spent, batch, &order[k], void, k);
        if !void {
            let difference = core::mem::take(&mut seen[k].1);
            new.push(Ready { batch: *batch, k, names, difference });
        }
    }
    new
}

/// Moves all attempts to the end of another list, the last one first.
fn pour(from: &mut Vec<Ready>, to: &mut Vec<Ready>) {
    while let Some(ready) = from.pop() {
        to.push(ready);
    }
}

/// Lists all that a batch makes: count items, and a pool with its kits.
fn list_made(dropped: &mut Vec<Name>, batch: &Digest, count: usize) {
    for index in 0..count {
        dropped.push(Name { batch: *batch, index });
    }
    dropped.push(Name { batch: *batch, index: WHOLE });
}

/// The blocks and nonces that a batch may make.
fn made(task: &Task, stages: usize) -> usize {
    match task {
        Task::Attempts(_, names) => stages * names.len(),
        Task::Nonces(count, _) => *count,
        Task::Kits(_) => 0,
    }
}

/// Appends the entries that close attempts, notes them in told, and leaves room for four more.
fn closes(out: &mut [Vec<u8>], closing: &mut Vec<(Digest, usize)>, told: &mut Vec<(Digest, usize)>) {
    while out[0].len() < ENTRY * (MOST_ENTRIES - 4)
        && let Some((batch, k)) = closing.pop()
    {
        heads(out, CLOSE, &batch, k);
        told.push((batch, k));
    }
}

/// Appends the reply to the last step, and the call for the next one.
fn replies(out: &mut [Vec<u8>], live: &Live) {
    for i in 0..out.len() {
        head(&mut out[i], REPLY, &live.of.batch, live.of.k);
        out[i].extend_from_slice(&live.common);
        if !live.private.is_empty() {
            out[i].extend_from_slice(&live.private[i]);
        }
        head(&mut out[i], NEXT, &live.of.batch, live.of.k);
    }
}

fn append(out: &mut [Vec<u8>], bytes: &[u8]) {
    for i in 0..out.len() {
        out[i].extend_from_slice(bytes);
    }
}

/// The pool that gives the kit of an attempt.
fn source(items: &[Known], pools: &[Kits], live: &Live) -> Option<usize> {
    let at = find(items, &live.of.names[0])?;
    stocked(pools, &items[at].pool)
}

/// Takes a free kit for an attempt, with its deposits.
fn draw_kit(items: &[Known], pools: &mut [Kits], live: &Live) -> Option<(Name, Both)> {
    let at = source(items, pools, live)?;
    let (index, sums) = pools[at].free.pop()?;
    Some((Name { batch: pools[at].name, index }, sums))
}

/// Counts the item of the step that is asked for as spent, and keeps its deposits.
fn spend(items: &mut Vec<Known>, spent: &mut Vec<Name>, live: &mut Live, stages: usize) {
    if let Some(at) = find(items, &live.of.names[live.sent % (stages + 1)]) {
        let item = items.swap_remove(at);
        if item.part > 0 {
            spent.push(item.name);
        }
        live.nonce = item.sums;
    }
}

/// Lists the names that no item bears any more.
fn gone(items: &[Known], names: &[Name], list: &mut Vec<Name>) {
    for i in 0..names.len() {
        if find(items, &names[i]).is_none() {
            list.push(names[i]);
        }
    }
}

/// The pools among listed names.
fn wholes(names: &[Name]) -> usize {
    let mut count = 0;
    for i in 0..names.len() {
        count += (names[i].index == WHOLE) as usize;
    }
    count
}

/// The free kits of all pools.
fn kits_left(pools: &[Kits]) -> usize {
    let mut count = 0;
    for i in 0..pools.len() {
        count += pools[i].free.len();
    }
    count
}

/// Bytes that signer j sends for a step.
fn sent(limits: &Limits, parts: &[Part], step: usize, j: usize) -> usize {
    let p = &limits.profile;
    if p.kind == Kind::Second || step <= p.cores.stages {
        limits.sent_bytes(parts, step, j)
    } else if step == p.cores.stages + 1 {
        answer::OPEN
    } else {
        answer::answer_bytes(p.t)
    }
}

/// For each signer, the bytes for the step in flight and those for the top of the attempt ahead, if it is due.
fn lengths(limits: &Limits, live: &Live, due: bool, signers: &[usize]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for j in 0..signers.len() {
        let second = due as usize * limits.sent_bytes(&live.view.parts, 0, signers[j]);
        out.push((sent(limits, &live.view.parts, live.sent, signers[j]), second));
    }
    out
}

/// Whether each answer has the length of its two parts.
fn fit(answers: &[Vec<u8>], lengths: &[(usize, usize)]) -> bool {
    if answers.len() != lengths.len() {
        return false;
    }
    let mut good = true;
    for j in 0..answers.len() {
        good &= answers[j].len() == lengths[j].0 + lengths[j].1;
    }
    good
}

/// The two parts of each answer.
fn cut(answers: &[Vec<u8>], lengths: &[(usize, usize)]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (mut own, mut more) = (Vec::new(), Vec::new());
    for j in 0..answers.len() {
        own.push(answers[j][..lengths[j].0].to_vec());
        more.push(answers[j][lengths[j].0..].to_vec());
    }
    (own, more)
}

fn xor(sum: &mut [u8], part: &[u8]) {
    for i in 0..sum.len() {
        sum[i] ^= part[i];
    }
}

/// Adds the tops of the blocks that signer j opens.
fn add_top(top: &mut [u8], limits: &Limits, parts: &[Part], j: usize, answer: &[u8]) {
    let (mut at, mut to) = (0, 0);
    for b in 0..parts.len() {
        let size = limits.top_bytes(&parts[b]);
        if (parts[b].2 >> j) & 1 == 1 {
            xor(&mut top[to..to + size], &answer[at..at + size]);
            at += size;
        }
        to += size;
    }
}

/// The reply to the top.
fn tops(limits: &Limits, parts: &[Part], signers: &[usize], answers: &[Vec<u8>]) -> Vec<u8> {
    let mut top = vec![0u8; limits.reply_bytes(parts, 0)];
    for j in 0..answers.len() {
        add_top(&mut top, limits, parts, signers[j], &answers[j]);
    }
    top
}

/// The places of a stage that signer j opens.
fn opens(parts: &[Part], j: usize) -> usize {
    let mut places = 0;
    for b in 0..parts.len() {
        places += ((parts[b].2 >> j) & 1) as usize * parts[b].1;
    }
    places
}

fn add(sum: &mut [u32], part: &[u32]) {
    for i in 0..sum.len() {
        sum[i] = ring::add(sum[i], part[i]);
    }
}

/// Adds the residues of the blocks that signer j opens.
fn add_blocks(sums: &mut [u32], parts: &[Part], j: usize, answer: &[u8]) -> Result<(), Abort> {
    let places = opens(parts, j);
    let (values, mut at, mut to) = (wire::take_residues(&answer[..wire::bytes(places, 23)], places)?, 0, 0);
    for b in 0..parts.len() {
        let size = parts[b].1;
        if (parts[b].2 >> j) & 1 == 1 {
            add(&mut sums[to..to + size], &values[at..at + size]);
            at += size;
        }
        to += size;
    }
    Ok(())
}

/// The sums of a stage with n places, packed.
fn blocks(parts: &[Part], signers: &[usize], answers: &[Vec<u8>], n: usize) -> Result<Vec<u8>, Abort> {
    let (mut sums, mut good, mut out) = (vec![0; n], true, Vec::new());
    for j in 0..answers.len() {
        good &= add_blocks(&mut sums, parts, signers[j], &answers[j]).is_ok();
    }
    wire::put_values(&mut out, &sums, 23);
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// Adds the term of D that follows the blocks.
fn add_mask(d: &mut u64, parts: &[Part], j: usize, answer: &[u8]) -> Result<(), Abort> {
    let at = wire::bytes(opens(parts, j), 23);
    *d = prime::add(*d, prime::take(&answer[at..at + 7], 1)?[0]);
    Ok(())
}

/// D.
fn masked(parts: &[Part], signers: &[usize], answers: &[Vec<u8>]) -> Result<u64, Abort> {
    let (mut d, mut good) = (0, true);
    for j in 0..answers.len() {
        good &= add_mask(&mut d, parts, signers[j], &answers[j]).is_ok();
    }
    if good { Ok(d) } else { Err(Abort::Malformed) }
}

/// Adds a term of the two tags from its bytes.
fn add_tag(sums: &mut [(F, K)], v: usize, part: &[u8]) -> Result<(), Abort> {
    sums[v] = (sums[v].0.plus(&wire::take_f(&part[..32])?), sums[v].1.plus(&K::decode(&part[32..])));
    Ok(())
}

/// Adds the terms that signer number j sends toward the others, and says whether all are well formed.
fn add_tags(sums: &mut [(F, K)], j: usize, terms: &[u8]) -> bool {
    let mut good = true;
    for o in 0..sums.len() - 1 {
        let v = if o < j { o } else { o + 1 };
        good &= add_tag(sums, v, &terms[64 * o..]).is_ok();
    }
    good
}

/// The two private sums for each signer.
fn tags(parts: &[Part], signers: &[usize], answers: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let t = answers.len();
    let (mut sums, mut good, mut out) = (vec![(F::ZERO, K::ZERO); t], true, vec![Vec::new(); t]);
    for j in 0..t {
        let at = wire::bytes(opens(parts, signers[j]), 23) + 7;
        good &= add_tags(&mut sums, j, &answers[j][at..]);
    }
    for v in 0..t {
        wire::put_f(&mut out[v], &sums[v].0);
        sums[v].1.encode(&mut out[v]);
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

impl Coordinator {
    /// For a key, the terms of its set-up, and the signers. All holders prepare. Order if they do not fit.
    pub fn new(group: &Group, terms: &Terms, signers: Set) -> Result<Coordinator, Abort> {
        let roles = group.profile.roles(signers, (1 << group.profile.cores.n) - 1, 0);
        let key = PublicKey::with_matrix(mldsa::Set::MlDsa65, &group.pk, &group.a, &group.tr);
        if roles.is_none() || !group.profile.fits(terms) || group.holders != terms.holders {
            return Err(Abort::Order);
        }
        let Some(key) = key else { return Err(Abort::Order) };
        Ok(Coordinator {
            group: group.clone(),
            key,
            terms: *terms,
            limits: Limits::new(&group.profile),
            signers,
            turn: 0,
            items: Vec::new(),
            pools: Vec::new(),
            spent: Vec::new(),
            dropped: Vec::new(),
            asked: (0, 0),
            ready: Vec::new(),
            work: None,
            message: None,
            current: None,
            ahead: None,
            ahead_due: false,
            waits: false,
            closing: Vec::new(),
            told: Vec::new(),
            named: None,
            look_ahead: true,
            counts: Counts::default(),
            #[cfg(feature = "lab")]
            lie: None,
        })
    }

    fn first(&self) -> bool {
        self.group.profile.kind == Kind::First
    }

    /// The batch that must run before a batch of this many attempts, if batches of nonces have this size. In the first
    /// kind a pool keeps two kits for each nonce that names it.
    pub fn lacks(&mut self, attempts: usize, nonces: usize) -> Want {
        if self.message.is_none() {
            self.close_flights();
        }
        self.tidy();
        let (free, room) = (free_nonces(&self.items), room(&self.pools, &self.items, nonces));
        if free >= attempts {
            Want::Attempts
        } else if self.first() && !room {
            Want::Kits
        } else {
            Want::Nonces
        }
    }

    /// The pool of the attempt in flight.
    fn used(&self) -> Option<Digest> {
        match &self.current {
            Some(live) => Some(live.pool),
            None => None,
        }
    }

    /// Drops free nonces whose pool has no kit left, and idle pools other than the last one.
    fn tidy(&mut self) {
        let (used, first) = (self.used(), self.first());
        self.counts.lost.0 += drop_stranded(&mut self.items, &self.pools, &mut self.dropped);
        self.counts.lost.1 += drop_idle(&mut self.pools, &self.items, &used, first, &mut self.dropped);
    }

    /// The call for salts, for each holder. Helpers get the list of spent blocks, and all get the list of dropped items.
    /// The lists are forgotten once all salts are in.
    pub fn ask(&mut self) -> Vec<Vec<u8>> {
        let dropped = listed(&self.dropped, MOST_DROPPED / 2);
        let mut both = listed(&self.spent, MOST_DROPPED / 2);
        self.asked = (both.len() / 10, dropped.len() / 10);
        both.extend_from_slice(&dropped);
        let mut out = Vec::new();
        for j in 0..self.terms.n {
            out.push(if (self.signers >> j) & 1 == 1 { dropped.clone() } else { both.clone() });
        }
        out
    }

    /// Attempts take each free item that they can. Used if nonces are missing.
    fn plan_attempts(&mut self, count: usize, all: Set) -> Result<Planned, Abort> {
        let p = self.group.profile;
        let columns = carried(&mut self.items, 1 + p.cores.stages, count);
        if columns[0].len() < count {
            set(&mut self.items, State::Locked, State::Free);
            return Err(Abort::Used);
        }
        let (names, turn) = (rows(&columns, count), self.turn);
        let (layout, plan) = attempts::Layout::new(&p, &self.terms, (self.signers, all, turn), &names)?;
        self.turn = (turn + p.dealing()) % p.t;
        Ok((Task::Attempts(turn, names), Some(layout), plan))
    }

    fn plan_nonces(&self, count: usize, all: Set) -> Result<Planned, Abort> {
        let pool = newest(&self.pools, self.first())?;
        let plan = nonces::Layout::new(&self.limits, &self.terms, self.signers, all, count)?.1;
        Ok((Task::Nonces(count, pool), None, plan))
    }

    fn plan(&mut self, want: Want, count: usize, all: Set) -> Result<Planned, Abort> {
        match want {
            Want::Attempts => self.plan_attempts(count, all),
            Want::Nonces => self.plan_nonces(count, all),
            Want::Kits => {
                let plan = kits::plan(&self.group.profile, &self.terms, self.signers, all, count)?;
                Ok((Task::Kits(count), None, plan))
            }
        }
    }

    /// Whether a batch of this size can take a holder past MOST_HELD, by all that it may hold: items, pools, kits,
    /// attempts (two of them in flight), what is still to be listed or closed (a pool with all its kits), and the item
    /// and kit of a message whose answers are due. It does not see the items of other sets of signers.
    fn full(&self, want: Want, count: usize) -> bool {
        let lists = self.spent.len() + self.dropped.len() + kits::MOST * wholes(&self.dropped);
        let attempts = self.ready.len() + self.closing.len() + self.told.len() + 2;
        let kits = self.pools.len() + kits_left(&self.pools);
        let held = self.items.len() + lists + attempts + kits + 2 * self.waits as usize;
        let each = if want == Want::Attempts { 1 + self.group.profile.cores.stages } else { 1 };
        count > MOST_HELD || held + each * count + (want == Want::Kits) as usize > MOST_HELD
    }

    /// The request for a batch, from the salts of all holders. Order if, by full, it can take a holder past MOST_HELD.
    pub fn request(&mut self, want: Want, count: usize, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        if self.work.is_some() || !counts(want, count) {
            return Err(Abort::Order);
        }
        if !sized(salts, self.terms.n, 64) {
            return Err(Abort::Malformed);
        }
        self.spent = self.spent[self.asked.0..].to_vec();
        self.dropped = self.dropped[self.asked.1..].to_vec();
        self.asked = (0, 0);
        if self.full(want, count) {
            return Err(Abort::Order);
        }
        let all = (1 << self.terms.n) - 1;
        let (task, layout, plan) = self.plan(want, count, all)?;
        let order = Order { signers: self.signers, task };
        let (kid, setup, body, salts) = (self.group.kid, self.group.setup, order.encode(), digests(salts));
        let request = Request { kid, setup, preparers: all, outsiders: 0, body, salts };
        self.work = Some(Work { relay: Relay::new(plan, &request.name(&[])), layout, order });
        Ok(request.encode())
    }

    /// Takes the messages of all holders. It gives the replies, and whether they are those to Verdict. The caller then
    /// hands the answers of all holders to passed, or calls fail. An error fails the batch. Used at a last digest that
    /// it knows, which recorded salts and messages give. The items under this name then stay.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some(work) = &mut self.work else { return Err(Abort::Order) };
        match work.relay.round(messages) {
            Ok(replies) => {
                let (ended, batch) = (work.relay.ended(), work.relay.digest());
                if ended & self.knows(&batch) {
                    self.work = None;
                    self.fail();
                    return Err(Abort::Used);
                }
                Ok((replies, ended))
            }
            Err(why) => {
                self.fail();
                Err(why)
            }
        }
    }

    /// Whether an item, pool or attempt bears the name of this batch.
    fn knows(&self, batch: &Digest) -> bool {
        let flies = flies_in(&self.current, batch) | flies_in(&self.ahead, batch);
        let held = made_in(&self.items, batch) | pool_of(&self.pools, batch).is_some();
        held | ready_in(&self.ready, batch) | flies
    }

    /// Counts the batch as passed, from what all holders answered to Verdict: the deposits of the helpers, or nothing.
    /// An error fails the batch.
    pub fn passed(&mut self, answers: &[Vec<u8>]) -> Result<(), Abort> {
        match self.deposits(answers) {
            Ok(sums) => self.pass(sums),
            Err(why) => {
                self.fail();
                Err(why)
            }
        }
    }

    fn pass(&mut self, mut sums: Vec<Both>) -> Result<(), Abort> {
        let Some(work) = self.work.take() else { return Err(Abort::Order) };
        let batch = work.relay.digest();
        match &work.order.task {
            Task::Attempts(_, names) => {
                if let Some(layout) = &work.layout {
                    self.bind(&batch, names, attempts::seen(&self.group.profile, layout, &work.relay));
                }
            }
            Task::Nonces(count, pool) => hold_nonces(&mut self.items, &batch, *count, *pool, &mut sums),
            Task::Kits(count) => self.pools.push(new_pool(&batch, *count, &mut sums)),
        }
        Ok(())
    }

    /// The sums of the deposits for the batch in work, if it has ended.
    fn deposits(&self, answers: &[Vec<u8>]) -> Result<Vec<Both>, Abort> {
        let Some(work) = &self.work else { return Err(Abort::Order) };
        if !work.relay.ended() || answers.len() != self.terms.n {
            return Err(Abort::Order);
        }
        let t = self.group.profile.t;
        let sent = answers_of(answers, &members(!self.signers), self.terms.n - t);
        match &work.order.task {
            Task::Nonces(count, Some(_)) => deposits::nonce_sums(*count, &sent),
            Task::Kits(count) => {
                if self.first() {
                    deposits::pool_sums(t, *count, &sent)
                } else {
                    Ok(Vec::new())
                }
            }
            _ => Ok(Vec::new()),
        }
    }

    fn bind(&mut self, batch: &Digest, order: &[Vec<Option<Name>>], mut seen: Vec<(bool, Vec<u32>)>) {
        let mut new = hold_all(&mut self.items, &mut self.spent, batch, order, &mut seen);
        self.counts.void += (order.len() - new.len()) as u64;
        // Attempts start from the end of the list.
        let mut old = core::mem::take(&mut self.ready);
        pour(&mut new, &mut self.ready);
        self.ready.append(&mut old);
    }

    /// Counts the batch in work as failed. All holders are told to drop the items that it names or makes.
    pub fn fail(&mut self) {
        if let Some(work) = self.work.take()
            && work.relay.ended()
        {
            let count = made(&work.order.task, self.group.profile.cores.stages);
            list_made(&mut self.dropped, &work.relay.digest(), count);
        }
        remove_locked(&mut self.items, &mut self.dropped);
    }

    /// Forgets all items and attempts, as when all holders discard theirs.
    pub fn discard(&mut self) {
        (self.work, self.current, self.ahead, self.message) = (None, None, None, None);
        (self.items, self.pools, self.ready, self.closing) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        (self.spent, self.dropped, self.asked) = (Vec::new(), Vec::new(), (0, 0));
        (self.told, self.named, self.waits) = (Vec::new(), None, false);
    }

    fn close(&mut self, live: &Live) {
        set(&mut self.items, State::Bound(live.of.batch, live.of.k), State::Free);
        self.closing.push((live.of.batch, live.of.k));
    }

    /// Closes an attempt whose last message a signer may have missed or refused. All holders are told to drop what it
    /// has spent.
    fn cut(&mut self, live: &Live) {
        gone(&self.items, &live.of.names, &mut self.dropped);
        self.close(live);
    }

    /// After a message that a signer may have missed or refused, all holders are told to drop its kit, and its closes go
    /// out again.
    fn retell(&mut self) {
        if let Some(kit) = self.named.take() {
            self.dropped.push(kit);
        }
        self.closing.append(&mut self.told);
    }

    fn close_flights(&mut self) {
        self.retell();
        if let Some(live) = self.current.take() {
            self.cut(&live);
        }
        if let Some(live) = self.ahead.take() {
            self.close(&live);
        }
        self.waits = false;
    }

    /// Begins on a message, which the signers' callers approve. Malformed for a context above 255 bytes.
    pub fn begin(&mut self, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let Some(both) = party::digests(&self.group, ctx, message) else { return Err(Abort::Malformed) };
        self.close_flights();
        self.message = Some(both);
        self.go_on()
    }

    fn start(&mut self, message: &Message, out: &mut [Vec<u8>]) -> Option<Box<Live>> {
        let of = self.ready.pop()?;
        heads(out, START, &of.batch, of.k);
        self.counts.started += 1;
        let view = View::new(&self.limits, &of.difference, &message.1, self.signers);
        let d = sign::first(&self.limits, &of.batch, of.k, &message.0);
        let (common, private, kit, nonce) = (Vec::new(), Vec::new(), Both::default(), Both::default());
        Some(Box::new(Live { of, view, d, sent: 0, common, private, pool: [0; 64], kit, nonce }))
    }

    /// Takes up the attempt ahead if none is in flight, and says whether the attempt in flight waits for a kit. In the
    /// first kind only the pool of its nonce serves, so such an attempt is closed.
    fn settle(&mut self) -> bool {
        if self.current.is_none() && self.ahead.is_some() {
            self.current = self.ahead.take();
            self.counts.tried += 1;
        }
        let Some(live) = self.current.take() else { return false };
        let lacks = live.sent + 1 == self.group.profile.cores.stages
            && source(&self.items, &self.pools, &live).is_none();
        if lacks && self.first() {
            self.close(&live);
            return false;
        }
        self.current = Some(live);
        lacks
    }

    /// The next message of the signing in progress. If the answers to the last message have not come, it closes the
    /// attempts in flight first.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        if self.waits {
            self.close_flights();
        }
        self.go_on()
    }

    /// The next message when no answer is due.
    fn go_on(&mut self) -> Result<Turn, Abort> {
        let Some(message) = self.message else { return Err(Abort::Order) };
        (self.told, self.named) = (Vec::new(), None);
        // The second call serves the attempt ahead, once the first has closed the one in flight.
        if self.settle() || self.settle() {
            return Ok(Turn::Empty(Want::Kits));
        }
        match self.current.take() {
            Some(live) => Ok(Turn::Send(self.advance(&message, live))),
            None => Ok(self.open(&message)),
        }
    }

    /// With no attempt in flight, it starts the next one if it can. Else closes that have piled up go out alone.
    fn open(&mut self, message: &Message) -> Turn {
        if self.ready.is_empty() {
            return if self.closing.len() < PILE {
                Turn::Empty(Want::Attempts)
            } else {
                Turn::Send(self.closed())
            };
        }
        let mut out = self.closed();
        self.current = self.start(message, &mut out);
        self.counts.tried += 1;
        Turn::Send(out)
    }

    /// A message for each signer, which begins with the entries that close attempts.
    fn closed(&mut self) -> Vec<Vec<u8>> {
        let (mut out, mut told) = (vec![Vec::new(); self.group.profile.t], Vec::new());
        closes(&mut out, &mut self.closing, &mut told);
        (self.ahead_due, self.waits, self.told) = (false, true, told);
        out
    }

    /// Names the kit of the last stage.
    fn name_kit(&mut self, live: &mut Live, out: &mut [Vec<u8>]) {
        if let Some((name, sums)) = draw_kit(&self.items, &mut self.pools, live) {
            append(out, &listed(&[name], 1));
            (live.d, live.pool, live.kit) = (sign::named(&self.limits, &live.d, &name), name.batch, sums);
            self.named = Some(name);
            self.counts.kits += 1;
        }
    }

    /// Starts the attempt ahead, if there is none.
    fn look(&mut self, message: &Message, out: &mut [Vec<u8>]) {
        if self.look_ahead && self.ahead.is_none() {
            self.ahead = self.start(message, out);
            self.ahead_due = self.ahead.is_some();
        }
    }

    /// Sends the reply to the last step of an attempt, and asks for the next one.
    fn advance(&mut self, message: &Message, mut live: Box<Live>) -> Vec<Vec<u8>> {
        let (stages, mut out) = (self.group.profile.cores.stages, self.closed());
        replies(&mut out, &live);
        live.private.clear();
        live.sent += 1;
        if live.sent == stages {
            self.name_kit(&mut live, &mut out);
        }
        if live.sent <= stages + 1 && self.limits.holds(rule::SPEND) {
            spend(&mut self.items, &mut self.spent, &mut live, stages);
        }
        if live.sent <= stages {
            self.look(message, &mut out);
        }
        self.current = Some(live);
        out
    }

    /// The common part of the reply to the top or to a stage.
    fn common(&self, live: &Live, answers: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (c, signers) = (&self.group.profile.cores, members(self.signers));
        if live.sent == 0 {
            return Ok(tops(&self.limits, &live.view.parts, &signers, answers));
        }
        let mut out = blocks(&live.view.parts, &signers, answers, c.block())?;
        if live.sent == c.stages {
            wire::put_wide(&mut out, &[masked(&live.view.parts, &signers, answers)?], 49);
        }
        Ok(out)
    }

    /// Forms the reply to the top or to a stage, and says whether the attempt goes on.
    fn add(&self, live: &mut Live, answers: &[Vec<u8>]) -> Result<bool, Abort> {
        #[cfg(feature = "sealed")]
        let plain = crate::sealed::open(&self.limits, (self.signers, &live.d), live.sent, answers);
        #[cfg(feature = "sealed")]
        let answers = &plain[..];
        let common = self.common(live, answers)?;
        if live.sent == self.group.profile.cores.stages && self.first() {
            live.private = tags(&live.view.parts, &members(self.signers), answers)?;
        }
        self.show(live, common)
    }

    /// Takes the common part into the digest and the view.
    #[allow(unused_mut)]
    fn show(&self, live: &mut Live, mut common: Vec<u8>) -> Result<bool, Abort> {
        #[cfg(feature = "lab")]
        if let Some(lie) = self.lie {
            lie(live.sent, &mut common);
        }
        live.d = sign::next(&self.limits, &live.d, &common);
        live.common = common;
        Ok(live.view.take(&self.limits, live.sent, &live.common)? || !self.limits.holds(rule::CLOSE))
    }

    /// The signature that the responses give, if Verify accepts it.
    fn finish(&mut self, live: &Live, z: &[u32]) -> Option<Vec<u8>> {
        let (mut polys, mut sig) = ([[0; 256]; 5], vec![0; mldsa::Set::MlDsa65.sig_len()]);
        polys.as_flattened_mut().copy_from_slice(z);
        self.counts.passed += (ring::vector_norm(&polys, 5) < 1 << 21) as u64;
        let made = self.key.assemble_for(&live.view.c, &live.view.c_tilde, &polys, &live.view.w1, &mut sig);
        let (_, mu) = self.message?;
        if made && self.key.verify_mu(&mu, &sig) { Some(sig) } else { None }
    }

    /// The answers to closes alone, which are empty.
    fn heard(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        if !self.waits {
            return Err(Abort::Order);
        }
        if !sized(answers, self.group.profile.t, 0) {
            self.close_flights();
            return Err(Abort::Malformed);
        }
        self.waits = false;
        self.go_on()
    }

    /// Takes the answers of all signers. A missing or refused answer is never given as an empty one, which is the answer
    /// to closes alone. Order if no answer is due. Each other error closes both attempts in flight, and resume or begin
    /// may follow.
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let Some(mut live) = self.current.take() else { return self.heard(answers) };
        self.waits = false;
        match self.take(&mut live, answers) {
            Ok((_, Some(sig))) => {
                self.close(&live);
                (self.message, self.told, self.named) = (None, Vec::new(), None);
                Ok(Turn::Signed(sig))
            }
            Ok((true, None)) => {
                self.current = Some(live);
                self.go_on()
            }
            Ok((false, None)) => {
                self.close(&live);
                self.go_on()
            }
            Err(why) => {
                self.refuse(&live);
                Err(why)
            }
        }
    }

    /// Closes both attempts in flight, since a signer that refuses closes all of its own.
    fn refuse(&mut self, live: &Live) {
        self.retell();
        self.cut(live);
        if let Some(ahead) = self.ahead.take() {
            self.close(&ahead);
        }
    }

    /// Whether the attempt goes on, and the signature if it has given one.
    fn take(&mut self, live: &mut Live, answers: &[Vec<u8>]) -> Result<(bool, Option<Vec<u8>>), Abort> {
        let stages = self.group.profile.cores.stages;
        let lengths = lengths(&self.limits, live, self.ahead_due, &members(self.signers));
        if !fit(answers, &lengths) {
            return Err(Abort::Malformed);
        }
        let (own, more) = cut(answers, &lengths);
        if live.sent > stages {
            self.counts.nonces += (live.sent == stages + 1) as u64;
            return self.release(live, &own);
        }
        self.counts.stages += (live.sent > 0) as u64;
        let passes = self.add(live, &own)?;
        self.take_ahead(&more);
        Ok((passes, None))
    }

    /// Takes the answers to the top of the attempt ahead, if the last message asked for them.
    fn take_ahead(&mut self, answers: &[Vec<u8>]) {
        if self.ahead_due
            && let Some(mut ahead) = self.ahead.take()
        {
            if let Ok(true) = self.add(&mut ahead, answers) {
                self.ahead = Some(ahead);
            } else {
                self.counts.tried += 1;
                self.close(&ahead);
            }
        }
    }

    fn release(&mut self, live: &mut Live, own: &[Vec<u8>]) -> Result<(bool, Option<Vec<u8>>), Abort> {
        let p = self.group.profile;
        if p.kind == Kind::Second {
            let z = release::open(&self.limits, &live.d, self.signers, own)?;
            return Ok((false, self.finish(live, &z)));
        }
        if live.sent > p.cores.stages + 1 {
            let z = answer::answered(&self.limits, &live.d, &live.common, self.signers, &live.kit, own)?;
            return Ok((false, self.finish(live, &z)));
        }
        let Some(at) = pool_of(&self.pools, &live.pool) else { return Err(Abort::Used) };
        let t = Statistic::new(&self.limits, &live.view.c);
        live.common = answer::opened(&t, live.view.d, &self.pools[at].sums, &live.kit, &live.nonce, own)?;
        Ok((true, None))
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// Leaves rules out.
    pub fn leave_out(&mut self, rules: u64) {
        self.limits.without = rules;
    }

    /// Of the attempt in flight: its batch and number, the last step, the digest of its view, the view and its items.
    #[allow(clippy::type_complexity)]
    pub fn current(&self) -> Option<((Digest, usize), usize, Digest, &View, &[Name])> {
        self.current.as_ref().map(|x| ((x.of.batch, x.of.k), x.sent, x.d, &x.view, &x.of.names[..]))
    }

    /// The sums of the deposits for the kit of the attempt in flight.
    pub fn kit_sums(&self) -> Option<&Both> {
        self.current.as_ref().map(|x| &x.kit)
    }

    /// The names of the free items of a part, and of the free kits.
    pub fn free(&self, part: usize) -> (Vec<Name>, Vec<Name>) {
        let items = self.items.iter().filter(|x| x.part == part && x.state == State::Free).map(|x| x.name);
        let kits = self.pools.iter().flat_map(|p| p.free.iter().map(|x| Name { batch: p.name, index: x.0 }));
        (items.collect(), kits.collect())
    }

    /// The items of the ready attempts, the next one last.
    pub fn ready(&self) -> Vec<((Digest, usize), Vec<Name>)> {
        self.ready.iter().map(|x| ((x.batch, x.k), x.names.clone())).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Profile;
    use seed_engine::keys::Long;

    #[test]
    fn a_request_lists_at_most_255_batches() {
        let p = Profile::row(3, 4, 1, 2).unwrap();
        let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Aes, slots: 2 };
        let group = Group::new(&p, [&[7; 64], &[1; 64], &[1; 64]], &[1; 32], &[[0; 256]; 6]).unwrap();
        for (batches, carried) in [(200, 200), (255, 255), (256, 255), (384, 255)] {
            let mut c = Coordinator::new(&group, &terms, 14).unwrap();
            for i in (0..batches).rev() {
                let name = Name {
                    batch: [[i as u8; 32], [(i >> 8) as u8; 32]].concat().try_into().unwrap(),
                    index: 0,
                };
                c.items.push(Known {
                    name,
                    part: i / 128,
                    state: State::Free,
                    pool: None,
                    sums: Both::default(),
                });
            }
            let request = Request::decode(&c.request(Want::Attempts, 128, &vec![vec![0; 64]; 4]).unwrap());
            let Task::Attempts(_, names) = Order::decode(&p, &request.unwrap().body).unwrap().task else {
                panic!()
            };
            assert_eq!(names.iter().flatten().flatten().count(), carried);
        }
        for other in
            [Terms { slots: 1, ..terms }, Terms { n: 7, f: 2, ..terms }, Terms { holders: [8; 64], ..terms }]
        {
            assert_eq!(Coordinator::new(&group, &other, 14).err(), Some(Abort::Order));
        }
    }

    #[test]
    fn what_is_still_to_be_listed_or_closed_counts_toward_the_bound() {
        let p = Profile::row(3, 4, 1, 2).unwrap();
        let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Aes, slots: 2 };
        let group = Group::new(&p, [&[7; 64], &[1; 64], &[1; 64]], &[1; 32], &[[0; 256]; 6]).unwrap();
        let name = Name { batch: [1; 64], index: 0 };
        for list in 0..6 {
            let mut c = Coordinator::new(&group, &terms, 14).unwrap();
            match list {
                0 => c.spent = vec![name; MOST_HELD - 3],
                1 => c.dropped = vec![name; MOST_HELD - 3],
                2 => c.closing = vec![(name.batch, 0); MOST_HELD - 3],
                3 => c.told = vec![(name.batch, 0); MOST_HELD - 3],
                4 => (c.spent, c.waits) = (vec![name; MOST_HELD - 5], true),
                _ => {
                    (c.spent, c.dropped) = (vec![name; MOST_HELD - 1028], vec![Name { index: WHOLE, ..name }])
                }
            }
            assert!(!c.full(Want::Nonces, 1) && c.full(Want::Nonces, 2));
        }
    }

    #[test]
    fn a_batch_is_known_at_each_place_of_a_list() {
        let name = |b| Name { batch: [b; 64], index: 0 };
        let item =
            |b| Known { name: name(b), part: 0, state: State::Free, pool: None, sums: Both::default() };
        let ready = |b| Ready { batch: [b; 64], k: 0, names: Vec::new(), difference: Vec::new() };
        let known = |b| [made_in(&[1, 2, 3].map(item), &[b; 64]), ready_in(&[1, 2, 3].map(ready), &[b; 64])];
        assert_eq!([1, 2, 3, 4].map(known), [[true; 2], [true; 2], [true; 2], [false; 2]]);
    }

    /// Each sum refuses a value out of range at each place of each answer, and takes the twin with zeros.
    #[test]
    fn a_false_value_in_any_answer_is_refused() {
        let (signers, parts) = ([0, 1, 2], [(0, 8, 0b011), (8, 8, 0b110), (16, 8, 0b101)]);
        let good = vec![vec![0u8; 46 + 7 + 128]; 3];
        let run = |a: &[Vec<u8>]| {
            let all =
                (blocks(&parts, &signers, a, 24), masked(&parts, &signers, a), tags(&parts, &signers, a));
            [all.0.err(), all.1.err(), all.2.err()]
        };
        assert_eq!(run(&good), [None; 3]);
        for (j, (at, len, which)) in
            (0..15).map(|i| (i / 5, [(0, 3, 0), (43, 3, 0), (46, 7, 1), (53, 3, 2), (117, 3, 2)][i % 5]))
        {
            let (mut bad, mut want) = (good.clone(), [None; 3]);
            bad[j][at..at + len].copy_from_slice(&[255, 255, 255, 255, 255, 255, 1][..len]);
            want[which] = Some(Abort::Malformed);
            assert_eq!(run(&bad), want);
        }
    }

    #[test]
    fn a_false_length_of_any_message_is_refused() {
        let (good, lengths) = (vec![vec![0u8; 5]; 3], [(2, 3), (5, 0), (4, 1)]);
        assert!(fit(&good, &lengths) && sized(&good, 3, 5));
        assert!(!fit(&good[..2], &lengths) && !fit(&good, &lengths[..2]) && !sized(&good, 2, 5));
        for (j, len) in (0..6).map(|i| (i / 2, 4 + 2 * (i % 2))) {
            let mut bad = good.clone();
            bad[j].resize(len, 0);
            assert!(!fit(&bad, &lengths) && !sized(&bad, 3, 5));
        }
    }
}

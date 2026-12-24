//! A holder: it prepares batches, keeps items under marks, signs, and answers in disputes.
use crate::Abort;
use crate::Group;
use crate::Holders;
use crate::Share;
use crate::ahead::Ahead;
use crate::case;
use crate::case::Sheets;
use crate::holder::Holder;
use crate::items::Name;
use crate::letter;
use crate::letter::Reader;
use crate::list::List;
use crate::rule;
use crate::stock::Mark;
use crate::stock::Stock;
use crate::stock::begins;
use crate::stock::marked;
use crate::story;
use crate::story::Position;
use crate::story::Quarrel;
use crate::story::Story;
use frazil::profile::MOST_POSITIONS;
use frazil::sources;
use frazil::view;
use seed_engine::Set;
use seed_engine::firm::account;
use seed_engine::firm::certificate;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::sketch;
use seed_engine::firm::spot;
use seed_engine::firm::spot::Signed;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Report;
use seed_engine::name::Salt;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;
/// The same for a call that only erases.
const BRIEF: usize = 1 << 12;
/// A position past all lists, from which close frees nothing.
const NONE: usize = usize::MAX;
/// The most batches that a party holds, and the most open and held lists.
pub const MOST_HELD: usize = 64;
/// Bytes of the short name of an item.
pub const SHORT: usize = 10;

/// The caller's approval of one list on a message, under one key.
pub struct Approval {
    key: (Digest, [u8; 64]),
    mu: [u8; 64],
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let mu = mldsa::hash::mu(group.tr(), ctx, message)?;
        Some(Approval { key: (group.kid, *group.tr()), mu })
    }
}

/// Counts since the start of a party, which its caller bounds and takes as marks for timers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Used {
    /// The batches that it has joined, and their attempts.
    pub batches: u64,
    /// See batches.
    pub attempts: u64,
    /// The lists that it has begun.
    pub lists: u64,
    /// The parts of the kinds from 13 on that it has taken. Each may cost many passes over the seeds, or a signature.
    pub served: u64,
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    pub(crate) holder: Holder,
    salt: Option<Salt>,
    pub(crate) ahead: Option<Box<Ahead>>,
    pub(crate) stock: Stock,
    /// Boxed, so that no copy of a chain stays behind when a list leaves.
    #[allow(clippy::vec_box)]
    pub(crate) lists: Vec<Box<List>>,
    used: Used,
    /// The number and the digest of the last letter, how it ended, and the oldest list that it began or stepped on.
    last: (u64, Digest, End, Option<u64>),
}

fn index(b: &[u8]) -> usize {
    b[0] as usize + 256 * b[1] as usize
}

/// How a letter ended, as it is kept.
type End = Result<Zeroizing<Vec<u8>>, Abort>;

fn kept(end: Result<Vec<u8>, Abort>) -> End {
    match end {
        Ok(out) => Ok(Zeroizing::new(out)),
        Err(why) => Err(why),
    }
}

/// The same end again.
fn again(end: &End) -> Result<Vec<u8>, Abort> {
    match end {
        Ok(out) => Ok(out.to_vec()),
        Err(why) => Err(*why),
    }
}

/// The lower of two numbers of lists, if there are two.
fn lower(oldest: Option<u64>, born: u64) -> Option<u64> {
    match oldest {
        Some(x) => Some(x.min(born)),
        None => Some(born),
    }
}

/// Appends an answer. A refusal stops the letter, but gives an empty answer beside an earlier one.
fn put_answer(answer: Result<Vec<u8>, Abort>, beside: bool, out: &mut Vec<Vec<u8>>) -> Result<(), Abort> {
    match answer {
        Ok(bytes) => {
            ct::open_slice(&bytes);
            out.push(bytes);
            Ok(())
        }
        Err(why) => {
            if !beside {
                return Err(why);
            }
            out.push(Vec::new());
            Ok(())
        }
    }
}

/// Whether a Spend hits this item. this says whether it has the kind of the entry.
fn hits(name: &Name, first: &[u8], kind: u8, at: usize, this: bool) -> bool {
    begins(&name.batch, first) && (kind == 3 || (this && name.index == at))
}

/// Whether a list names what a Spend hits.
fn names(list: &List, first: &[u8], kind: u8, at: usize) -> bool {
    let mut out = hits(&list.coin, first, kind, at, kind == 2);
    for k in 0..list.positions.len() {
        out |= hits(&list.positions[k].0, first, kind, at, kind == 0);
        out |= hits(&list.positions[k].1, first, kind, at, kind == 1);
    }
    out
}

/// Frees or spends the items of one position.
fn leave(h: &Holder, stock: &mut Stock, pair: &(Name, Name), frees: bool) {
    let free = if frees { Some(Mark::Free) } else { None };
    let masked = marked(stock.kit_mark(&pair.1), Mark::Masked);
    let unmasked = if masked && h.holds(rule::KIT_MARK) { None } else { free };
    stock.mark_attempt(&pair.0, free);
    stock.mark_kit(&pair.1, unmasked);
}

/// The attempt and the kit of each position, from the items that follow the coin.
fn pairs(names: &[Name]) -> Vec<(Name, Name)> {
    let mut out = Vec::new();
    for i in 0..names.len() / 2 {
        out.push((names[1 + 2 * i], names[2 + 2 * i]));
    }
    out
}

/// Whether position i differs from the earlier ones in its attempt and in its kit.
fn distinct(positions: &[(Name, Name)], i: usize) -> bool {
    let mut out = true;
    for k in 0..i {
        let (attempt, kit) = (positions[k].0 != positions[i].0, positions[k].1 != positions[i].1);
        out &= attempt & kit;
    }
    out
}

/// Whether a list may name items with these marks.
fn offered(h: &Holder, attempt: Mark, kit: Mark) -> bool {
    let first = attempt == Mark::Free || (!h.holds(rule::FREE) && attempt != Mark::Sent);
    first && (kit == Mark::Free || !h.holds(rule::KIT_MARK))
}

/// Writes a position into the story and appends its d_a, if its items are held. True if they are also free.
fn enter(
    (h, stock): (&Holder, &Stock),
    pair: &(Name, Name),
    story: &mut Story,
    digests: &mut Vec<(Digest, Name)>,
) -> bool {
    let Some((x, a)) = stock.attempt(&pair.0) else { return false };
    let Some((y, k)) = stock.kit(&pair.1) else { return false };
    let attempt = (story.source(&a.source), pair.0.index);
    let kit = (story.source(&k.source), pair.1.index);
    story.positions.push(Position { attempt, kit, shown: x.data.shown.clone(), told: y.0.told });
    digests.push((x.d, pair.1));
    offered(h, x.mark, y.1)
}

/// The same for all positions. True if all items are free and distinct.
fn enter_all(
    (h, stock): (&Holder, &Stock),
    positions: &[(Name, Name)],
    story: &mut Story,
    digests: &mut Vec<(Digest, Name)>,
) -> bool {
    let mut out = true;
    for i in 0..positions.len() {
        out &= enter((h, stock), &positions[i], story, digests);
        out &= !h.holds(rule::DISTINCT) | distinct(positions, i);
    }
    out
}

/// Whether the preparers of all sources hold the signers.
fn among(story: &Story) -> bool {
    let mut out = true;
    for i in 0..story.sources.len() {
        out &= story.signers & !story.sources[i].preparers() == 0;
    }
    out
}

/// The prover of tail number i. Malformed unless it is another holder and follows the earlier ones.
fn prover(h: &Holder, parts: &[Vec<u8>], before: &[usize], i: usize) -> Result<usize, Abort> {
    let j = account::signed(&h.roster, &h.group().kid, &parts[0], &parts[2 + i])?.0;
    if j == h.me() || (i > 0 && j <= before[i - 1]) { Err(Abort::Malformed) } else { Ok(j) }
}

/// The provers of count tails.
fn provers(h: &Holder, parts: &[Vec<u8>], count: usize) -> Result<Vec<usize>, Abort> {
    let (mut out, mut fault) = (Vec::with_capacity(count), None);
    for i in 0..count {
        if fault.is_none() {
            match prover(h, parts, &out, i) {
                Ok(j) => out.push(j),
                Err(why) => fault = Some(why),
            }
        }
    }
    match fault {
        Some(why) => Err(why),
        None => Ok(out),
    }
}

/// The values on the tail of prover j, from the last sheet that was not taken.
fn value(h: &Holder, sheets: &mut Sheets, (case, tail): (&[u8], &[u8]), j: usize) -> Result<Vec<u8>, Abort> {
    let sheet = sheets.last(j, &h.keys)?;
    account::answer(&h.roster, &h.keys, &h.group().kid, case, tail, sheet)
}

/// The values on all tails, which are formed from the last one down.
fn values(
    h: &Holder,
    sheets: &mut Sheets,
    parts: &[Vec<u8>],
    provers: &[usize],
) -> Result<Vec<Vec<u8>>, Abort> {
    let (count, mut fault) = (provers.len(), None);
    let mut out = vec![Vec::new(); count];
    for k in 0..count {
        if fault.is_none() {
            let i = count - 1 - k;
            match value(h, sheets, (&parts[0], &parts[2 + i]), provers[i]) {
                Ok(x) => out[i] = x,
                Err(why) => fault = Some(why),
            }
        }
    }
    match fault {
        Some(why) => Err(why),
        None => Ok(out),
    }
}

impl Party {
    /// From a share, its keys, the seed of the own key for claims with the keys of all holders, and fresh bytes, which
    /// give all coins of this party. Order unless these fit and some fresh byte is not zero. It holds no item.
    pub fn new(
        share: Share,
        keys: Keys,
        claims: (&[u8; 32], &Holders),
        fresh: &[u8; 64],
    ) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            let holder = Holder::new(share, keys, claims, fresh)?;
            let (stock, lists, used) = (Stock::default(), Vec::new(), Used::default());
            Ok(Party {
                holder,
                salt: None,
                ahead: None,
                stock,
                lists,
                used,
                last: (0, [0; 64], Err(Abort::Order), None),
            })
        })
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        self.holder.group()
    }

    /// The attempts, kits and coins that it holds, and its open and held lists.
    pub fn held(&self) -> [usize; 5] {
        let mut out = [0; 5];
        for b in 0..self.stock.0.len() {
            for i in 0..3 {
                out[i] += self.stock.count(b)[i];
            }
        }
        for i in 0..self.lists.len() {
            out[3 + self.lists[i].held as usize] += 1;
        }
        out
    }

    /// What the holder reports of its key.
    pub fn report(&self) -> Report {
        let g = self.group();
        Report::of(&self.holder.keys, &g.kid, g.tr(), &g.profile.encode(), Origin::Run)
    }

    /// The counts since new.
    pub fn used(&self) -> Used {
        self.used
    }

    /// Answers a numbered letter. It stops at the first refused part with an answer, and earlier parts stand,
    /// but a refused List after another answer gets an empty one. Only a List that begins takes the approval.
    /// The last letter gets the same end again, or Used as withdraw says. Others up to its number get Order.
    pub fn answer(
        &mut self,
        number: u64,
        approval: &mut Option<Approval>,
        letter: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let digest = hash::digest("frazil-robust/letter", &[letter]);
            if number > self.last.0 {
                let (oldest, begun) = (self.stepped(letter), self.used.lists);
                let end = self.read(approval, letter);
                self.last = (number, digest, kept(end), self.or_new(oldest, begun));
            }
            if number != self.last.0 || digest != self.last.1 {
                return Err(Abort::Order);
            }
            again(&self.last.2)
        })
    }

    /// The lower of a number and that of the list that a step names.
    fn older(&self, oldest: Option<u64>, kind: u8, body: &[u8]) -> Option<u64> {
        if kind != letter::NEXT || body.len() < SHORT {
            return oldest;
        }
        let Some(at) = self.find(body) else { return oldest };
        lower(oldest, self.lists[at].born)
    }

    /// The lower of a number and that of the list that has begun since used counted begun lists.
    fn or_new(&self, oldest: Option<u64>, begun: u64) -> Option<u64> {
        if self.used.lists > begun { lower(oldest, begun + 1) } else { oldest }
    }

    /// The number of the oldest list, among those that it has, that a step of this letter names.
    fn stepped(&self, letter: &[u8]) -> Option<u64> {
        let Ok(parts) = letter::open(letter) else { return None };
        let mut out = None;
        for i in 0..parts.len() {
            out = self.older(out, parts[i].0, &parts[i].1);
        }
        out
    }

    /// Takes one part. The refusal of a part with no answer goes to refused.
    fn take_part(
        &mut self,
        approval: &mut Option<Approval>,
        (kind, body): (u8, &[u8]),
        out: &mut Vec<Vec<u8>>,
        refused: &mut Option<Abort>,
    ) -> Result<(), Abort> {
        self.used.served += (kind >= letter::LANES) as u64;
        let answer = if kind == letter::LIST { self.list(approval, body) } else { self.part(kind, body) };
        if letter::answered(kind) {
            // A refused List leaves the answer before it standing.
            let beside = kind == letter::LIST && !out.is_empty();
            return put_answer(answer, beside, out);
        }
        if let Err(why) = answer {
            *refused = Some(why);
        }
        Ok(())
    }

    fn read(&mut self, approval: &mut Option<Approval>, letter: &[u8]) -> Result<Vec<u8>, Abort> {
        let (parts, mut out, mut refused, mut result) = (letter::open(letter)?, Vec::new(), None, Ok(()));
        for i in 0..parts.len() {
            if result.is_ok() {
                result = self.take_part(approval, (parts[i].0, &parts[i].1), &mut out, &mut refused);
            }
        }
        result?;
        match refused {
            Some(why) if out.is_empty() => Err(why),
            _ => Ok(letter::join(&out)),
        }
    }

    fn part(&mut self, kind: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        match kind {
            letter::SALT => self.salt(b),
            letter::JOIN => self.join(b),
            letter::STEP | letter::SUMS | letter::KEYS | letter::QUESTION => self.prepare(kind, b),
            letter::TAKE => self.commitments(b),
            letter::ABANDON => self.give_up(b),
            letter::SPEND => self.spent(b),
            letter::PAIR => self.pair(b),
            letter::ACCOUNT => self.account(b),
            letter::ANSWER => self.values(b),
            letter::KEY => Ok(spot::point(&self.holder.keys, &self.holder.roster, b)?.1),
            letter::SEAL => self.seal(b),
            _ => self.listed(kind, b),
        }
    }

    /// The part that gives up the salt and the batch in work.
    fn give_up(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if !b.is_empty() {
            return Err(Abort::Malformed);
        }
        self.salt = None;
        self.abandon(u64::MAX);
        Ok(Vec::new())
    }

    /// The part that spends.
    fn spent(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if b.len() != SHORT + 1 || b[SHORT] >= 4 {
            return Err(Abort::Malformed);
        }
        self.spend(&b[..8], b[SHORT], index(&b[8..]));
        Ok(Vec::new())
    }

    /// The call for an account on the batch in work, or after the byte 0 on a position of a list.
    fn account(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if !b.is_empty() && b[0] > 0 {
            return self.prepare(letter::ACCOUNT, b);
        }
        if b.len() != SHORT + 2 {
            return Err(Abort::Malformed);
        }
        match self.find(&b[1..]) {
            Some(at) => self.lists[at].account(&mut self.holder, b[SHORT + 1] as usize),
            None => Err(Abort::Used),
        }
    }

    /// A part on the list that its first bytes name.
    fn listed(&mut self, kind: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if kind < letter::NEXT || kind > letter::SKETCH || b.len() < SHORT {
            return Err(Abort::Malformed);
        }
        match self.find(b) {
            Some(at) => self.on_list(at, kind, &b[SHORT..]),
            None if letter::answered(kind) => Err(Abort::Used),
            None => Ok(Vec::new()),
        }
    }

    fn salt(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if !b.is_empty() {
            return Err(Abort::Malformed);
        }
        if self.ahead.is_some() {
            return Err(Abort::Order);
        }
        let mut fresh = self.holder.signer.coins();
        let salt = Salt::draw(&self.holder.keys, &self.holder.share.group().kid, &fresh);
        let out = salt.bytes().to_vec();
        fresh.zeroize();
        self.salt = Some(salt);
        Ok(out)
    }

    fn join(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.ahead.is_some() || self.stock.0.len() >= MOST_HELD {
            return Err(Abort::Order);
        }
        let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
        let (ahead, out) = Ahead::join(&mut self.holder, salt, request)?;
        self.work(ahead);
        Ok(out)
    }

    fn work(&mut self, ahead: Ahead) {
        self.used.batches += 1;
        self.used.attempts += ahead.source.order.attempts as u64;
        self.ahead = Some(Box::new(ahead));
    }

    fn prepare(&mut self, kind: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(ahead) = &mut self.ahead else { return Err(Abort::Order) };
        match kind {
            letter::STEP => ahead.step(&mut self.holder, &mut self.stock, b),
            letter::SUMS => ahead.sums(&self.holder, b),
            letter::KEYS => ahead.keys(&self.holder, b),
            letter::QUESTION => ahead.question(&mut self.holder, b),
            _ => ahead.account(&mut self.holder, b),
        }
    }

    /// The commitments, which end the audit.
    fn commitments(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(ahead) = &mut self.ahead else { return Err(Abort::Order) };
        let out = ahead.take(&mut self.stock, b);
        self.abandon(u64::MAX);
        out?;
        Ok(Vec::new())
    }

    /// Gives up the batch in work if it had begun when used counted mark batches, as after a timeout. Attempts with no
    /// commitment are spent.
    pub fn abandon(&mut self, mark: u64) {
        ct::wiped!(BRIEF, {
            if self.used.batches > mark {
                return;
            }
            if let Some(mut ahead) = self.ahead.take() {
                ahead.end(&mut self.stock);
            }
            for b in 0..self.stock.0.len() {
                self.stock.0[b].spend_sent();
            }
            self.stock.sweep();
        })
    }

    /// Closes the lists that had begun when used counted mark lists, as after a timeout or when the caller takes its
    /// approvals back. They stay held. If an open one closes, or the last letter began one of them or held a step on
    /// one, which a later part may have closed, the last answer is not given again.
    pub fn withdraw(&mut self, mark: u64) {
        ct::wiped!(BRIEF, {
            if let Some(born) = self.last.3
                && born <= mark
            {
                self.last.2 = Err(Abort::Used);
            }
            for at in 0..self.lists.len() {
                if self.lists[at].born <= mark && !self.lists[at].held {
                    self.last.2 = Err(Abort::Used);
                    self.close(at, NONE);
                }
            }
        })
    }

    /// Closes these lists and erases them, as when their timers end.
    pub fn forget(&mut self, mark: u64) {
        ct::wiped!(BRIEF, {
            self.withdraw(mark);
            while !self.lists.is_empty() && self.lists[0].born <= mark {
                self.lists.remove(0);
            }
        })
    }

    /// Gives up the salt and the batch in work, spends all items, and takes numbers from 1 on again, as from a new
    /// coordinator.
    pub fn discard(&mut self) {
        ct::wiped!(BRIEF, {
            (self.salt, self.ahead, self.stock) = (None, None, Stock::default());
            self.last = (0, [0; 64], Err(Abort::Order), None);
            self.lists.clear();
        })
    }

    /// The list on the coin that ten bytes name.
    fn find(&self, name: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.lists.len() {
            if out.is_none() && hits(&self.lists[i].coin, &name[..8], 2, index(&name[8..]), true) {
                out = Some(i);
            }
        }
        out
    }

    /// Ends an open list. It frees the attempts from position keep on with their unmasked kits, and spends all else.
    fn close(&mut self, at: usize, keep: usize) {
        let stays = self.lists[at].held && self.holder.holds(rule::HELD);
        for i in 0..if stays { 0 } else { self.lists[at].positions.len() } {
            leave(&self.holder, &mut self.stock, &self.lists[at].positions[i], i >= keep);
        }
        self.lists[at].shut();
        self.stock.sweep();
    }

    /// Spends an attempt (kind 0), a kit (1), a coin (2) or all items of a batch (3), and closes each list that names it.
    fn spend(&mut self, first: &[u8], kind: u8, at: usize) {
        for i in 0..self.lists.len() {
            if names(&self.lists[i], first, kind, at) {
                self.close(i, NONE);
            }
        }
        if let Some(b) = self.stock.batch(first) {
            self.stock.spend(b, kind, at);
        }
        self.stock.sweep();
    }

    /// A position and an accept key. A true showing on an open list is Reclaim, and a false one closes the list.
    fn show(&mut self, at: usize, b: &[u8]) -> Result<usize, Abort> {
        let position = b[0] as usize;
        let good = self.lists[at].accepts(position, &b[1..33])
            || (!self.holder.holds(rule::SHOWING) && position < self.lists[at].released());
        self.close(at, if good { position + 1 } else { NONE });
        if good { Ok(position) } else { Err(Abort::Test) }
    }

    /// A step, whose refusal closes the list.
    fn next(&mut self, at: usize, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut out = Vec::new();
        let result = self.lists[at].step(&self.holder, &mut self.stock, b[0] as usize, &b[1..], &mut out);
        if result.is_err() {
            out.zeroize();
            self.close(at, NONE);
        }
        result?;
        Ok(out)
    }

    /// (Z2).
    fn places(&mut self, at: usize, b: &[u8]) -> Result<Vec<u8>, Abort> {
        #[cfg(feature = "lab")]
        if let Some(out) = self.lists[at].unsent(&self.holder, &self.stock, b[0] as usize) {
            return Ok(out);
        }
        let position = self.show(at, b)?;
        Ok(self.lists[at].places(position))
    }

    /// Close and Dismiss, and all parts in another form, which close the list too.
    fn shut(&mut self, at: usize, kind: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        self.close(at, NONE);
        if kind == letter::DISMISS {
            self.lists.remove(at);
        }
        if (kind != letter::CLOSE && kind != letter::DISMISS) || !b.is_empty() {
            return Err(Abort::Malformed);
        }
        Ok(Vec::new())
    }

    fn on_list(&mut self, at: usize, kind: u8, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if kind == letter::NEXT && !b.is_empty() && !self.lists[at].held {
            self.next(at, b)
        } else if kind == letter::SHOW && b.len() == 33 {
            self.show(at, b)?;
            Ok(Vec::new())
        } else if kind == letter::LANES && b.len() == 65 {
            let position = self.show(at, b)?;
            self.lists[at].lanes(&self.holder, position, &b[33..])
        } else if kind == letter::PLACES && b.len() == 33 {
            self.places(at, b)
        } else if kind == letter::SKETCH && b.len() == 2 {
            self.lists[at].sign(&mut self.holder, b[0] as usize, b[1] as usize)
        } else if kind == letter::DISPUTE {
            self.close(at, NONE);
            self.lists[at].dispute(&mut self.holder, b)
        } else {
            self.shut(at, kind, b)
        }
    }

    /// The items that a List names: the coin, and then those of each position.
    fn names(&self, b: &[u8]) -> Result<Vec<Name>, Abort> {
        let mut r = Reader(0);
        let batches = r.number(b, 1)?;
        let (table, count) = (r.take(b, 8 * batches)?, r.number(b, 1)?);
        let (items, mut out, mut fault) = (r.rest(b), Vec::new(), None);
        if count == 0 || count > MOST_POSITIONS || items.len() != 3 * (1 + 2 * count) {
            return Err(Abort::Malformed);
        }
        for i in 0..1 + 2 * count {
            if fault.is_none() {
                match self.name(table, &items[3 * i..]) {
                    Ok(name) => out.push(name),
                    Err(why) => fault = Some(why),
                }
            }
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(out),
        }
    }

    /// The item with the number of its batch and its index at the start of item.
    fn name(&self, batches: &[u8], item: &[u8]) -> Result<Name, Abort> {
        let from = 8 * item[0] as usize;
        if from >= batches.len() {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.stock.batch(&batches[from..from + 8]) else { return Err(Abort::Used) };
        Ok(Name { batch: self.stock.0[at].digest, index: index(&item[1..]) })
    }

    /// Closes the open list on the coin that a refused List names.
    fn close_named(&mut self, b: &[u8]) {
        let at = if b.len() > 4 { 6 + 8 * b[4] as usize } else { b.len() };
        if at + 3 <= b.len() && b[at] < b[4] {
            let (mut short, from) = ([0; SHORT], 5 + 8 * b[at] as usize);
            short[..8].copy_from_slice(&b[from..from + 8]);
            short[8..].copy_from_slice(&b[at + 1..at + 3]);
            if let Some(open) = self.find(&short) {
                self.close(open, NONE);
            }
        }
    }

    /// List. A refusal closes the open list on the coin that it names, and changes nothing else.
    fn list(&mut self, approval: &mut Option<Approval>, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = self.start(approval, b);
        if out.is_err() {
            self.close_named(b);
        }
        out
    }

    /// mu of the approval, if it fits the key, the signers fit the profile and a further list may open.
    fn approved(&self, approval: &Option<Approval>, signers: Set) -> Option<[u8; 64]> {
        let Some(word) = approval else { return None };
        let (group, me) = (self.holder.group(), self.holder.me());
        let p = &group.profile;
        let fits =
            signers & !p.all() == 0 && signers.count_ones() as usize == p.t && (signers >> me) & 1 == 1;
        if !fits || word.key != (group.kid, *group.tr()) || self.lists.len() >= MOST_HELD {
            return None;
        }
        Some(word.mu)
    }

    /// Whether the coin, which lies in batch number from, is free and no list has its short name.
    fn unspent(&self, coin: &Name, from: usize) -> bool {
        let (coins, mut short) = (&self.stock.0[from].coins, Vec::new());
        coin.put(8, &mut short);
        coin.index < coins.len() && coins[coin.index] && self.find(&short).is_none()
    }

    /// Marks the items of a new list.
    fn list_items(&mut self, positions: &[(Name, Name)]) {
        for i in 0..positions.len() {
            self.stock.mark_attempt(&positions[i].0, Some(Mark::Listed));
            self.stock.mark_kit(&positions[i].1, Some(Mark::Listed));
        }
    }

    fn start(&mut self, approval: &mut Option<Approval>, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let signers = Reader(0).number(b, 4)? as Set;
        let Some(mu) = self.approved(approval, signers) else { return Err(Abort::Order) };
        let names = self.names(&b[4..])?;
        let (coin, positions) = (names[0], pairs(&names));
        let Some(from) = self.stock.batch(&coin.batch) else { return Err(Abort::Used) };
        let (mut story, mut digests) = (Story::new(signers), Vec::new());
        story.coin = (story.source(&self.stock.0[from].source), coin.index);
        let free = enter_all((&self.holder, &self.stock), &positions, &mut story, &mut digests);
        if !self.unspent(&coin, from) || !free || (!among(&story) && self.holder.holds(rule::AMONG)) {
            return Err(Abort::Used);
        }
        *approval = None;
        story.first = view::list(self.holder.group(), signers, &mu, &coin, &digests);
        self.stock.spend(from, 2, coin.index);
        self.list_items(&positions);
        let mut out = Vec::with_capacity(64);
        self.used.lists += 1;
        let items = (coin, positions, self.used.lists);
        self.lists.push(Box::new(List::start(&self.holder, (story, &mu), items, &mut out)));
        self.stock.sweep();
        Ok(out)
    }

    /// (D3): the ends, the ring, d, the height, dl, the count of elements and both signed sketches.
    fn pair(&self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        Ok(self.pair_on(b)?.1)
    }

    fn pair_on(&self, b: &[u8]) -> Result<(Digest, Vec<u8>), Abort> {
        let (mut r, h) = (Reader(0), &self.holder);
        let (j, l, ring, d) = (r.number(b, 1)?, r.number(b, 1)?, r.number(b, 1)?, r.digest(b)?);
        let (height, dl, count) = (r.number(b, 1)?, r.digest(b)?, r.number(b, 2)?);
        if j >= l || l >= h.keys.terms.n || ring > 1 {
            return Err(Abort::Malformed);
        }
        let (q, claims) = (Quarrel { d, height, dl }, Signed::list(r.rest(b), story::SKETCH_BYTES[ring])?);
        let (seen, count) = q.seen(count, h.holds(rule::SKETCH_VIEW));
        let on = seen.digest(&h.group().kid, (j, l), ring, count);
        let mut out = sketch::point(&h.keys, &h.roster, 1 << j | 1 << l, &on, &claims)?;
        let want = [Quarrel::mask(j, l, ring)];
        if ring == 0 {
            sources::expand(&h.keys, &q.masks(), &want, &[]).k[0].encode(&mut out);
        } else {
            sources::expand(&h.keys, &q.masks(), &[], &want).p[0].encode(&mut out);
        }
        ct::open_slice(&out);
        Ok((on, out))
    }

    /// A count, and then the case, what goes beside it and the tails of other holders by rising number, joined.
    fn values(&self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if body.is_empty() || body[0] == 0 || body[0] as usize >= self.holder.keys.terms.n {
            return Err(Abort::Malformed);
        }
        self.values_on(&letter::split(&body[1..], body[0] as usize + 2)?)
    }

    /// The same from these parts.
    fn values_on(&self, parts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let h = &self.holder;
        let provers = provers(h, parts, parts.len() - 2)?;
        let mut sheets =
            case::held((&h.share, &h.keys), (&parts[0], &parts[1]), &provers, self.ahead.as_deref())?;
        Ok(letter::join(&values(h, &mut sheets, parts, &provers)?))
    }

    /// The values on one tail, signed.
    fn seal_values(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (parts, kid) = (letter::split(b, 3)?, self.group().kid);
        let mut out = self.values_on(&parts)?;
        let rings = account::rings(&parts[2])?;
        let summary = account::signed(&self.holder.roster, &kid, &parts[0], &parts[2])?.1;
        let signature = certificate::sign_value(&mut self.holder.signer, &kid, &summary, &rings, &out);
        out.extend_from_slice(&signature);
        Ok(out)
    }

    /// The points of the key and the mask of a pair, signed.
    fn seal_pair(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let (kid, (on, mut out)) = (self.group().kid, self.pair_on(b)?);
        let signature = self.holder.signer.sign(&kid, Tag::Point, &on, &out);
        out.extend_from_slice(&signature);
        Ok(out)
    }

    /// After the byte 0 come a case, what goes beside it and one tail, after 1 the request of a key dispute, and after 2
    /// that of (D3).
    fn seal(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let kind = Reader(0).number(body, 1)?;
        if kind == 0 {
            self.seal_values(&body[1..])
        } else if kind == 1 {
            let h = &mut self.holder;
            certificate::sign_point(&mut h.signer, &h.keys, &h.roster, &body[1..])
        } else if kind == 2 {
            self.seal_pair(&body[1..])
        } else {
            Err(Abort::Malformed)
        }
    }
}

#[cfg(feature = "lab")]
impl Party {
    /// Takes a letter with no number.
    pub fn take(&mut self, mut approval: Option<Approval>, letter: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, { self.read(&mut approval, letter) })
    }

    /// Leaves out rules of this crate and of the engine.
    pub fn leave_out(&mut self, rules: (u64, u64)) {
        self.holder.without = rules;
    }

    /// Takes a dealt batch, and gives root, Commit and (A1). A cheater changes its nonces first.
    pub fn dealt(
        &mut self,
        from: crate::ideal::Dealt,
        bend: &mut dyn FnMut(&mut crate::ahead::Nonce),
    ) -> Vec<u8> {
        let (ahead, out) = Ahead::dealt_with(&mut self.holder, &mut self.stock, from, bend);
        self.work(ahead);
        out
    }

    /// The batch in work.
    pub fn ahead(&mut self) -> Option<&mut Ahead> {
        self.ahead.as_deref_mut()
    }

    /// The digest under which the list with this short name sent the body of a position, as a cheater reads its view.
    pub fn sent_under(&self, short: &[u8], position: usize) -> Option<Digest> {
        self.lists[self.find(short)?].sent_under(position)
    }

    /// The lasting state and the stock, as a cheater reads its own.
    pub fn inside(&mut self) -> (&mut Holder, &mut Stock) {
        (&mut self.holder, &mut self.stock)
    }
}

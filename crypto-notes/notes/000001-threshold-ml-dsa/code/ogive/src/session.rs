//! The coordinator's side of one list.
use crate::Abort;
use crate::Digest;
use crate::Name;
use crate::Parties;
use crate::chain;
use crate::coordinator::Coordinator;
use crate::coordinator::Opened;
use crate::group::Pick;
use crate::halves::add;
use crate::halves::sub;
use crate::link::partners;
use crate::list;
use crate::pack::Bits;
use crate::pack::bits_at;
use crate::pack::holds_bits;
use crate::pack::join;
use crate::params::Form;
use crate::params::HALF_Z;
use crate::params::L1;
use crate::params::P;
use crate::params::PART;
use crate::params::PLACES;
use crate::params::SLOTS;
use crate::response;
use crate::sets;
use crate::stage;
use crate::wipe::xor;
use mldsa::Set::MlDsa65;
use mldsa::SignedPoly;
use mldsa::ring;

/// How a list is run.
#[derive(Clone, Copy, Debug)]
pub struct Plan {
    /// The most places of the list.
    pub places: usize,
    /// The places with a pick in the first stage and in each later one.
    pub first: usize,
    /// See first.
    pub later: usize,
    /// The slots of a reply, in the form with slots, and else 0.
    pub slots: usize,
}

/// What follows the replies of a step.
pub enum Next {
    /// Requests for Keeper::score or Keeper::flags.
    Test(Session, Vec<Vec<u8>>),
    /// Requests for Keeper::release or Keeper::call.
    Call(Session, Vec<Vec<u8>>),
    /// The list has released. The signature is missing if the response misses the format. The requests, if any, go to
    /// Keeper::reclaim or, in the form with slots, to Keeper::call, and have no reply.
    Released(Option<Vec<u8>>, Vec<Vec<u8>>),
    /// The list of this name has no pass, or a part did not open, and the parties close it.
    Spent(Name),
}

#[derive(PartialEq, Eq)]
enum Awaits {
    List,
    Test,
    Call,
}
/// How the bodies of a place open: a miss, flags of one group that differ, a miss that uses up the slots, or a pass.
#[derive(PartialEq, Eq)]
enum End {
    Miss,
    Differ,
    Full,
    Pass,
}
/// The halves of a response by place, and the Reclaim requests.
type Unsealed = (Vec<Vec<u32>>, Vec<Vec<u8>>);
/// A place of the last stage.
struct Place {
    k: usize,
    pick: Pick,
    shift: Vec<SignedPoly>,
}
/// One list at the coordinator.
pub struct Session {
    gid: Digest,
    pool: Name,
    plan: Plan,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    mu: Digest,
    d1: Digest,
    attempts: Vec<Opened>,
    awaits: Awaits,
    coin: Vec<u8>,
    done: usize,
    stage: Vec<Place>,
    /// The place of the stage that is called.
    called: usize,
    /// Three signers: the digest pb of each place. Two pairs: the chain value of each group.
    digests: Vec<Digest>,
    /// Two pairs: the strings that the places were sent in the last block of the named pool that opened.
    taken: Vec<u8>,
}

/// The number of a pool in a request, which is added to the list if it is new.
fn number(pools: &mut Vec<Name>, pool: &Name) -> u8 {
    let mut at = 0;
    while at < pools.len() && pools[at] != *pool {
        at += 1;
    }
    if at == pools.len() {
        pools.push(*pool);
    }
    at as u8
}

/// Whether a number of slots fits the form.
fn slots_fit(form: Form, w: usize) -> bool {
    if form == Form::Slots { w >= 1 && w <= SLOTS } else { w == 0 }
}

impl Coordinator {
    /// The most places of a list under a pool.
    fn most(&self, pool: &Name) -> Result<usize, Abort> {
        if self.g.form() == Form::Three { Ok(self.left(pool)?.1.min(PLACES)) } else { Ok(PLACES) }
    }
    /// Whether approvers and plan fit the key, and the link keys of the pool have passed.
    fn admits(&self, approvers: Parties, plan: &Plan, taken: &[u8]) -> bool {
        let form = self.g.form();
        let listed = approvers & !self.set == 0 && sets::size(approvers) == self.g.approvers();
        let linked = form == Form::Three || !taken.is_empty();
        linked && listed && slots_fit(form, plan.slots) && plan.first != 0 && plan.later != 0
    }
    /// Tests that the flags of each reply, from place flags on, hold s bits.
    fn flags(replies: &[Vec<u8>], flags: usize, s: usize) -> Result<(), Abort> {
        for at in 0..4 {
            if !holds_bits(&replies[at][flags..flags + s.div_ceil(8)], s) {
                return Err(Abort::Malformed);
            }
        }
        Ok(())
    }
    /// The List request on the first free attempts, under the named pool. It refuses what (L1) refuses.
    /// Among three signers it lists no more places than the pool has kits left.
    pub fn list(
        &mut self,
        pool: &Name,
        approvers: Parties,
        plan: Plan,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Session, Vec<u8>), Abort> {
        let known = &self.pools[self.pool(pool)?];
        let (pid, taken) = (known.seen.pid, known.taken.clone());
        let count = plan.places.min(self.free.len()).min(self.most(pool)?);
        if count == 0 || ctx.len() > 255 || !self.admits(approvers, &plan, &taken) {
            return Err(Abort::Refused);
        }
        let later = self.free.split_off(count);
        let attempts = core::mem::replace(&mut self.free, later);
        let (mut pools, mut named, mut contents) = (vec![*pool], vec![count as u8], Vec::new());
        for k in 0..count {
            named.push(number(&mut pools, &attempts[k].pool));
            named.extend_from_slice(&attempts[k].j.to_le_bytes());
            contents.push(attempts[k].ct);
        }
        let mut out = join(&join(pool, &self.set.to_le_bytes()), &approvers.to_le_bytes());
        out.extend_from_slice(&[plan.slots as u8, pools.len() as u8 - 1]);
        for m in 1..pools.len() {
            out.extend_from_slice(&pools[m]);
        }
        out.extend_from_slice(&named);
        out.push(ctx.len() as u8);
        out = join(&join(&out, ctx), msg);
        let mu = rime::parts::message_hash(&self.g.tr, ctx, msg).ok_or(Abort::Refused)?;
        let d1 = list::digest(&self.g, &pid, &list::read_list(&out)?, &mu, &contents);
        let (gid, pool, ctx, msg, awaits) = (self.g.gid, *pool, ctx.to_vec(), msg.to_vec(), Awaits::List);
        let (coin, stage, digests) = (Vec::new(), Vec::new(), vec![d1; 3]);
        let s = Session {
            gid,
            pool,
            plan,
            ctx,
            msg,
            mu,
            d1,
            attempts,
            awaits,
            coin,
            done: 0,
            stage,
            called: 0,
            digests,
            taken,
        };
        Ok((s, out))
    }
}

impl Session {
    /// The name of the list.
    pub fn name(&self) -> Name {
        list::name_of(&self.d1)
    }
    /// The pieces of the coin, from the replies to List.
    fn toss(&mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<(), Abort> {
        c.lengths(replies, 64)?;
        let three = c.g.form() == Form::Three;
        self.coin = vec![0; if three { 96 } else { 64 }];
        for at in 0..replies.len() {
            let (own, other) = if three { (at, (at + 2) % 3) } else { (at / 2, 1 - at / 2) };
            xor(&mut self.coin[32 * own..32 * (own + 1)], &replies[at][..32]);
            xor(&mut self.coin[32 * other..32 * (other + 1)], &replies[at][32..]);
        }
        Ok(())
    }
    /// The requests for the next stage, each followed by its part of the reply, or the end of the list.
    fn test(mut self, c: &mut Coordinator, tails: Vec<Vec<u8>>) -> Result<Next, Abort> {
        let (three, at, from) = (c.g.form() == Form::Three, c.pool(&self.pool)?, self.done);
        let wanted = if self.plan.slots > 0 {
            PLACES
        } else if from == 0 {
            self.plan.first
        } else {
            self.plan.later
        };
        let end =
            if three { self.attempts.len().min(from + c.left(&self.pool)?.1) } else { self.attempts.len() };
        self.stage = Vec::new();
        while self.done < end && self.stage.len() < wanted {
            let k = self.done;
            if let Some((pick, shift)) =
                list::pick(&c.g, &self.mu, &self.attempts[k].w, &self.coin, &self.d1, k)
            {
                self.stage.push(Place { k, pick, shift });
            }
            self.done += 1;
        }
        if self.stage.is_empty() {
            return Ok(Next::Spent(self.name()));
        }
        let mut head = self.name().to_vec();
        if !three {
            head.push(from as u8);
        }
        head.push((self.done - from) as u8);
        if three {
            head.extend_from_slice(&c.pools[at].counter.to_le_bytes());
            c.pools[at].counter += self.stage.len() as u16;
        }
        let out = self.asks(three, &head, &tails);
        self.awaits = Awaits::Test;
        Ok(Next::Test(self, out))
    }
    /// The requests head || tail, which enter the digests pb of three signers.
    fn asks(&mut self, three: bool, head: &[u8], tails: &[Vec<u8>]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for at in 0..tails.len() {
            out.push(join(head, &tails[at]));
            if three {
                self.digests[at] = stage::asked(&self.digests[at], &out[at]);
            }
        }
        out
    }
    /// The word of a stage, and the values o that each place lacks.
    fn word(&self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<(u64, Vec<Vec<u8>>), Abort> {
        let (row, s) = (c.g.row(), self.stage.len());
        let (size, width, bits) = (row.circle(), row.bits as usize, stage::reply_bits(row, s));
        c.lengths(replies, bits.div_ceil(8))?;
        let (mut word, mut told) = (0, Vec::new());
        for at in 0..3 {
            if !holds_bits(&replies[at], bits) {
                return Err(Abort::Malformed);
            }
            let (leader, holder, mut from) = (&replies[(at + 1) % 3], &replies[(at + 2) % 3], 2 * s * width);
            let mut lacked = Bits::new(s * width);
            for k in 0..s {
                let veiled = bits_at(leader, width * k, width) + size as u64;
                let o = (veiled - bits_at(holder, width * (s + k), width)) as usize % size;
                lacked.put(o as u64, width);
                let row = bits_at(&replies[at], from + (s - k) * o, s - k);
                word ^= (row ^ bits_at(&replies[at], from + (s - k) * size, s - k)) << k;
                from += (s - k) * (size + 1);
            }
            told.push(lacked.bytes.0.to_vec());
        }
        Ok((word, told))
    }
    fn scored(mut self, c: &mut Coordinator, replies: &[Vec<u8>]) -> Result<Next, Abort> {
        let (word, told) = self.word(c, replies)?;
        if word == 0 {
            return self.test(c, told);
        }
        self.called = word.trailing_zeros() as usize;
        let out = self.asks(true, &join(&self.name(), &[self.called as u8 + 1]), &told);
        self.awaits = Awaits::Call;
        Ok(Next::Call(self, out))
    }
    /// The halves of three signers less their seals, and the Reclaim requests.
    fn unsealed(&self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<Unsealed, Abort> {
        c.lengths(replies, PART + 64)?;
        let (mut seals, mut parts, mut out) = (vec![[0u8; 32]; 3], Vec::new(), Vec::new());
        for at in 0..3 {
            let others = partners(Form::Three, at);
            xor(&mut seals[others[0]], &replies[at][PART..PART + 32]);
            xor(&mut seals[others[1]], &replies[at][PART + 32..]);
        }
        for at in 0..3 {
            let mut m = read_part(&replies[at][..PART])?;
            let mask = stage::sealing(&self.digests[at], c.places[at], &seals[at]);
            for p in 0..HALF_Z {
                m[p] = sub(m[p], mask.0[p], P);
            }
            parts.push(m);
            out.push(join(&self.name(), &seals[at]));
        }
        Ok((parts, out))
    }
    /// The first chain values, from the values of mate and start at the head of each reply.
    fn begin(&mut self, c: &Coordinator, replies: &[Vec<u8>], d: &Digest) {
        for g in 0..2 {
            let mates = join(&replies[2 * g][..32], &replies[2 * g + 1][..32]);
            let starts = join(&replies[2 - 2 * g][32..64], &replies[3 - 2 * g][32..64]);
            let group = sets::only(c.places[2 * g]) | sets::only(c.places[2 * g + 1]);
            self.digests[g] = *chain::begin(c.g.form(), d, group, &join(&mates, &starts)).0;
        }
    }
    /// Opens the bodies in order, up to the first pass.
    fn flagged(mut self, c: &mut Coordinator, replies: &[Vec<u8>]) -> Result<Next, Abort> {
        let (s, w) = (self.stage.len(), self.plan.slots);
        let flags = if self.digests[0] == self.d1 { 64 } else { 0 };
        let (keys, slots) = (flags + s.div_ceil(8), flags + s.div_ceil(8) + 32 * s);
        c.lengths(replies, slots + PART * w)?;
        Coordinator::flags(replies, flags, s)?;
        if flags > 0 {
            self.begin(c, replies, &list::opened(&c.g, &self.d1, &self.coin));
        }
        let (mut used, mut m, mut end, mut shown) = ([0; 2], 0, End::Miss, Vec::new());
        while m < s && end == End::Miss {
            let (bits, opened) = self.bodies(c, replies, flags, keys, m);
            end = self.follow(c.g.form(), &bits, &opened, &mut used);
            shown = opened;
            m += 1;
        }
        match end {
            End::Miss => self.test(c, vec![Vec::new(); 4]),
            End::Differ => Err(Abort::Nobody),
            End::Full => Ok(Next::Spent(self.name())),
            End::Pass => {
                self.called = m - 1;
                self.passed(c, replies, &shown, [slots + PART * used[0], slots + PART * used[1]])
            }
        }
    }
    /// The flags and the keys of all places in the bodies of place m of the stage.
    fn bodies(
        &self,
        c: &Coordinator,
        replies: &[Vec<u8>],
        flags: usize,
        keys: usize,
        m: usize,
    ) -> ([u8; 4], Vec<u8>) {
        let (mut bits, mut shown) = ([0u8; 4], vec![0u8; 128]);
        for at in 0..4 {
            let taken = &self.taken[32 * at..32 * (at + 1)];
            let pad = chain::body_pad(c.g.form(), &self.digests[at / 2], c.places[at], taken);
            bits[at] = (pad.0[0] ^ (replies[at][flags + m / 8] >> (m % 8))) & 1;
            shown[32 * at..32 * (at + 1)].copy_from_slice(&pad.0[1..]);
            xor(&mut shown[32 * at..32 * (at + 1)], &replies[at][keys + 32 * m..keys + 32 * (m + 1)]);
        }
        (bits, shown)
    }
    /// What the flags of a place show. After a miss it forms the next chain values and counts the used slots.
    fn follow(&mut self, form: Form, bits: &[u8; 4], shown: &[u8], used: &mut [usize; 2]) -> End {
        if bits[0] != bits[1] || bits[2] != bits[3] {
            return End::Differ;
        }
        if bits[0] == 1 && bits[2] == 1 {
            return End::Pass;
        }
        for g in 0..2 {
            let far = if bits[2 * g] == 1 { shown[64 - 64 * g..128 - 64 * g].to_vec() } else { vec![0; 64] };
            self.digests[g] = *chain::next(form, &self.digests[g], bits[2 * g], &far).0;
            used[g] += usize::from(bits[2 * g]);
        }
        let w = self.plan.slots;
        if w > 0 && (used[0] == w || used[1] == w) { End::Full } else { End::Miss }
    }
    /// The Call requests at the first pass. In the form with slots the parts open at once, from the places at.
    fn passed(
        mut self,
        c: &mut Coordinator,
        replies: &[Vec<u8>],
        keys: &[u8],
        at: [usize; 2],
    ) -> Result<Next, Abort> {
        let (form, head) = (c.g.form(), join(&self.name(), &[self.stage[self.called].k as u8]));
        let (mut out, mut parts) = (Vec::new(), Vec::new());
        self.awaits = Awaits::Call;
        for m in 0..4 {
            let g = m / 2;
            let show = chain::show(form, &self.digests[g], &keys[64 - 64 * g..128 - 64 * g]);
            out.push(join(&head, &show.0[..]));
            if self.plan.slots > 0 {
                let taken = &self.taken[32 * m..32 * (m + 1)];
                let mut x = chain::slot_pad(form, &self.digests[g], &show.0, c.places[m], taken);
                xor(&mut x.0, &replies[m][at[g]..at[g] + PART]);
                match response::unpacked(&x.0) {
                    Some(part) => parts.push(part),
                    None => return Err(Abort::Nobody),
                }
            }
        }
        if self.plan.slots > 0 { Ok(self.finish(c, &parts, out)) } else { Ok(Next::Call(self, out)) }
    }
    /// Adds the parts, the shift and the offset modulo p', lifts the sum and runs Combine. A false key leaves a mask on
    /// a part and its party unable to free its places, so outside Pairs many long values spend the list. There the list
    /// stays open until the showings, so it ends whole with the pool of any of its attempts.
    fn finish(mut self, c: &mut Coordinator, parts: &[Vec<u32>], showings: Vec<Vec<u8>>) -> Next {
        let (x, from) = (&self.stage[self.called], crate::halves::sources(c.g.form()));
        let (offset, mut z, mut long) = (rime::parts::offset(65, x.pick.offset), vec![[0u32; 256]; L1], 0);
        for p in 0..2 * HALF_Z {
            let (pair, l, i) = (from[p / HALF_Z], p / 256, p % 256);
            let sum = add(parts[pair[0]][p % HALF_Z], parts[pair[1]][p % HALF_Z], P);
            let v = add(sum, response::residue(i64::from(x.shift[l][i] + offset[l][i])), P);
            long += usize::from(v > P / 4 && v < P - P / 4);
            z[l][i] = ring::from_signed(if v > P / 2 { v as i32 - P as i32 } else { v as i32 });
        }
        if long >= 160 && !showings.is_empty() {
            return Next::Spent(self.name());
        }
        let mut sig = vec![0; MlDsa65.sig_len()];
        let made = c.g.public.assemble(&x.pick.ctilde, &z, &x.pick.w1, &mut sig);
        let good = made && crate::ext::verify_stock(&c.g.pk, &self.ctx, &self.msg, &sig);
        if showings.is_empty() || c.keeps(&self.attempts) {
            c.put_back(self.attempts.split_off(x.k + 1));
        }
        Next::Released(if good { Some(sig) } else { None }, showings)
    }
    /// Takes the replies of all places to the last requests. After a refusal the parties close the list.
    pub fn step(mut self, c: &mut Coordinator, replies: &[Vec<u8>]) -> Result<Next, Abort> {
        let three = c.g.form() == Form::Three;
        if self.gid != c.g.gid || c.pool(&self.pool).is_err() {
            return Err(Abort::Refused);
        }
        if self.awaits == Awaits::List {
            self.toss(c, replies)?;
            let tails = vec![self.coin.clone(); replies.len()];
            self.test(c, tails)
        } else if self.awaits == Awaits::Test {
            if three { self.scored(c, replies) } else { self.flagged(c, replies) }
        } else if three {
            let (parts, showings) = self.unsealed(c, replies)?;
            Ok(self.finish(c, &parts, showings))
        } else {
            c.lengths(replies, PART)?;
            let mut parts = Vec::new();
            for at in 0..4 {
                parts.push(read_part(&replies[at])?);
            }
            Ok(self.finish(c, &parts, Vec::new()))
        }
    }
}
fn read_part(b: &[u8]) -> Result<Vec<u32>, Abort> {
    match response::unpacked(b) {
        Some(x) => Ok(x),
        None => Err(Abort::Malformed),
    }
}

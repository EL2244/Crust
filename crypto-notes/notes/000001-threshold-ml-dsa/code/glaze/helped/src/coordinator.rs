//! The steps of the coordinator. It holds no secret, and nothing rests on its honesty but the end of a session. Lists
//! of replies follow the pool's places or a block's active signers, but those to Reveal follow party numbers.
use crate::Abort;
use crate::key::Group;
use crate::names as own;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::engine::Coins;
use pingo::engine::Layout;
use pingo::engine::Relay;
use pingo::engine::Replies;
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names;
use pingo::names::CELL_BYTES;
use pingo::names::HASH;
use pingo::names::SD;
use pingo::params::FORMAT;
use pingo::params::MOST_ATTEMPTS;
use pingo::params::Q;
use pingo::steer;
use pingo::steer::Pick;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;

/// The coordinator of one pool.
pub struct Coordinator {
    group: Arc<Group>,
    /// The parties by place.
    order: Vec<usize>,
    request: Vec<u8>,
    layout: Layout,
    pid: Digest,
    relay: Option<Relay>,
    coins: Coins,
    lst: Digest,
    tr: Digest,
}

/// A committed block.
pub struct Committed {
    pid: Digest,
    b: usize,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

/// A block on a message.
pub struct Session {
    block: Committed,
    approvers: u64,
    mu: Digest,
    ct: Digest,
    sds: Vec<[u8; SD]>,
    /// The pick and the bytes that name the called attempt: its number, commitment hash and scores.
    call: Option<(Box<Pick>, Vec<u8>)>,
    view: Digest,
}

/// What follows a round of the engine.
pub enum After {
    /// One more round of the engine, with this message for all.
    Coins(Vec<u8>),
    /// The engine's last replies, by place, which the signers answer with Roots.
    Roots(Vec<Vec<u8>>),
}

pub(crate) fn lengths(replies: &[Vec<u8>], count: usize, len: usize) -> Result<(), Abort> {
    let mut fine = replies.len() == count;
    for i in 0..replies.len() {
        fine &= replies[i].len() == len;
    }
    if fine { Ok(()) } else { Err(Abort::Malformed) }
}

/// The coefficients, from the lowest, of the polynomial with these values at 1, 2, and so on.
pub(crate) fn coefficients(values: &[Fe]) -> Vec<Fe> {
    let n = values.len();
    let mut out = vec![Fe::ZERO; n];
    for j in 0..n {
        let (mut basis, mut below) = (vec![Fe::ZERO; n], Fe::ONE);
        basis[0] = Fe::ONE;
        for l in 0..n {
            if l != j {
                for i in (1..n).rev() {
                    basis[i] = basis[i - 1] - basis[i] * Fe::small(l as u64 + 1);
                }
                basis[0] = -(basis[0] * Fe::small(l as u64 + 1));
                below = below * Fe::signed(j as i128 - l as i128);
            }
        }
        let weight = values[j] * below.inverse();
        for i in 0..n {
            out[i] = out[i] + weight * basis[i];
        }
    }
    out
}

/// Adds the parts at the start of a reply to the keys.
fn add_parts(r: &mut Reader, keys: &mut [Fe]) -> Result<(), Abort> {
    for m in 0..keys.len() {
        keys[m] = keys[m] + r.field()?;
    }
    Ok(())
}

/// Adds a response to the sum.
pub(crate) fn add_response(values: &[u32], z: &mut [Poly]) -> Result<(), Abort> {
    for x in 0..values.len() {
        if values[x] >= ring::Q {
            return Err(Abort::Malformed);
        }
        z[x / 256][x % 256] = ring::add(z[x / 256][x % 256], values[x]);
    }
    Ok(())
}

/// Adds one reply to Answer.
fn add_reply(reply: &[u8], active: bool, keys: &mut [Fe], z: &mut [Poly]) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    add_parts(&mut r, keys)?;
    if active {
        add_response(&wire::unpack(r.take(names::RESPONSE)?, 23, 5 * 256)?, z)?;
    }
    r.done()
}

/// Adds all replies to Answer, by place.
fn add_replies(
    g: &Group,
    b: usize,
    replies: &[Vec<u8>],
    keys: &mut [Fe],
    z: &mut [Poly],
) -> Result<(), Abort> {
    for p in 0..replies.len() {
        add_reply(&replies[p], g.slot(b, p).is_some(), keys, z)?;
    }
    Ok(())
}

/// The strings one after another.
pub(crate) fn joined(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        out.extend_from_slice(&parts[i]);
    }
    out
}

/// The same without the string at one place.
fn others(parts: &[Vec<u8>], place: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        if i != place {
            out.extend_from_slice(&parts[i]);
        }
    }
    out
}

/// Refuses a message of Roots that has not the length for its place.
fn root_lengths(g: &Group, layout: Layout, replies: &[Vec<u8>]) -> Result<(), Abort> {
    for p in 0..replies.len() {
        if replies[p].len() != own::roots_len(g, layout, p) {
            return Err(Abort::Malformed);
        }
    }
    Ok(())
}

/// The points at the first count places.
fn first_points(replies: &[Vec<u8>], count: usize) -> Result<Vec<Fe>, Abort> {
    let mut points = Vec::new();
    for p in 0..count {
        points.push(Reader::new(&replies[p]).field()?);
    }
    Ok(points)
}

/// Adds the padded cells of each commitment, and lists the cm.
pub(crate) fn add_cells(replies: &[Vec<u8>], cms: &mut Vec<u8>, sum: &mut [u32]) -> Result<(), Abort> {
    for a in 0..replies.len() {
        cms.extend_from_slice(&replies[a][..64]);
        let cells = wire::unpack(&replies[a][64..], 10, sum.len())?;
        for x in 0..sum.len() {
            sum[x] = (sum[x] + cells[x]) & 1023;
        }
    }
    Ok(())
}

/// The request of Reveal: its head, the padded sum or its digest, and mu for a helper.
fn told(head: &[u8], cells: &[u8], approves: bool, mu: &Digest) -> Vec<u8> {
    let mut out = head.to_vec();
    out.extend_from_slice(cells);
    if !approves {
        out.extend_from_slice(mu);
    }
    out
}

/// Appends the sd of a reply.
fn read_sd(reply: &[u8], sds: &mut Vec<[u8; SD]>) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    sds.push(r.array::<SD>()?);
    r.done()
}

/// The same for the reply of each of these parties.
fn read_sds(parties: &[usize], replies: &[Vec<u8>], sds: &mut Vec<[u8; SD]>) -> Result<(), Abort> {
    for a in 0..parties.len() {
        read_sd(&replies[parties[a]], sds)?;
    }
    Ok(())
}

/// Removes the cover of party j from the sd of each keeper.
fn lift_covers(
    ct: &Digest,
    j: usize,
    keepers: &[usize],
    r: &mut Reader,
    sds: &mut [[u8; SD]],
) -> Result<(), Abort> {
    for a in 0..keepers.len() {
        names::cover(ct, j, keepers[a], r.take(32)?, &mut sds[a]);
    }
    Ok(())
}

/// The same on the whole reply of j.
fn uncover(
    ct: &Digest,
    j: usize,
    keepers: &[usize],
    reply: &[u8],
    sds: &mut [[u8; SD]],
) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    lift_covers(ct, j, keepers, &mut r, sds)?;
    r.done()
}

/// The same for each party of the group waiting.
fn uncover_all(
    ct: &Digest,
    waiting: u64,
    keepers: &[usize],
    replies: &[Vec<u8>],
    sds: &mut [[u8; SD]],
) -> Result<(), Abort> {
    for j in 0..replies.len() {
        if (waiting >> j) & 1 == 1 {
            uncover(ct, j, keepers, &replies[j], sds)?;
        }
    }
    Ok(())
}

/// The scores of attempt k.
pub(crate) fn scores_of(replies: &[Vec<u8>], k: usize) -> Result<Vec<u16>, Abort> {
    let mut scores = Vec::with_capacity(replies.len());
    for a in 0..replies.len() {
        scores.push(Reader::new(&replies[a][2 * k..2 * k + 2]).score()?);
    }
    Ok(scores)
}

/// Appends them as bytes.
pub(crate) fn add_scores(replies: &[Vec<u8>], k: usize, out: &mut Vec<u8>) {
    for a in 0..replies.len() {
        out.extend_from_slice(&replies[a][2 * k..2 * k + 2]);
    }
}

/// The request of Answer for a place: the head, then the proofs of the other active signers.
fn with_proofs(head: &[u8], actives: &[usize], place: usize, proofs: &[Vec<u8>]) -> Vec<u8> {
    let mut out = head.to_vec();
    for a in 0..actives.len() {
        if place != actives[a] {
            out.extend_from_slice(&proofs[a]);
        }
    }
    out
}

impl Coordinator {
    /// A pool for a signer set and, on a row that names them, its active signers, with the request of Name.
    pub fn new(
        group: Arc<Group>,
        set: &[usize],
        active: &[usize],
        layout: Layout,
    ) -> Result<(Coordinator, Vec<u8>), Abort> {
        let small = layout.blocks < MOST_ATTEMPTS && layout.attempts < MOST_ATTEMPTS;
        if !small || group.plan.forms() != 0 || layout.count() == 0 || layout.count() > MOST_ATTEMPTS {
            return Err(Abort::Refused);
        }
        let (order, request) = (group.places(set, active)?, own::request(set, layout, active));
        let (coins, zero) = (Coins { masked: Vec::new(), digest: [0; 64] }, [0; 64]);
        let out = request.clone();
        Ok((
            Coordinator { group, order, request, layout, pid: zero, relay: None, coins, lst: zero, tr: zero },
            out,
        ))
    }

    /// The parties by place.
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    /// The places of the active signers of a block.
    pub fn actives(&self, b: usize) -> Vec<usize> {
        self.group.actives(b)
    }

    /// Takes the fresh bytes, and gives their list for all.
    pub fn named(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.order.len(), 32)?;
        let list = joined(replies);
        self.pid = names::pool(&self.group.kid, &self.request, &list);
        Ok(list)
    }

    /// Takes the messages of a round of the engine.
    pub fn coins(&mut self, replies: &[Vec<u8>]) -> Result<After, Abort> {
        let mut relay = match self.relay.take() {
            Some(relay) => relay,
            None => Relay::new(&self.group.d, &self.pid, self.layout),
        };
        let next = relay.round(replies);
        self.relay = Some(relay);
        match next? {
            Replies::All(message) => Ok(After::Coins(message)),
            Replies::Last(messages, coins) => {
                self.coins = coins;
                Ok(After::Roots(messages))
            }
        }
    }

    /// Takes dealt coins in place of the engine's.
    #[cfg(feature = "dealer")]
    pub fn coins_dealt(&mut self, coins: Coins) {
        self.coins = coins;
    }

    /// Takes the messages of Roots, and gives each signer those of the others.
    pub fn rooted(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let t = self.order.len();
        if self.coins.masked.len() != self.layout.count() {
            return Err(Abort::Refused);
        }
        if replies.len() != t {
            return Err(Abort::Malformed);
        }
        root_lengths(&self.group, self.layout, replies)?;
        self.lst = names::list(&self.pid, replies);
        let mut out = Vec::with_capacity(t);
        for p in 0..t {
            out.push(others(replies, p));
        }
        Ok(out)
    }

    /// Takes the points of the toss, and gives the coefficients for all.
    pub fn tossed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.order.len(), 32)?;
        let points = first_points(replies, self.group.d.row.f + 1)?;
        let (all, mut out) = (coefficients(&points), Vec::new());
        for i in 0..all.len() {
            out.extend_from_slice(&all[i].encode());
        }
        self.tr = names::turn(&self.lst, &self.coins, &out);
        Ok(out)
    }

    /// The request of Commit, for the active signers of a block.
    pub fn commit(&self, b: usize) -> Vec<u8> {
        number(b).to_vec()
    }

    /// Takes the commitments of the active signers, and adds their padded cells.
    pub fn committed(&self, b: usize, replies: &[Vec<u8>]) -> Result<Committed, Abort> {
        if b >= self.layout.blocks || self.coins.masked.len() != self.layout.count() {
            return Err(Abort::Refused);
        }
        let count = self.layout.attempts * names::CELLS;
        lengths(replies, self.group.d.row.active, 64 + self.layout.attempts * CELL_BYTES)?;
        let (mut cms, mut sum) = (Vec::new(), vec![0u32; count]);
        add_cells(replies, &mut cms, &mut sum)?;
        let mut padded = Vec::new();
        wire::pack(&sum, 10, &mut padded);
        Ok(Committed { pid: self.pid, b, cms, padded })
    }

    /// Refuses a block of another pool.
    fn owns(&self, block: &Committed) -> Result<(), Abort> {
        if block.pid == self.pid && block.b < self.layout.blocks { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The keepers of a block as a group, which is the request to an approver outside the signer set.
    pub fn keepers(&self, b: usize) -> Vec<u8> {
        let actives = self.actives(b);
        own::group(&self.order, &actives[..self.group.d.row.f + 1]).to_le_bytes().to_vec()
    }

    /// The requests of Reveal on a message for these approvers, by place.
    pub fn reveal(
        &self,
        block: Committed,
        approvers: u64,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.owns(&block)?;
        let mu = mldsa::hash::mu(&self.group.public.tr, ctx, msg).ok_or(Abort::Refused)?;
        if self.group.plan.approving(approvers, own::all(&self.order)) {
            Ok(self.ask(block, approvers, mu))
        } else {
            Err(Abort::Refused)
        }
    }

    /// The same for any set and any mu.
    #[cfg(feature = "lab")]
    pub fn reveal_any(&self, block: Committed, approvers: u64, mu: Digest) -> (Session, Vec<Vec<u8>>) {
        self.ask(block, approvers, mu)
    }

    fn ask(&self, block: Committed, approvers: u64, mu: Digest) -> (Session, Vec<Vec<u8>>) {
        let (g, b) = (&*self.group, block.b);
        let sum = names::sum(&self.pid, b, &block.padded);
        let mut head = number(b).to_vec();
        head.extend_from_slice(&approvers.to_le_bytes());
        head.extend_from_slice(&block.cms);
        let mut out = Vec::with_capacity(self.order.len());
        for p in 0..self.order.len() {
            let approves = (approvers >> self.order[p]) & 1 == 1;
            if g.slot(b, p).is_some() {
                out.push(told(&head, &block.padded, approves, &mu));
            } else {
                out.push(told(&head, &sum, approves, &mu));
            }
        }
        let ct = own::content(&self.tr, b, &mu, approvers, &block.cms, &sum);
        (Session { block, approvers, mu, ct, sds: Vec::new(), call: None, view: [0; 64] }, out)
    }

    /// Takes the replies to Reveal by party, with an empty one for each holder that was not asked. An approver
    /// outside the signer set replies to the request keepers, now or for an earlier block on the same message and
    /// keepers. It removes the covers, and gives the request of Score.
    pub fn revealed(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        let (row, b) = (&self.group.d.row, s.block.b);
        let parties = self.parties(b);
        if replies.len() != row.n {
            return Err(Abort::Malformed);
        }
        s.sds.clear();
        read_sds(&parties, replies, &mut s.sds)?;
        // Named active signers rise with their places, so both kinds of reply follow the slots.
        let waiting = (s.approvers | own::all(&self.order)) & !own::all(&parties);
        uncover_all(&s.ct, waiting, &parties[..row.f + 1], replies, &mut s.sds)?;
        let mut out = number(b).to_vec();
        for a in 0..s.sds.len() {
            out.extend_from_slice(&s.sds[a]);
        }
        Ok(out)
    }

    /// The active signers of a block.
    fn parties(&self, b: usize) -> Vec<usize> {
        let (actives, mut out) = (self.actives(b), Vec::new());
        for a in 0..actives.len() {
            out.push(self.order[actives[a]]);
        }
        out
    }

    /// Whether each sd opens its cm. If one does not, Score would use the block up, so the caller holds it back, drops
    /// the approval keys that it kept, and asks for them again or takes the next block.
    pub fn opened(&self, s: &Session) -> bool {
        let (b, parties) = (s.block.b, self.parties(s.block.b));
        let whole = self.owns(&s.block).is_ok() && s.sds.len() == parties.len();
        whole && names::open(&self.pid, b, &parties, &s.block.cms, &s.block.padded, &s.sds).is_ok()
    }

    /// Takes the scores, and calls the first attempt that passes: its number and the request of Prove.
    pub fn scored(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.scored_from(s, replies, 0)
    }

    /// How many attempts of the block have scores whose sum lies in the window.
    pub fn passing(&self, s: &Session, replies: &[Vec<u8>]) -> Result<usize, Abort> {
        self.owns(&s.block)?;
        let (d, count, mut out) = (&self.group.d, self.layout.attempts, 0);
        lengths(replies, d.row.active, 2 * count)?;
        for k in 0..count {
            let scores = scores_of(replies, k)?;
            out += names::passes(d, self.coins.masked[s.block.b * count + k], &scores) as usize;
        }
        Ok(out)
    }

    /// Calls the first attempt that passes from a number on. Any rule that picks among passing attempts serves.
    pub fn scored_from(
        &self,
        s: &mut Session,
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.owns(&s.block)?;
        let (g, b, count) = (&*self.group, s.block.b, self.layout.attempts);
        lengths(replies, g.d.row.active, 2 * count)?;
        if s.sds.len() != g.d.row.active {
            return Err(Abort::Refused);
        }
        let cells = names::open(&self.pid, b, &self.parties(b), &s.block.cms, &s.block.padded, &s.sds)?;
        let Some((k, pick)) = self.first_pick(b, &s.mu, &cells, replies, from)? else { return Ok(None) };
        let (mut call, mut out) = (number(k).to_vec(), number(b).to_vec());
        call.extend_from_slice(&pick.c_tilde[..HASH]);
        add_scores(replies, k, &mut call);
        out.extend_from_slice(&number(k));
        add_scores(replies, k, &mut out);
        s.call = Some((pick, call));
        Ok(Some((k, out)))
    }

    /// The pick of attempt k, if its scores pass and the steering finds one.
    fn pick(
        &self,
        b: usize,
        mu: &Digest,
        cells: &[[u16; 256]],
        replies: &[Vec<u8>],
        k: usize,
    ) -> Result<Option<Box<Pick>>, Abort> {
        let (g, scores) = (&*self.group, scores_of(replies, k)?);
        if names::passes(&g.d, self.coins.masked[b * self.layout.attempts + k], &scores) {
            Ok(steer::steer(&g.steering, mu, &cells[6 * k..6 * k + 6], g.d.row.active))
        } else {
            Ok(None)
        }
    }

    /// The first attempt from a number on that has a pick.
    fn first_pick(
        &self,
        b: usize,
        mu: &Digest,
        cells: &[[u16; 256]],
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Box<Pick>)>, Abort> {
        for k in from..self.layout.attempts {
            if let Some(pick) = self.pick(b, mu, cells, replies, k)? {
                return Ok(Some((k, pick)));
            }
        }
        Ok(None)
    }

    /// Takes the proofs, and gives the requests of Answer by place.
    pub fn proved(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let d = &self.group.d;
        lengths(replies, d.row.active, names::proof_len(d, self.layout))?;
        let Some((_, call)) = &s.call else { return Err(Abort::Refused) };
        let (actives, mut head) = (self.actives(s.block.b), number(s.block.b).to_vec());
        head.extend_from_slice(call);
        let mut out = Vec::with_capacity(d.row.t);
        for p in 0..d.row.t {
            out.push(with_proofs(&head, &actives, p, replies));
        }
        s.view = names::view(&s.ct, call, replies).0;
        Ok(out)
    }

    /// Takes the replies to Answer by place. It sums the keys, removes the locks and gives the signature, or None if
    /// the sum does not fit the format, as it does not after a false score.
    pub fn answered(&self, s: Session, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let (g, b) = (&*self.group, s.block.b);
        let row = &g.d.row;
        let Some((pick, _)) = s.call else { return Err(Abort::Refused) };
        if replies.len() != row.t {
            return Err(Abort::Malformed);
        }
        let (mut keys, mut z) = (vec![Fe::ZERO; row.f + 1], vec![[0u32; 256]; 5]);
        add_replies(g, b, replies, &mut keys, &mut z)?;
        let actives = self.actives(b);
        for m in 0..keys.len() {
            names::shift(&mut names::lock(&s.view, self.order[actives[m]], &keys[m]), false, &mut z);
        }
        let (c, mut sum) = (names::challenge(&pick.c_tilde).0, steer::offset(FORMAT, &pick));
        for l in 0..5 {
            ring::sub_assign(&mut z[l], &ring::multiply(&c, &g.fraction[l]));
            for i in 0..256 {
                sum[l][i] = ring::centre((sum[l][i] + z[l][i] as i64).rem_euclid(Q) as u32) as i64;
            }
        }
        Ok(g.public.finish(&pick.c_tilde, &sum, &pick.w1))
    }
}

impl Coordinator {
    /// pid, lst and tr.
    pub fn names(&self) -> [&Digest; 3] {
        [&self.pid, &self.lst, &self.tr]
    }
}

impl Session {
    /// The content of the block.
    pub fn content(&self) -> &Digest {
        &self.ct
    }

    /// The view of the call.
    pub fn view(&self) -> &Digest {
        &self.view
    }
}

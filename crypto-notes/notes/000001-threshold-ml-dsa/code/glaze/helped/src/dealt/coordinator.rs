//! The steps of the coordinator on dealt masks. It holds no secret. Lists of replies follow the places.
use super::deal::Deal;
use super::engine::Relay;
use super::engine::Replies;
use super::fp;
use super::fp::Ext;
use super::gf;
use super::gf::Big;
use super::names as own;
use crate::Abort;
use crate::Layout;
use crate::coordinator::add_response;
use crate::key::Group;
use glaze::steer;
use glaze::steer::Pick;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::engine::Coins;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names;
use pingo::names::HASH;
use pingo::names::SD;
use pingo::params::MOST_ATTEMPTS;
use pingo::params::Q;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;

/// The coordinator of one pool.
pub struct Coordinator {
    group: Arc<Group>,
    steering: steer::Table,
    layout: Layout,
    pid: Digest,
    relay: Option<Relay>,
    coins: Coins,
    lst: Digest,
    tr: Digest,
    linked: Digest,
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
    mu: Digest,
    ct: Digest,
    sds: Vec<[u8; SD]>,
    /// The pick and the bytes that name the called attempt: its number, commitment hash and scores.
    call: Option<(Box<Pick>, Vec<u8>)>,
    view: Digest,
}

/// What follows a round of the engine, by place.
pub enum After {
    /// One more round of the engine.
    Coins(Vec<Vec<u8>>),
    /// The engine's last replies, which the signers answer with Roots.
    Roots(Vec<Vec<u8>>),
}

fn lengths(replies: &[Vec<u8>], count: usize, len: usize) -> Result<(), Abort> {
    let mut fine = replies.len() == count;
    for i in 0..replies.len() {
        fine &= replies[i].len() == len;
    }
    if fine { Ok(()) } else { Err(Abort::Malformed) }
}

/// Cuts each reply into the len bytes that all read and a listing. It gives these bytes, and for each place a head,
/// then those of each other signer with the part for this place.
fn hand(
    replies: &[Vec<u8>],
    deals: &[Deal],
    len: usize,
    head: &[u8],
) -> Result<(own::Each, own::Each), Abort> {
    if replies.len() != deals.len() {
        return Err(Abort::Malformed);
    }
    let (mut common, mut out) = (Vec::new(), vec![head.to_vec(); deals.len()]);
    hand_all(replies, deals, len, &mut common, &mut out)?;
    Ok((common, out))
}

fn hand_all(
    replies: &[Vec<u8>],
    deals: &[Deal],
    len: usize,
    common: &mut own::Each,
    out: &mut [Vec<u8>],
) -> Result<(), Abort> {
    for p in 0..deals.len() {
        hand_one(&replies[p], &deals[p], p, len, out)?;
        common.push(replies[p][..len].to_vec());
    }
    Ok(())
}

/// The same for the reply of one place.
fn hand_one(reply: &[u8], deal: &Deal, p: usize, len: usize, out: &mut [Vec<u8>]) -> Result<(), Abort> {
    if reply.len() != len + deal.listing_len() {
        return Err(Abort::Malformed);
    }
    let parts = deal.parts(&reply[len..])?.1;
    for j in 0..out.len() {
        if j != p {
            out[j].extend_from_slice(&reply[..len]);
            out[j].extend_from_slice(&parts[j]);
        }
    }
    Ok(())
}

/// The strings one after another.
fn joined(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        out.extend_from_slice(&parts[i]);
    }
    out
}

/// Adds the padded cells of each commitment, and lists the cm.
fn add_cells(replies: &[Vec<u8>], bits: u32, cms: &mut Vec<u8>, sum: &mut [u32]) -> Result<(), Abort> {
    for p in 0..replies.len() {
        cms.extend_from_slice(&replies[p][..64]);
        let cells = wire::unpack(&replies[p][64..], bits, sum.len())?;
        for x in 0..sum.len() {
            sum[x] = (sum[x] + cells[x]) & ((1 << bits) - 1);
        }
    }
    Ok(())
}

/// The request of Reveal: what all get, and mu for a helper.
fn told(head: &[u8], approves: bool, mu: &Digest) -> Vec<u8> {
    let mut out = head.to_vec();
    if !approves {
        out.extend_from_slice(mu);
    }
    out
}

/// Appends the sd of each reply.
fn read_sds(replies: &[Vec<u8>], sds: &mut Vec<[u8; SD]>) -> Result<(), Abort> {
    for p in 0..replies.len() {
        sds.push(Reader::new(&replies[p]).array::<SD>()?);
    }
    Ok(())
}

/// The scores of attempt k.
fn scores_of(replies: &[Vec<u8>], k: usize) -> Result<Vec<u16>, Abort> {
    let mut scores = Vec::with_capacity(replies.len());
    for p in 0..replies.len() {
        scores.push(Reader::new(&replies[p][2 * k..2 * k + 2]).score()?);
    }
    Ok(scores)
}

/// Appends them as bytes.
fn add_scores(replies: &[Vec<u8>], k: usize, out: &mut Vec<u8>) {
    for p in 0..replies.len() {
        out.extend_from_slice(&replies[p][2 * k..2 * k + 2]);
    }
}

/// Reads the two values toward one keeper.
fn read_keys(r: &mut Reader) -> Result<(Ext, Big), Abort> {
    let key = Ext::decode(&r.array::<{ fp::EXT_BYTES }>()?).ok_or(Abort::Malformed)?;
    let twin = Big::decode(&r.array::<{ gf::BYTES }>()?).ok_or(Abort::Malformed)?;
    Ok((key, twin))
}

/// Adds the values at the start of a reply to the keys.
fn add_keys(r: &mut Reader, keys: &mut [(Ext, Big)]) -> Result<(), Abort> {
    for m in 0..keys.len() {
        let (key, twin) = read_keys(r)?;
        keys[m] = (keys[m].0 + key, keys[m].1.plus(&twin));
    }
    Ok(())
}

/// Adds one reply to Answer.
fn add_reply(reply: &[u8], keys: &mut [(Ext, Big)], z: &mut [Poly]) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    add_keys(&mut r, keys)?;
    add_response(&wire::unpack(r.take(names::RESPONSE)?, 23, 5 * 256)?, z)
}

/// Adds all replies to Answer.
fn add_replies(replies: &[Vec<u8>], keys: &mut [(Ext, Big)], z: &mut [Poly]) -> Result<(), Abort> {
    for p in 0..replies.len() {
        add_reply(&replies[p], keys, z)?;
    }
    Ok(())
}

impl Coordinator {
    /// A pool of all holders, with the request of Name.
    pub fn new(group: Arc<Group>, layout: Layout) -> Result<(Coordinator, Vec<u8>), Abort> {
        let small = layout.blocks < MOST_ATTEMPTS && layout.attempts < MOST_ATTEMPTS;
        if !group.plan.row().dealt || !small || layout.count() == 0 || layout.count() > MOST_ATTEMPTS {
            return Err(Abort::Refused);
        }
        let (coins, zero) = (Coins { masked: Vec::new(), digest: [0; 64] }, [0; 64]);
        let (request, steering) = (own::request(&group, layout), crate::key::dealt::steering(&group));
        let (pid, lst, tr, linked) = (zero, zero, zero, zero);
        Ok((Coordinator { group, steering, layout, pid, relay: None, coins, lst, tr, linked }, request))
    }

    fn t(&self) -> usize {
        self.group.d.row.t
    }

    /// Takes the fresh bytes, and gives their list for all.
    pub fn named(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.t(), 32)?;
        let list = joined(replies);
        self.pid = names::pool(&self.group.kid, &own::request(&self.group, self.layout), &list);
        Ok(list)
    }

    /// Takes the messages of a round of the engine.
    pub fn coins(&mut self, replies: &[Vec<u8>]) -> Result<After, Abort> {
        let mut relay = match self.relay.take() {
            Some(relay) => relay,
            None => Relay::new(&self.group.d, self.group.plan.receivers(), &self.pid, self.layout),
        };
        let next = relay.round(replies);
        self.relay = Some(relay);
        match next? {
            Replies::Each(messages) => Ok(After::Coins(messages)),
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

    /// Takes the messages of Roots, and gives the requests of Toss.
    pub fn rooted(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.coins.masked.len() != self.layout.count() {
            return Err(Abort::Refused);
        }
        let mut deals = Vec::with_capacity(self.t());
        for p in 0..self.t() {
            deals.push(own::pool_deal(&self.group, &self.pid, self.layout, p));
        }
        let (common, out) = hand(replies, &deals, own::rooted_len(self.layout), &[])?;
        self.lst = names::list(&self.pid, &common);
        Ok(out)
    }

    /// Takes the openings of the toss, and gives their list for all, the request of Link.
    pub fn tossed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.t(), 32)?;
        let list = joined(replies);
        self.tr = own::turn(&self.lst, &self.coins, &list);
        Ok(list)
    }

    /// Takes the messages of Link, and gives the messages of Ready.
    pub fn linked(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut deals = Vec::with_capacity(self.t());
        for p in 0..self.t() {
            deals.push(own::link_deal(&self.group, &self.pid, self.layout, p));
        }
        let (common, out) = hand(replies, &deals, own::linked_len(self.layout), &[])?;
        self.linked = own::linked(&self.tr, &common).0;
        Ok(out)
    }

    /// The request of Commit.
    pub fn commit(&self, b: usize) -> Vec<u8> {
        number(b).to_vec()
    }

    /// Takes the commitments, and adds their padded cells.
    pub fn committed(&self, b: usize, replies: &[Vec<u8>]) -> Result<Committed, Abort> {
        if b >= self.layout.blocks || self.coins.masked.len() != self.layout.count() {
            return Err(Abort::Refused);
        }
        let (count, bits) = (self.layout.attempts * names::CELLS, self.group.plan.row().cell);
        lengths(replies, self.t(), 64 + own::cells_len(&self.group, self.layout))?;
        let (mut cms, mut sum) = (Vec::new(), vec![0u32; count]);
        add_cells(replies, bits, &mut cms, &mut sum)?;
        let mut padded = Vec::new();
        wire::pack(&sum, bits, &mut padded);
        Ok(Committed { pid: self.pid, b, cms, padded })
    }

    /// Refuses a block of another pool.
    fn owns(&self, block: &Committed) -> Result<(), Abort> {
        if block.pid == self.pid && block.b < self.layout.blocks { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The requests of Reveal on a message and a set of approvers. Those of helpers end in mu.
    pub fn reveal(
        &self,
        block: Committed,
        approvers: u64,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.owns(&block)?;
        let (g, b) = (&self.group, block.b);
        if !g.plan.approving(approvers, g.plan.all()) {
            return Err(Abort::Refused);
        }
        let mu = mldsa::hash::mu(&g.public.tr, ctx, msg).ok_or(Abort::Refused)?;
        let (mut head, mut out) = (number(b).to_vec(), Vec::with_capacity(self.t()));
        head.extend_from_slice(&approvers.to_le_bytes());
        head.extend_from_slice(&block.cms);
        head.extend_from_slice(&block.padded);
        for p in 0..self.t() {
            out.push(told(&head, (approvers >> p) & 1 == 1, &mu));
        }
        let sum = names::sum(&self.pid, b, &block.padded);
        let ct = crate::names::content(&self.linked, b, &mu, approvers, &block.cms, &sum);
        Ok((Session { block, mu, ct, sds: Vec::new(), call: None, view: [0; 64] }, out))
    }

    /// Takes the replies to Reveal, and gives the request of Score.
    pub fn revealed(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        lengths(replies, self.t(), SD)?;
        s.sds.clear();
        read_sds(replies, &mut s.sds)?;
        let mut out = number(s.block.b).to_vec();
        for p in 0..s.sds.len() {
            out.extend_from_slice(&s.sds[p]);
        }
        Ok(out)
    }

    /// Takes the scores, and calls the first attempt that passes from a number on: its number and the request of Prove.
    pub fn scored(
        &self,
        s: &mut Session,
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.owns(&s.block)?;
        let (g, b, count) = (&*self.group, s.block.b, self.layout.attempts);
        lengths(replies, self.t(), 2 * count)?;
        if s.sds.len() != self.t() {
            return Err(Abort::Refused);
        }
        let cells = own::open(g, self.layout, &self.pid, b, &s.block.cms, &s.block.padded, &s.sds)?;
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
        let scores = scores_of(replies, k)?;
        if own::passes(&self.group, self.coins.masked[b * self.layout.attempts + k], &scores) {
            Ok(steer::steer(&self.steering, mu, &cells[6 * k..6 * k + 6], self.t()))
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

    /// Takes the proofs, and gives the requests of Answer.
    pub fn proved(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let Some((_, call)) = &s.call else { return Err(Abort::Refused) };
        let (b, mut deals) = (s.block.b, Vec::with_capacity(self.t()));
        for p in 0..self.t() {
            deals.push(own::block_deal(&self.group, &self.pid, b, p));
        }
        let mut head = number(b).to_vec();
        head.extend_from_slice(call);
        let (common, out) = hand(replies, &deals, own::proof_len(self.layout), &head)?;
        s.view = own::view(&s.ct, call, &common).0;
        Ok(out)
    }

    /// Takes the replies to Answer. It sums the keys, removes the locks and gives the signature, or None if the sum
    /// does not fit the format, as it does not after a false score.
    pub fn answered(&self, s: Session, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let g = &*self.group;
        let Some((pick, _)) = s.call else { return Err(Abort::Refused) };
        lengths(replies, self.t(), own::answer_len(g))?;
        let keepers = g.d.row.f + 1;
        let (mut keys, mut z) = (vec![(Ext::ZERO, Big::ZERO); keepers], vec![[0u32; 256]; 5]);
        add_replies(replies, &mut keys, &mut z)?;
        for m in 0..keepers {
            names::shift(&mut own::lock(&s.view, m, &keys[m].0, &keys[m].1), false, &mut z);
        }
        let (c, mut sum) = (names::challenge(&pick.c_tilde).0, steer::offset(pingo::params::FORMAT, &pick));
        for l in 0..5 {
            ring::sub_assign(&mut z[l], &ring::multiply(&c, &g.fraction[l]));
            for i in 0..256 {
                sum[l][i] = ring::centre((sum[l][i] + z[l][i] as i64).rem_euclid(Q) as u32) as i64;
            }
        }
        Ok(g.public.finish(&pick.c_tilde, &sum, &pick.w1))
    }

    /// pid, lst, tr and tr'.
    pub fn names(&self) -> [&Digest; 4] {
        [&self.pid, &self.lst, &self.tr, &self.linked]
    }
}

impl Session {
    /// The view of the call.
    pub fn view(&self) -> &Digest {
        &self.view
    }
}

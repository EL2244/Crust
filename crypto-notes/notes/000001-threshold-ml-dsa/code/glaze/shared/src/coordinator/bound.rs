//! The coordinator of the bound form. It removes covers and seals, and passes no gate or pass on.
use super::After;
use super::Committed;
use super::Session;
use crate::Abort;
use crate::bound::Form;
use crate::bound::Group;
use crate::engine::Layout;
use crate::hash::Digest;
use crate::hash::number;
use crate::names;
use crate::names::HASH;
use crate::names::SD;
use crate::steer;
use crate::wire::Reader;

/// Messages by place or by slot.
type Each = Vec<Vec<u8>>;

/// The coordinator of one pool.
pub struct Coordinator {
    plain: super::Coordinator,
    request: Vec<u8>,
    late: bool,
}

impl Coordinator {
    /// A pool for a signer set, with the request of Name. It ends in 32 fresh bytes, so that an honest coordinator names a
    /// new pool also where all signers repeat theirs.
    pub fn new(
        group: &Group,
        set: &[usize],
        layout: Layout,
        fresh: &[u8; 32],
    ) -> Result<(Coordinator, Vec<u8>), Abort> {
        let (plain, mut request) = super::Coordinator::new(group.inner.clone(), set, layout)?;
        request.extend_from_slice(fresh);
        Ok((Coordinator { plain, request: request.clone(), late: group.form == Form::Late }, request))
    }

    /// The places of the active signers of a block.
    pub fn actives(&self, b: usize) -> Vec<usize> {
        self.plain.actives(b)
    }

    /// Takes the replies to Name, and gives their list for all. A pool takes one name.
    pub fn named(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let list = self.plain.named(replies)?;
        self.plain.pid = names::pool(&self.plain.group.kid, &self.request, &list);
        Ok(list)
    }

    /// Takes the messages of a round of the engine.
    pub fn coins(&mut self, replies: &[Vec<u8>]) -> Result<After, Abort> {
        self.plain.coins(replies)
    }

    /// Takes dealt coins in place of the engine's.
    #[cfg(feature = "dealer")]
    pub fn coins_dealt(&mut self, coins: crate::engine::Coins) {
        self.plain.coins_dealt(coins);
    }

    /// Takes the messages of Roots, and gives each signer those of the others.
    pub fn rooted(&mut self, replies: &[Vec<u8>]) -> Result<Each, Abort> {
        self.plain.rooted(replies)
    }

    /// Takes the points of the toss, and gives the coefficients for all.
    pub fn tossed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.plain.tossed(replies)
    }

    /// Under late binding, takes the replies to Ready by place, and gives each signer the exclusive or of the tags
    /// toward it.
    pub fn echoed(&self, replies: &[Vec<u8>]) -> Result<Each, Abort> {
        let t = self.plain.set.len();
        if !self.late {
            return Err(Abort::Refused);
        }
        super::lengths(replies, t, 32 * (t - 1))?;
        let mut out = vec![vec![0u8; 32]; t];
        for from in 0..t {
            for to in 0..t {
                if to != from {
                    let at = 32 * (to - usize::from(to > from));
                    for i in 0..32 {
                        out[to][i] ^= replies[from][at + i];
                    }
                }
            }
        }
        Ok(out)
    }

    /// The request of Commit, for the active signers of a block.
    pub fn commit(&self, b: usize) -> Vec<u8> {
        self.plain.commit(b)
    }

    /// Takes the commitments of the active signers, and adds their padded cells.
    pub fn committed(&self, b: usize, replies: &[Vec<u8>]) -> Result<Committed, Abort> {
        self.plain.committed(b, replies)
    }

    /// The requests of Reveal on a message, by place.
    pub fn reveal(&self, block: Committed, ctx: &[u8], msg: &[u8]) -> Result<(Session, Each), Abort> {
        self.plain.reveal(block, ctx, msg)
    }

    /// Parts the replies of all places. It gives for each slot the 32 bytes toward it from each other place, in the
    /// order of places, and the last bytes of its own reply.
    fn parted(&self, b: usize, replies: &[Vec<u8>], last: usize) -> Result<(Each, Each), Abort> {
        let actives = self.actives(b);
        if replies.len() != self.plain.set.len() {
            return Err(Abort::Malformed);
        }
        let (mut toward, mut own) = (vec![Vec::new(); actives.len()], vec![Vec::new(); actives.len()]);
        for p in 0..replies.len() {
            let mut r = Reader::new(&replies[p]);
            for a in 0..actives.len() {
                if actives[a] != p {
                    toward[a].extend_from_slice(r.take(32)?);
                }
            }
            for a in 0..actives.len() {
                if actives[a] == p {
                    own[a] = r.take(last)?.to_vec();
                }
            }
            r.done()?;
        }
        Ok((toward, own))
    }

    /// Takes the replies to Reveal by place, removes the covers, and gives the requests of Score by slot.
    pub fn revealed(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Each, Abort> {
        self.plain.owns(&s.block)?;
        let (b, set) = (s.block.b, &self.plain.set);
        let (actives, parts) = (self.actives(b), self.parted(b, replies, SD)?);
        let mut sums = vec![[0u8; 32]; actives.len()];
        s.sds.clear();
        for a in 0..actives.len() {
            let (mut sd, mut r) = (Reader::new(&parts.1[a]).array::<SD>()?, Reader::new(&parts.0[a]));
            for p in 0..set.len() {
                if p != actives[a] {
                    let gate = r.take(32)?;
                    names::cover(&s.ct, set[p], set[actives[a]], gate, &mut sd);
                    for i in 0..32 {
                        sums[a][i] ^= gate[i];
                    }
                }
            }
            s.sds.push(sd);
        }
        let (mut out, all) = (Vec::with_capacity(actives.len()), s.sds.concat());
        for a in 0..actives.len() {
            out.push([&number(b)[..], &all, &sums[a]].concat());
        }
        Ok(out)
    }

    /// Takes the scores, and calls the first attempt that passes from a number on: its number and the requests of
    /// Prove by place. Any rule that picks among passing attempts serves.
    pub fn scored_from(
        &self,
        s: &mut Session,
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Each)>, Abort> {
        let c = &self.plain;
        c.owns(&s.block)?;
        let (g, b, count) = (&*c.group, s.block.b, c.layout.attempts);
        super::lengths(replies, g.d.row.active, 2 * count)?;
        if s.sds.len() != g.d.row.active {
            return Err(Abort::Refused);
        }
        let (actives, mut parties) = (self.actives(b), Vec::new());
        for a in 0..actives.len() {
            parties.push(c.set[actives[a]]);
        }
        let cells = names::bound::open(&c.pid, &c.tr, b, &parties, &s.block.cms, &s.block.padded, &s.sds)?;
        for k in from..count {
            let (mut scores, mut bytes) = (Vec::new(), Vec::new());
            for a in 0..replies.len() {
                scores.push(Reader::new(&replies[a][2 * k..2 * k + 2]).score()?);
                bytes.extend_from_slice(&replies[a][2 * k..2 * k + 2]);
            }
            if !names::passes(&g.d, c.coins.masked[b * count + k], &scores) {
                continue;
            }
            if let Some(pick) = steer::steer(&g.steering, &s.mu, &cells[6 * k..6 * k + 6], parties.len()) {
                let call = [&number(k)[..], &pick.c_tilde[..HASH], &bytes].concat();
                s.call = Some((pick, call));
                let mut out = vec![[number(b), number(k)].concat(); c.set.len()];
                for a in 0..actives.len() {
                    out[actives[a]].extend_from_slice(&bytes);
                }
                return Ok(Some((k, out)));
            }
        }
        Ok(None)
    }

    /// The proofs by slot, or zeros for a signer that sealed them, from the replies to Prove by place.
    pub fn unsealed(&self, s: &Session, replies: &[Vec<u8>]) -> Result<Each, Abort> {
        let c = &self.plain;
        c.owns(&s.block)?;
        let Some((_, call)) = &s.call else { return Err(Abort::Refused) };
        let (k, actives) = (Reader::new(call).number()?, self.actives(s.block.b));
        let parts =
            self.parted(s.block.b, replies, names::bound::proof_len(&c.group.d, c.layout, self.late))?;
        let mut out = Vec::with_capacity(actives.len());
        for a in 0..actives.len() {
            let (party, sent) = (c.set[actives[a]], &call[2 + HASH + 2 * a..4 + HASH + 2 * a]);
            let mut zeros = vec![0; parts.1[a].len()];
            names::bound::seal(&s.ct, k, party, sent, 0, &parts.0[a]).squeeze(&mut zeros);
            let (mut seal, mut proof) =
                (names::bound::seal(&s.ct, k, party, sent, 255, &parts.0[a]), vec![0; zeros.len()]);
            if zeros != parts.1[a] {
                for i in 0..proof.len() {
                    proof[i] = parts.1[a][i] ^ seal.byte();
                }
            }
            out.push(proof);
        }
        Ok(out)
    }

    /// Takes the replies to Prove by place, removes the seals and gives the requests of Answer by place, or None if a
    /// signer sealed zeros.
    pub fn proved(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Option<Each>, Abort> {
        let (proofs, actives) = (self.unsealed(s, replies)?, self.actives(s.block.b));
        for a in 0..proofs.len() {
            if proofs[a] == vec![0; proofs[a].len()] {
                return Ok(None);
            }
        }
        let Some((_, call)) = &s.call else { return Err(Abort::Refused) };
        let mut out = vec![[&number(s.block.b)[..], call].concat(); self.plain.set.len()];
        for a in 0..actives.len() {
            for p in 0..out.len() {
                if p != actives[a] {
                    out[p].extend_from_slice(&proofs[a]);
                }
            }
        }
        for a in 0..actives.len() {
            out[actives[a]].extend_from_slice(&proofs[a][..32]);
        }
        s.view = names::view(&s.ct, call, &proofs).0;
        Ok(Some(out))
    }

    /// Takes the replies to Answer by place, and gives the signature as in the plain form.
    pub fn answered(&self, s: Session, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.plain.answered(s, replies)
    }

    /// pid, lst and tr.
    pub fn names(&self) -> [&Digest; 3] {
        self.plain.names()
    }
}

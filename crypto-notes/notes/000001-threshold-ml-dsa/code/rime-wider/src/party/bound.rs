//! A party's steps in a bound session, on messages without their heads. The token names the signer set and the handles
//! of its members, the seed leaves under a cover from each other signer, and Flag runs only on the gates of them all.
use super::Committed;
use super::Flagged;
use super::Owner;
use super::Revealed;
use super::Signer;
use super::attempt;
use super::signer_set;
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::hash;
use crate::labels;
use crate::labels::bound::HANDLE;
use crate::pack;
use crate::pack::Reader;
use crate::params::K;
use crate::sets;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;

/// The state after Offer: a secret and its handle.
pub(crate) struct Offered {
    owner: Owner,
    secret: Wiped<Digest>,
    handle: [u8; HANDLE],
}

/// The state after Commit, with the list that its token names.
pub(crate) struct Listed {
    c: Committed,
    set: Parties,
    signers: Vec<Party>,
    handles: Vec<u8>,
}

impl Offered {
    pub(crate) fn owner(&self) -> &Owner {
        &self.owner
    }

    pub(crate) fn handle(&self) -> &[u8] {
        &self.handle
    }
}

impl Listed {
    pub(crate) fn owner(&self) -> &Owner {
        &self.c.owner
    }

    pub(crate) fn digest(&self) -> &Digest {
        &self.c.digest
    }

    pub(crate) fn set(&self) -> Parties {
        self.set
    }
}

impl Signer {
    /// Offer, under the coordinator's name and on 48 fresh bytes that serve once. The message is the handle.
    pub(crate) fn offer(&self, name: &[u8; 16], fresh: &[u8; 48]) -> Offered {
        ct::wiped!(crate::STACK, {
            let both = labels::bound::offer(&self.g.gid, self.i, self.key(self.i), name, fresh);
            let handle = ct::open(*cut::<HANDLE>(&both.0[..], 64).0);
            Offered { owner: Owner { gid: self.g.gid, i: self.i }, secret: cut(&both.0[..], 0), handle }
        })
    }

    /// Commit, on 48 more fresh bytes. The request holds the signer set in 8 bytes and the handles of its members.
    pub(crate) fn commit_listed(
        &self,
        o: Offered,
        request: &[u8],
        fresh: &[u8; 48],
    ) -> Result<(Listed, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&o.owner)?;
            let mut r = Reader::new(Abort::Malformed);
            let (set, signers) = match signer_set(&self.g, self.i, r.take(request, 8)?) {
                Some(x) => x,
                None => return Err(Abort::Refused),
            };
            if !self.serves(set) {
                return Err(Abort::Refused);
            }
            let handles = r.take(request, HANDLE * signers.len())?.to_vec();
            r.done(request)?;
            let at = HANDLE * sets::place(set, self.i);
            if handles[at..at + HANDLE] != o.handle[..] {
                return Err(Abort::Coordinator);
            }
            let token = labels::bound::token(&self.g.gid, self.i, &o.secret.0, set, &handles, fresh);
            let (c, out) = self.commit_on(o.owner, token)?;
            Ok((Listed { c, set, signers, handles }, out))
        })
    }

    /// The nonces, the seed and the message of Commit, from a token, as in the plain form.
    fn commit_on(&self, owner: Owner, token: Wiped<Digest>) -> Result<(Committed, Vec<u8>), Abort> {
        let (g, row) = (&self.g, &self.g.row);
        let seed = hash::seed(&token.0);
        let pads = hash::commit_pad(&g.gid, self.i, &seed.0[..], 0, row.attempts, row.padded_len());
        let mut cells = Wiped::new(pack::take(&pads.0, row.bits, K * row.attempts));
        let (mut nonces, mut good) = (Vec::new(), true);
        for k in 0..row.attempts {
            let (y, fine) = attempt(g, &token.0, k, &mut cells.0[K * k..K * (k + 1)]);
            good &= fine;
            nonces.push(y);
        }
        if !ct::open(good) {
            return Err(Abort::Nobody);
        }
        let digest = ct::open(hash::commit(&g.gid, self.i, &seed.0[..]));
        let mut out = vec![0; 64 + row.attempts * row.padded_len()];
        out[..64].copy_from_slice(&digest);
        pack::put(&cells.0, row.bits, &mut out, 64);
        Ok((Committed { owner, token, nonces, seed, digest }, out))
    }

    /// The gate from one signer to another, of which this party is one and j the other.
    fn gate(&self, j: Party, session: &Digest, from: Party, to: Party) -> Wiped<Key> {
        labels::bound::gate(self.key(j), session, from, to)
    }

    /// The seed under the cover of each other signer, then the gate for each of them.
    fn covered(&self, seed: &[u8; 48], signers: &[Party], session: &Digest) -> Vec<u8> {
        let mut out = Wiped::new(vec![0; 48 + 32 * (signers.len() - 1)]);
        out.0[..48].copy_from_slice(seed);
        let mut at = 48;
        for m in 0..signers.len() {
            let j = signers[m];
            if j != self.i {
                let toward = self.gate(j, session, j, self.i);
                xor(&mut out.0[..48], &labels::bound::cover(session, j, self.i, &toward.0[..]).0[..]);
                out.0[at..at + 32].copy_from_slice(&self.gate(j, session, self.i, j).0[..]);
                at += 32;
            }
        }
        out.0.to_vec()
    }

    /// Reveal, for the kept signer set. The request holds the digests of its members and the padded sum.
    pub(crate) fn reveal_listed(
        &self,
        l: Listed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&l.c.owner)?;
            let row = &self.g.row;
            let mut r = Reader::new(Abort::Malformed);
            let digests = r.take(request, 64 * l.signers.len())?.to_vec();
            let sum = r.take(request, row.attempts * row.padded_len())?.to_vec();
            r.done(request)?;
            let at = 64 * sets::place(l.set, self.i);
            if digests[at..at + 64] != l.c.digest[..] {
                return Err(Abort::Coordinator);
            }
            let mu = self.g.mu(ctx, msg)?;
            let session = labels::bound::session(&self.g.gid, &mu, l.set, &digests, &sum, &l.handles);
            let out = self.covered(&l.c.seed.0, &l.signers, &session);
            Ok((Revealed { c: l.c, signers: l.signers, set: l.set, mu, session, digests, sum }, out))
        })
    }

    /// Whether the bytes are the exclusive or of the gates toward this party on the session.
    fn opened_by(&self, signers: &[Party], session: &Digest, bytes: &[u8]) -> bool {
        let mut all = Wiped::new([0u8; 32]);
        for m in 0..signers.len() {
            let j = signers[m];
            if j != self.i {
                xor(&mut all.0[..], &self.gate(j, session, j, self.i).0[..]);
            }
        }
        same(&all.0[..], bytes)
    }

    /// Flag. The request holds the seeds of the signers, then the sum of the gates toward this party, which it tests
    /// before all else. Any signer can have sent a false gate, so this test names nobody.
    pub(crate) fn flag_gated(&self, r: Revealed, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&r.c.owner)?;
            let end = 48 * r.signers.len();
            if request.len() != end + 32 {
                return Err(Abort::Malformed);
            }
            if !self.opened_by(&r.signers, &r.session, &request[end..]) {
                return Err(Abort::Nobody);
            }
            self.flag(r, &request[..end])
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bound;

    /// The offer reads the own key, the token the secret of the offer, and a gate the key of its pair.
    #[test]
    fn each_value_reads_its_secret() {
        let row = crate::Row::find_form(2, 3, 10, 0, false).unwrap();
        let keys: Vec<Vec<u8>> = (0..10).map(|i| crate::enrol(&[i; 64])).collect();
        let (record, parcels) = bound::deal(&row, &keys, &[1; 64]).unwrap();
        let p =
            bound::Signer::load_checking(&row, &[1; 64], 2, &record, &keys, &parcels[1], 0b111).unwrap().0;
        let (gid, o) = (p.g.gid, p.offer(&[4; 16], &[5; 48]));
        let both = labels::bound::offer(&gid, 2, &p.keys[1].0, &[4; 16], &[5; 48]);
        assert_eq!([&o.secret.0[..], &o.handle].concat(), both.0[..]);
        let handles = [[1; HANDLE], o.handle, [3; HANDLE]].concat();
        let token = labels::bound::token(&gid, 2, &o.secret.0, 0b111, &handles, &[6; 48]);
        let l = p.commit_listed(o, &[&0b111u64.to_le_bytes()[..], &handles].concat(), &[6; 48]).unwrap().0;
        assert_eq!(l.c.token.0, token.0);
        let (session, seed) = ([7; 64], [9; 48]);
        let gate =
            |j: Party, from, to| labels::bound::gate(&p.keys[usize::from(j) - 1].0, &session, from, to);
        let mut first = seed;
        for j in [1, 3] {
            xor(&mut first, &labels::bound::cover(&session, j, 2, &gate(j, j, 2).0[..]).0[..]);
        }
        let all = [&first[..], &gate(1, 2, 1).0[..], &gate(3, 2, 3).0[..]].concat();
        assert_eq!(p.covered(&seed, &[1, 2, 3], &session), all);
    }
}

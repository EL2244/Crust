//! Key generation in the bound forms (proofs/resets-glaze.md, section 1.1, rules 4 to 7). Coin and sd leave under
//! veils that only the values of all other parties open, and key check and signature wait for gates from all. So a run that is
//! copied or repeated shows nothing on a view that the good party does not hold.
use super::HEADS;
use super::RECORD;
use super::Setup;
use super::cover;
use super::digest;
use super::hash;
use super::number;
use super::same;
use super::sealing;
use super::secret;
use super::tag;
use crate::Abort;
use crate::STACK;
use crate::bound::Build;
use crate::bound::Form;
use crate::bound::Group;
use crate::bound::Store;
use crate::hash::Digest;
use crate::key;
use crate::memory::copy;
use crate::memory::space;
use crate::ramp;
use crate::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroizing;

/// The description of a group of this form. It must reach parties and verifiers over a channel that they trust.
pub fn describe(form: Form, row: &crate::params::Row, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    let mut out = super::describe(row, keys)?;
    out[0] = form.byte();
    Ok(out)
}

/// (G0) for a description of a bound form. All but its first byte is read as in the plain form.
fn read(description: &[u8]) -> Result<(Setup, Form), Abort> {
    let form = Form::of(*description.first().ok_or(Abort::Malformed)?).ok_or(Abort::Malformed)?;
    let mut plain = copy(description)?;
    plain[0] = super::VERSION;
    let mut s = Setup::read(&plain)?;
    s.did = digest(description);
    Ok((s, form))
}

/// Whether did is the digest of a plain description under the first byte of a bound form.
#[cfg(feature = "parts")]
pub(super) fn names(plain: &[u8], did: &Digest) -> Result<bool, Abort> {
    let (mut other, mut found) = (copy(plain)?, false);
    for form in [Form::Bound, Form::Late] {
        other[0] = form.byte();
        found |= digest(&other) == *did;
    }
    Ok(found)
}

/// The group of a record, if it hashes to kid, names the description that the caller trusts and all parties have
/// certified it. The caller takes kid from the group, on the channel of the description.
pub fn verify(description: &[u8], kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Group, Abort> {
    if key::kid(record) != *kid {
        return Err(Abort::Refused);
    }
    let (s, form) = read(description)?;
    if record.len() != RECORD {
        return Err(Abort::Malformed);
    }
    s.certified(kid, certificate)?;
    Ok(Group { inner: Arc::new(key::Group::read(&s.row, &s.did, record)?), form })
}

/// The last step, which any process may run, at any time: the store from the string that a run left on disk, once tag
/// and certificate hold. filed is the kid and the party under which the caller filed the string, and a string of
/// another key or party is refused. build is the digest of the build and platform of this process. A failure changes
/// nothing.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
    build: &Build,
) -> Result<Store, Abort> {
    ct::wiped!(STACK, {
        let mut r = Reader::new(stored);
        let (i, record) = (r.number()?, r.take(RECORD)?);
        let seeds = r.take(stored.len().saturating_sub(2 + RECORD + 32))?;
        if i != filed.1 {
            return Err(Abort::Refused);
        }
        let g = verify(description, filed.0, record, certificate)?;
        if !same(&tag(g.kid(), i, seeds)[..], r.take(32)?) {
            return Err(Abort::Test);
        }
        Ok(Store { inner: key::Store::new(g.inner, i, copy(seeds)?)?, form: g.form, build: *build })
    })
}

/// The name sid of a run, from the list of round 1.
fn view(did: &Digest, list: &[u8]) -> Digest {
    hash(b"pingo/key-view", &[did, list]).digest64()
}

/// The digest of the parcels that party i got.
fn parcels(sid: &Digest, i: usize, got: &[u8]) -> Digest {
    hash(b"pingo/key-parcels", &[sid, &number(i), got]).digest64()
}

/// Adds a veil to 64 bytes, or takes it off. which is 0 for a coin, under sid and the digest of the parcels, and 1 for
/// sd, under lst. toward holds the values of all other parties toward i.
fn veil(which: u8, name: &Digest, i: usize, more: &[u8], toward: &[u8], x: &mut [u8]) {
    let v = secret::<64>(hash(b"pingo/key-veil", &[&[which], name, &number(i), more, toward]));
    for b in 0..64 {
        x[b] ^= v[b];
    }
}

/// The gate from one party to another on a list, under the root of the pair.
fn gate(lst: &Digest, from: usize, to: usize, root: &Digest) -> Zeroizing<[u8; 32]> {
    secret(hash(b"pingo/key-gate", &[lst, &number(from), &number(to), root]))
}

/// Adds up values of 32 bytes, by exclusive or.
fn sum(values: &[u8], out: &mut [u8; 32]) {
    for b in 0..values.len() {
        out[b % 32] ^= values[b];
    }
}

/// The sum of the pieces that this party carries.
fn carried(k: &super::KeyGen) -> Result<Zeroizing<Vec<i64>>, Abort> {
    let mut carried = Zeroizing::new(vec![0i64; ramp::SIZE]);
    let (mut holders, mut seeds) = (Vec::new(), Zeroizing::new(Vec::with_capacity(32 * super::BLOCK)));
    for m in 0..k.held.len() {
        if k.dealers[m] == k.i {
            holders.push(k.held[m]);
            seeds.extend_from_slice(&k.seeds[32 * m..32 * m + 32]);
        }
        if holders.len() == super::BLOCK || m + 1 == k.held.len() {
            k.s.ramp.carry(&k.sid, &k.salt, &holders, &seeds, &mut carried)?;
            holders.clear();
            seeds.clear();
        }
    }
    Ok(carried)
}

/// The message of round 3. sd names the own root and the contribution, so no fault in forming it puts two values under one pad.
fn bind(k: &mut super::KeyGen, carried: &[i64]) -> Vec<u8> {
    k.contribute(carried);
    let root = key::root(&k.sid, 1 << k.i, &k.held, &k.seeds);
    let state = secret::<64>(hash(b"pingo/key-state", &[&root[..], &k.part]));
    *k.sd = k.draw_on(3, &state);
    let mut s = sealing(&k.sid, k.i, &k.sd[..]);
    s.squeeze(&mut k.own);
    cover(&mut s, &mut k.part);
    k.own = ct::open(k.own);
    ct::open_slice(&k.part);
    let mut out = k.own.to_vec();
    out.extend_from_slice(&k.part);
    out
}

/// A party's run. Each step takes it by value.
pub struct KeyGen {
    run: super::KeyGen,
    /// The sum of the gates toward this party, from round 4 on.
    gates: Box<Zeroizing<[u8; 32]>>,
    #[cfg(test)]
    off: tests::Off,
}

/// What a step gives.
pub enum Next {
    /// The run and its next message.
    Send(Box<KeyGen>, Vec<u8>),
    /// The run ends with the record, a secret string and the last message. The caller writes the string to disk under
    /// the kid and the party that named gives, then sends the message, and calls load once the certificate arrives. Each
    /// such string stays secret until it is wiped, also with no certificate.
    Certify(Vec<u8>, Zeroizing<Vec<u8>>, Vec<u8>),
}

impl KeyGen {
    /// Round 1, for party i (from 0) on its lasting seed, the did that its host keeps for this seed, the description
    /// that it trusts, the digest of its build and platform, and 64 fresh bytes. The message is that of the plain form.
    pub fn start(
        seed: &[u8; 64],
        served: &Digest,
        i: usize,
        description: &[u8],
        build: &Build,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let bytes = secret::<64>(hash(b"pingo/key-build", &[seed, build, fresh]));
            let (run, out) =
                super::KeyGen::begin(read(description)?.0.serves(served)?.deal()?, seed, i, &bytes)?;
            Ok((
                KeyGen {
                    run,
                    gates: Box::new(Zeroizing::new([0; 32])),
                    #[cfg(test)]
                    off: Default::default(),
                },
                out,
            ))
        })
    }

    /// Takes the coordinator's reply to the last message.
    pub fn reply(mut self, msg: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(STACK, {
            let out = match self.run.round {
                1 => self.compare(msg)?,
                2 => self.commit(msg)?,
                3 => self.open(msg)?,
                _ => return self.certify(msg),
            };
            self.run.round += 1;
            Ok(Next::Send(Box::new(self), out))
        })
    }

    /// Round 2. The coin leaves under the values same that this run expects from all others.
    fn compare(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        let (mut r, i, others) = (Reader::new(msg), k.i, k.others());
        k.list(&mut r)?;
        let kem = secret::<64>(hash(b"pingo/enrol-kem", &[&k.lasting[..]]));
        let got = k.unseal_all(&mut r, &others, &kem)?;
        r.done()?;
        k.sid = view(&k.s.did, &k.listed);
        let mut toward = Zeroizing::new(Vec::with_capacity(32 * others.len()));
        for a in 0..others.len() {
            toward.extend_from_slice(&secret::<32>(k.same_of(others[a], i, others[a], &k.sent[a]))[..]);
        }
        let mut coin = k.draw::<64>(0, 0);
        veil(0, &k.sid, i, &parcels(&k.sid, i, &msg[k.listed.len()..]), &toward, &mut coin[..]);
        let mut out = Vec::with_capacity(64 + toward.len());
        out.extend_from_slice(&coin[..]);
        for a in 0..others.len() {
            out.extend_from_slice(&k.same_of(i, others[a], others[a], &got[a]).digest32());
        }
        Ok(out)
    }

    /// Round 3. It draws only the pieces that this party carries, and shows no verdict on them.
    fn commit(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        k.toss(msg)?;
        #[cfg(test)]
        if self.off.late_check {
            k.check()?;
        }
        let carried = carried(k)?;
        Ok(bind(k, &carried))
    }

    /// Round 4. sd leaves under the gates that this run expects from all others, and a gate for each of them follows.
    fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = &mut self.run;
        k.entries(msg)?;
        let (lst, i, others) = (k.lst(), k.i, k.others());
        let mut toward = Zeroizing::new(Vec::with_capacity(32 * others.len()));
        let mut out = Vec::with_capacity(64 + 32 * others.len());
        out.resize(64, 0);
        for a in 0..others.len() {
            let root = k.pair_root(others[a]);
            toward.extend_from_slice(&gate(&lst, others[a], i, &root)[..]);
            out.extend_from_slice(&gate(&lst, i, others[a], &root)[..]);
        }
        sum(&toward, &mut self.gates);
        let mut sd = Zeroizing::new(**k.sd);
        veil(1, &lst, i, &[], &toward, &mut sd[..]);
        out[..64].copy_from_slice(&sd[..]);
        #[cfg(test)]
        if self.off.veiled_sd {
            out[..64].copy_from_slice(&k.sd[..]);
        }
        Ok(out)
    }

    /// Round 5, on all sd and the sum of the gates: the test of this sum, that of all sd, the key check, and then the
    /// record and its signature.
    fn certify(self, msg: &[u8]) -> Result<Next, Abort> {
        let k = &self.run;
        let mut r = Reader::new(msg);
        let (sds, gates) = (r.take(64 * k.s.row.n)?, r.take(32)?);
        r.done()?;
        let gated = same(&self.gates[..], gates);
        #[cfg(test)]
        let gated = gated || self.off.gates;
        if !gated {
            return Err(Abort::Test);
        }
        let record = k.summed(sds)?;
        k.check()?;
        let kid = key::kid(&record);
        let sig = k.signed(&kid)?;
        let mut stored = Zeroizing::new(space(2 + RECORD + k.seeds.len() + 32)?);
        stored.extend_from_slice(&number(k.i));
        stored.extend_from_slice(&record);
        stored.extend_from_slice(&k.seeds);
        stored.extend_from_slice(&tag(&kid, k.i, &k.seeds)[..]);
        Ok(Next::Certify(record, stored, sig))
    }
}

/// The coordinator of key generation. It holds no secret. It removes the veils, and passes on the sum of the gates
/// toward a party, and no single one.
pub struct Relay {
    s: Setup,
    round: usize,
    /// sid, and from round 3 on lst.
    name: Digest,
    /// The digest of the parcels of each party.
    parcels: Vec<Digest>,
}

impl Relay {
    /// For a description.
    pub fn new(description: &[u8]) -> Result<Relay, Abort> {
        Ok(Relay { s: read(description)?.0.deal()?, round: 0, name: [0; 64], parcels: Vec::new() })
    }

    /// Takes the messages of all parties, and gives each the values sent to all, then those sent to it. A refusal
    /// changes nothing.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let n = self.s.row.n;
        if messages.len() != n || self.round >= 5 {
            return Err(Abort::Refused);
        }
        let part = [None, Some(32), Some(0), Some(32), Some(0)][self.round];
        let mut out = super::sorted(&self.s, messages, HEADS[self.round], part)?;
        let all = HEADS[self.round] * n;
        if self.round == 0 {
            self.parcels = space(n)?;
            self.name = view(&self.s.did, &out[0][..all]);
        } else if self.round == 2 {
            self.name = hash(b"pingo/key-list", &[&self.name, &out[0]]).digest64();
        }
        for j in 0..n {
            let (list, toward) = out[j].split_at_mut(all);
            if self.round == 0 {
                self.parcels.push(parcels(&self.name, j, toward));
            } else if self.round == 1 {
                veil(0, &self.name, j, &self.parcels[j], toward, &mut list[64 * j..64 * j + 64]);
            } else if self.round == 3 {
                veil(1, &self.name, j, &[], toward, &mut list[64 * j..64 * j + 64]);
                let mut gates = [0; 32];
                sum(toward, &mut gates);
                toward[..32].copy_from_slice(&gates);
                out[j].truncate(all + 32);
            }
        }
        // The value of j stands unveiled in its own reply, and goes from there into the others.
        if self.round % 2 == 1 {
            for j in 0..n {
                let mut value = [0; 64];
                value.copy_from_slice(&out[j][64 * j..64 * j + 64]);
                for l in 0..n {
                    out[l][64 * j..64 * j + 64].copy_from_slice(&value);
                }
            }
        }
        self.round += 1;
        Ok(out)
    }
}

#[cfg(test)]
mod tests;

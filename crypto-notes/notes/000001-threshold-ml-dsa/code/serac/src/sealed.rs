//! The sealed form (section 10): guards, values from the own key, and seals on the top and the stages.
use crate::deposits::Both;
use crate::deposits::Places;
use crate::key;
use crate::key::Group;
use crate::key::Share;
use crate::profile::Kind;
use crate::profile::Part;
use crate::profile::Profile;
use crate::rule;
use crate::sign::Step;
use crate::view::Limits;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::prime::Six;
use seed_engine::program::Parties;
use seed_engine::program::Program;
use seed_engine::program::members;
use zeroize::Zeroizing;

/// The bit of the fifth byte of a profile that names the form.
pub const FLAG: u8 = 128;

/// A row in the form that the fifth byte names, and the version.
pub fn form(row: Option<Profile>, byte: u8) -> (Option<Profile>, u8) {
    let row = match row {
        Some(p) => Some(Profile { sealed: byte & FLAG != 0, ..p }),
        None => None,
    };
    (row, byte & !FLAG)
}

impl Profile {
    /// The same row in the sealed form.
    pub fn sealed(self) -> Profile {
        Profile { sealed: true, ..self }
    }

    /// In the sealed form the guards are the narrow panel.
    pub(crate) fn panels(&self, parties: Parties, guards: Set) -> Parties {
        if self.sealed { Parties { narrow: guards, ..parties } } else { parties }
    }

    pub(crate) fn guard(&self, program: &mut Program, guards: Set) {
        if self.sealed {
            program.guard(guards, false);
        }
    }

    /// Whether signers seal this step: the top and the stages of the second kind.
    pub(crate) fn seals(&self, step: usize) -> bool {
        self.sealed && self.kind == Kind::Second && step <= self.cores.stages
    }
}

impl Share {
    /// On sealed keys the own key comes from the group and the vectors.
    pub(crate) fn derive_own(&mut self, keys: &Keys) {
        let mut vectors = Zeroizing::new(Vec::with_capacity(key::vector_bytes(&self.group.profile)));
        self.put_vectors(&mut vectors);
        let parts: [&[u8]; 3] = [&self.group.encode(), &[self.me as u8], &vectors];
        let digest = Zeroizing::new(hash::digest("serac/own-of", &parts));
        if let Some(own) = keys.own(&digest) {
            self.own.copy_from_slice(&own[..]);
        }
    }

    /// The seed of the noise for attempt k.
    pub(crate) fn seed(&self, rid: &Digest, k: usize) -> Digest {
        let (mut out, tail) = ([0; 64], [self.me as u8, k as u8]);
        hash::prf(&self.own, "serac/seed", &[&self.group.kid, rid, &tail]).squeeze(&mut out);
        out
    }

    /// The keys of Answer, whose labels name kid. None in the plain form.
    pub(crate) fn answer_keys(&self, view: &Digest) -> Option<(Six, K)> {
        if !self.group.profile.sealed {
            return None;
        }
        let parts: [&[u8]; 3] = [&self.group.kid, view, &[self.me as u8]];
        Some((
            Six::draw(&mut hash::prf(&self.own, "serac/sealed-key-p", &parts)),
            K::draw(&mut hash::prf(&self.own, "serac/sealed-key-k", &parts)),
        ))
    }
}

impl Limits {
    /// Makes room for a whole step, so that no growth frees bytes before their seal, and gives its first place.
    pub(crate) fn room(&self, parts: &[Part], step: usize, me: usize, out: &mut Vec<u8>) -> usize {
        out.reserve(self.sent_bytes(parts, step, me) + 8);
        out.len()
    }

    /// The constants of a party.
    pub(crate) fn of(mut self, group: &Group) -> Limits {
        self.kid = group.profile.sealed.then_some(group.kid);
        self
    }
}

impl Both {
    /// Adds the hand pads of one pair, whose labels name kid.
    pub(crate) fn pad_under(
        &mut self,
        places: Places,
        key: &Key,
        (kid, pool): (&Digest, &Digest),
        helper: usize,
        signer: usize,
    ) {
        let (kind, batch, index) = match places {
            Places::Pool => (0, [0; 64], 0),
            Places::Kit(i) => (1, [0; 64], i),
            Places::Nonce(batch, i) => (2, batch, i),
        };
        let tail = [helper as u8, signer as u8, kind, index as u8, (index >> 8) as u8];
        let parts: [&[u8]; 4] = [kid, pool, &batch, &tail];
        let mut over_p = hash::prf(key, "serac/sealed-hand-p", &parts);
        let mut over_k = hash::prf(key, "serac/sealed-hand-k", &parts);
        self.shift(&mut over_p, &mut over_k, true);
    }
}

/// Adds the stream of a seal to the message of signer j.
fn cover(
    limits: &Limits,
    (signers, d): (Set, &Digest),
    step: usize,
    j: usize,
    tags: &[u8],
    message: &mut [u8],
) {
    let (s, mut pad) = (signers.to_le_bytes(), Zeroizing::new(vec![0u8; message.len()]));
    let read = if limits.holds(rule::SEALS) { tags.len() } else { 0 };
    let head = [s[0], s[1], s[2], s[3], step as u8, j as u8];
    hash::oracle("serac/seal", &[&head, d, &tags[..read]]).squeeze(&mut pad);
    for i in 0..message.len() {
        message[i] ^= pad[i];
    }
}

impl Step {
    /// The tag of one signer toward another, under their layer key.
    fn tag(&self, kid: &Digest, key: &Key, step: usize, from: usize, to: usize) -> Key {
        hash::short(key, "serac/seal-tag", &[kid, &self.d, &[step as u8, from as u8, to as u8]])
    }

    /// Seals what the step has appended from this place on, and appends the tags toward all other signers.
    pub(crate) fn seal(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        step: usize,
        (out, from): (&mut Vec<u8>, usize),
    ) {
        if !limits.profile.seals(step) {
            return;
        }
        let (me, kid) = (share.me, &share.group.kid);
        let others = members(self.signers & !(1 << me));
        let mut tags = Zeroizing::new(Vec::with_capacity(32 * others.len()));
        for i in 0..others.len() {
            tags.extend_from_slice(&self.tag(kid, &layer[others[i]], step, others[i], me));
        }
        cover(limits, (self.signers, &self.d), step, me, &tags, &mut out[from..]);
        for i in 0..others.len() {
            out.extend_from_slice(&self.tag(kid, &layer[others[i]], step, me, others[i]));
        }
        ct::open_slice(&out[from..]);
    }
}

/// The plain answers of a step, from answers of the right lengths.
pub fn open(limits: &Limits, view: (Set, &Digest), step: usize, answers: &[Vec<u8>]) -> Vec<Vec<u8>> {
    if !limits.profile.seals(step) {
        return answers.to_vec();
    }
    let (all, mut out) = (members(view.0), Vec::with_capacity(answers.len()));
    let tail = 32 * (all.len() - 1);
    for j in 0..all.len() {
        let mut tags = Vec::with_capacity(tail);
        for l in 0..all.len() {
            if l != j {
                let at = answers[l].len() - tail + 32 * (j - (j > l) as usize);
                tags.extend_from_slice(&answers[l][at..at + 32]);
            }
        }
        let mut plain = answers[j][..answers[j].len() - tail].to_vec();
        cover(limits, view, step, all[j], &tags, &mut plain);
        out.push(plain);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hand_pads_read_each_input() {
        let pads = |places, key: u8, kid: u8, pool: u8, helper, signer| {
            let (mut x, mut out) = (Both::zeros((1, 1)), Vec::new());
            x.pad_under(places, &[key; 32], (&[kid; 64], &[pool; 64]), helper, signer);
            x.encode(&mut out);
            (out[..37].to_vec(), out[37..].to_vec())
        };
        let nonce = |batch, i| Places::Nonce([batch; 64], i);
        let all = [
            pads(nonce(0, 0), 0, 0, 0, 0, 1),
            pads(nonce(1, 0), 0, 0, 0, 0, 1),
            pads(nonce(0, 1), 0, 0, 0, 0, 1),
            pads(nonce(0, 256), 0, 0, 0, 0, 1),
            pads(Places::Kit(0), 0, 0, 0, 0, 1),
            pads(Places::Pool, 0, 0, 0, 0, 1),
            pads(nonce(0, 0), 1, 0, 0, 0, 1),
            pads(nonce(0, 0), 0, 1, 0, 0, 1),
            pads(nonce(0, 0), 0, 0, 1, 0, 1),
            pads(nonce(0, 0), 0, 0, 0, 2, 1),
            pads(nonce(0, 0), 0, 0, 0, 0, 2),
        ];
        assert!((0..all.len()).all(|i| (0..i).all(|k| all[i].0 != all[k].0 && all[i].1 != all[k].1)));
    }

    #[test]
    fn values_from_the_own_key_are_those_of_section_10() {
        let p = Profile::row(2, 3, 1, 2).unwrap().sealed();
        let group = Group::new(&p, [&[1; 64], &[2; 64], &[3; 64]], &[4; 32], &[[0; 256]; 6]).unwrap();
        let mut share = Share::of_vectors(group, 2, &vec![0; key::vector_bytes(&p)]).unwrap();
        *share.own = [5; 32];
        let mut seed = [0; 64];
        hash::prf(&[5; 32], "serac/seed", &[&[3; 64], &[6; 64], &[2, 7]]).squeeze(&mut seed);
        assert_eq!(share.seed(&[6; 64], 7), seed);
        let stream = |label| hash::prf(&[5; 32], label, &[&[3; 64], &[6; 64], &[2]]);
        let keys = share.answer_keys(&[6; 64]).unwrap();
        assert!(keys.0.0 == Six::draw(&mut stream("serac/sealed-key-p")).0);
        assert!(keys.1 == K::draw(&mut stream("serac/sealed-key-k")));
    }
}

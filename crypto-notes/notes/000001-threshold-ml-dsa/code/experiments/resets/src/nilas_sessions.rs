//! Nilas, whose responses travel in the clear.
use crate::algebra::{forge, inverse, minus};
use crate::{Forgery, source};
use mldsa::ring::{add_assign, centred, lifted, multiply, norm};
use mldsa::{Poly, Set};
use nilas::certificate::{Identity, Terms};
use nilas::challenge::{Challenge, key_hash, message_hash};
use nilas::commit::{NONCE, SHARE, SPIN, TURN, open_sum_bits, pad_mod_q, spins, turns};
use nilas::coordinator::{Key, Opening};
use nilas::list::{Group, List};
use nilas::party::{Nonce, Offer, Signer};
use nilas::vector::{
    Q_BITS, VecK, add_rotated, add_rotated_bits, dec_vector, get_response, get_vector, image, negated, rotate,
};

/// A list of T parties, who all sign.
pub struct World {
    group: Group,
    t: usize,
}

/// The public record of one key generation. A party's state follows from its draw and these requests.
struct Made {
    draws: Vec<u64>,
    open: Vec<u8>,
    finish: Vec<u8>,
    kid: [u8; 64],
    shares: Vec<VecK>,
    key: Key,
}

/// What a reader of the links sees of a session.
struct Seen {
    openings: Vec<Vec<u8>>,
    c: Poly,
    spins: Vec<u16>,
    z: Vec<Option<[Poly; 5]>>,
    /// The image of party 0's nonce.
    w: VecK,
}

fn terms() -> Terms {
    Terms { not_before: 100, not_after: 200, note: Vec::new() }
}

impl World {
    /// A list of t parties at threshold t.
    pub fn new(t: usize) -> World {
        let key =
            |i| Identity::from_seed(Set::MlDsa65, &source("identity", i, 0)).unwrap().public_key().to_vec();
        let list = List::encode(Set::MlDsa65, t, 1000, &(0..t).map(key).collect::<Vec<_>>());
        World { group: Group::new(&list, &source("domain", 0, 0)).unwrap(), t }
    }
    fn offer(&self, i: usize, draw: u64) -> (Offer, Vec<u8>) {
        Offer::new(&self.group, i as u8 + 1, &source("share", i, draw), &source("lasting", i, 0)).unwrap()
    }
    fn keygen(&self, draws: &[u64], salt: u64) -> Made {
        let (g, numbers) = (&self.group, (1..=self.t as u8).collect::<Vec<_>>());
        let (offers, sent): (Vec<_>, Vec<_>) = (0..self.t).map(|i| self.offer(i, draws[i])).unzip();
        let salt = source("key salt", 0, salt);
        let (opening, open) = Opening::new(g, &numbers, &sent, &salt, &terms()).ok().unwrap();
        let openings: Vec<_> = offers.into_iter().map(|o| o.open(g, &open, &terms()).unwrap().1).collect();
        let (key, finish) = opening.finish(g, &openings).ok().unwrap();
        let kid = *key.kid();
        let (r, mut shares) = (turns(&TURN, &kid, self.t), vec![[[0; 256]; 6]; self.t]);
        for i in 0..self.t {
            add_rotated(&mut shares[i], &get_vector(&sent[i], 64, Q_BITS), r[i]);
            add_rotated(
                &mut shares[i],
                &pad_mod_q(&SHARE, &g.list().hash, numbers[i], &openings[i]).1,
                negated(r[i]),
            );
        }
        Made { draws: draws.to_vec(), open, finish, kid, shares, key }
    }
    /// A process of party i from its draws to the state after its first Commit.
    fn process(&self, made: &Made, i: usize, nonce: u64) -> (Signer, Nonce, Vec<u8>) {
        let g = &self.group;
        let opened = self.offer(i, made.draws[i]).0.open(g, &made.open, &terms()).unwrap().0;
        let mut signer = opened.finish(g, &made.finish).unwrap().0;
        let (state, commitment) = signer.commit(g, &source("nonce", i, nonce)).unwrap();
        (signer, state, commitment)
    }
    /// A session. If old is given, party 0 alone runs, and the coordinator replays the others' openings.
    fn session(&self, made: &Made, nonces: &[u64], message: &[u8], old: Option<&Seen>) -> Seen {
        let (g, row, salt) = (&self.group, self.group.row(), source("session salt", message.len(), 0));
        let parties: Vec<_> = (0..self.t).map(|i| self.process(made, i, nonces[i])).collect();
        let commitments: Vec<_> = parties.iter().map(|p| p.2.clone()).collect();
        let request = made.key.reveal(g, &commitments, &salt, b"", message).ok().unwrap().1;
        let (mut states, mut openings) = (Vec::new(), Vec::new());
        for (i, (mut signer, nonce, _)) in parties.into_iter().enumerate() {
            match old {
                Some(old) if i > 0 => openings.push(old.openings[i].clone()),
                _ => {
                    let (bound, opening) = signer.reveal(g, nonce, &request, b"", message).unwrap();
                    states.push((signer, bound));
                    openings.push(opening);
                }
            }
        }
        let (joined, mut z) = (openings.concat(), vec![None; self.t]);
        for (i, (mut signer, bound)) in states.into_iter().enumerate() {
            let reply = signer.answer(g, bound, &joined).unwrap();
            z[i] = Some(get_response(&reply, row.z_bits).map(|p| lifted(&p)));
        }
        let (digests, numbers) = (&request[32..32 + 64 * self.t], (1..=self.t as u8).collect::<Vec<_>>());
        let mu = message_hash(&key_hash(made.key.public_key()), b"", message).unwrap();
        let spins = spins(&SPIN, &made.kid, &mu, &salt, digests);
        let sum = get_vector(&request, 32 + 64 * self.t, row.w_bits);
        let w =
            open_sum_bits(&NONCE, &made.kid, &numbers, digests, &joined, &spins, &sum, row.w_bits).unwrap();
        let c = Challenge::new(&dec_vector(&w, row.w_bits), &g.basis().column, row.radius, &mu).c;
        let image = |i: usize| {
            let (sent, own) = (get_vector(&commitments[i], 64, row.w_bits), &numbers[i..i + 1]);
            open_sum_bits(&NONCE, &made.kid, own, &digests[64 * i..], &openings[i], &[0], &sent, row.w_bits)
                .unwrap()
        };
        let (images, mut all) = ((0..self.t).map(image).collect::<Vec<_>>(), [[0; 256]; 6]);
        (0..self.t).for_each(|i| add_rotated_bits(&mut all, &images[i], spins[i], row.w_bits));
        assert!(all == w, "the images of the nonces sum to w");
        Seen { openings, c, spins, z, w: images[0] }
    }
    /// The share of party i from z = X^g y + c s and z' = X^g' y + c' s, if it fits the public share.
    fn share(&self, made: &Made, i: usize, a: &Seen, b: &Seen) -> Option<[Poly; 5]> {
        let (back, back2) = ((512 - a.spins[i]) % 512, (512 - b.spins[i]) % 512);
        let u = inverse(&minus(&rotate(&a.c, back), &rotate(&b.c, back2)))?;
        let (z, z2) = (a.z[i]?, b.z[i]?);
        let s: [Poly; 5] =
            std::array::from_fn(|k| multiply(&minus(&rotate(&z[k], back), &rotate(&z2[k], back2)), &u));
        let t = image(&self.group.basis().a, &s.map(|p| centred(&p)), &[[0; 256]; 6]);
        (0..6).all(|k| norm(&minus(&made.shares[i][k], &t[k])) < 2000).then_some(s)
    }

    /// Nobody is corrupt. Party 0 is copied after Commit, or commits anew, and answers a second message alone.
    pub fn one_copied(&self, copied: bool) -> bool {
        let made = self.keygen(&vec![0; self.t], 0);
        let first = self.session(&made, &vec![0; self.t], b"one", None);
        let mut nonces = vec![0; self.t];
        nonces[0] = u64::from(!copied);
        let second = self.session(&made, &nonces, b"second", Some(&first));
        self.share(&made, 0, &first, &second).is_some()
    }

    /// All parties but those in fresh are copied after Commit, and a reader of the links sees two sessions.
    pub fn all_copied(&self, fresh: &[usize]) -> Option<Forgery> {
        let made = self.keygen(&vec![0; self.t], 0);
        let first = self.session(&made, &vec![0; self.t], b"one", None);
        let nonces: Vec<_> = (0..self.t).map(|i| u64::from(fresh.contains(&i))).collect();
        let second = self.session(&made, &nonces, b"second", None);
        let mut s1 = [[0; 256]; 5];
        for i in 0..self.t {
            let share = self.share(&made, i, &first, &second)?;
            (0..5).for_each(|k| add_assign(&mut s1[k], &share[k]));
        }
        forge(made.key.public_key(), &s1)
    }

    /// All parties restart. The source of party 0 gives all its old draws again, and those of the others give new ones
    /// if fresh is set. It gives whether party 0's share serves in both keys, and whether its nonce returns.
    pub fn restart_on_old_draws(&self, fresh: bool) -> (bool, bool) {
        let mut draws = vec![u64::from(fresh); self.t];
        draws[0] = 0;
        let (one, two) = (self.keygen(&vec![0; self.t], 0), self.keygen(&draws, u64::from(fresh)));
        let e = (512 + turns(&TURN, &two.kid, self.t)[0] - turns(&TURN, &one.kid, self.t)[0]) % 512;
        let (a, b) =
            (self.session(&one, &vec![0; self.t], b"one", None), self.session(&two, &draws, b"second", None));
        ((0..6).all(|k| rotate(&one.shares[0][k], e) == two.shares[0][k]), a.w == b.w)
    }
}

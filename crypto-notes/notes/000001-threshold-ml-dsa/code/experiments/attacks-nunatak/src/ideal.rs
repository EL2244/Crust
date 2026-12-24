//! The batch as an ideal step: a trusted party with all three pair keys forms the roundings of section 3 and the
//! dealer's tags, and hands each signer what a finished batch leaves it. It serves plays with very many attempts.
use crate::bounds::sum;
use crate::group::{ROLES, formatted};
use crate::insider::{Attempt, Batch, Challenged, Insider, Piece, Released, released, tops, window};
use crate::ring::scaled;
use mldsa::ring::from_signed;
use nunatak::adder::{Side, index};
use nunatak::engine::{self, OldNonce, Plan};
use nunatak::hash::{self, Key, Sid};
use nunatak::online::{self, BatchHeld, Held, KeyHeld};
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::tags::{self, Chi, Tag};

/// A nonce: its pieces A, B and C, and g.
pub struct Nonce {
    pieces: [NoncePiece; 3],
    /// g.
    pub rounding: Vec<u8>,
}

/// A batch under [ROLES] whose attempts are formed one at a time.
pub struct Ideal<'a> {
    dealer: &'a Insider,
    keys: [Key; 3],
    /// The keys chi that check E1 and E2.
    chi: [Chi; 2],
    /// What E1 holds.
    pub first: Batch,
    /// What E2 holds.
    pub second: BatchHeld,
}

fn rounded(side: Side, x: [&[u64]; 3]) -> Vec<u8> {
    let sum = |i: usize| index(side, x[0][i]) + index(side, x[1][i]) + index(side, x[2][i]) + 1;
    (0..x[0].len()).map(|i| (sum(i) >> side.precision() & ((1 << side.top()) - 1)) as u8).collect()
}

impl<'a> Ideal<'a> {
    /// The batch sid, from the dealer's share and the pair key of piece C.
    pub fn new(dealer: &'a Insider, common: Key, sid: Sid) -> Ideal<'a> {
        let (a, b) = (ROLES.a(), ROLES.b());
        let keys = [dealer.pair[a], dealer.pair[b], common];
        let chi = [Chi::of(&keys[1], &sid), Chi::of(&keys[0], &sid)];
        let key_tags = |i: usize, j: usize| {
            tags::key_tags(&chi[i], &tags::key_masks(&keys[1 - i], &sid), &dealer.s1[j], &dealer.s2[j])
        };
        let mut bytes = Vec::new();
        key_tags(0, a).iter().for_each(|tag| tags::encode(tag, &mut bytes));
        let second = BatchHeld {
            sid,
            key_tags: key_tags(1, b),
            chi: Chi::of(&keys[1], &sid),
            key_masks: tags::key_masks(&keys[1], &sid),
            mac_key: hash::online_mac_key(&common, &sid),
        };
        let plan = Plan { roles: ROLES, fresh: 0, old: Vec::new(), attempts: Vec::new() };
        Ideal { dealer, keys, chi, first: Batch { sid, plan, masked: Vec::new(), tags: bytes }, second }
    }

    /// A nonce by its name.
    pub fn nonce(&self, name: &OldNonce) -> Nonce {
        let pieces = self.keys.map(|key| NoncePiece::expand(&key, &name.sid, name.number));
        let x = pieces.each_ref().map(|p| (0..1280).map(|i| p.x(i)).collect::<Vec<u64>>());
        Nonce { rounding: rounded(Side::Nonce, [&x[0], &x[1], &x[2]]), pieces }
    }

    /// The next attempt, on this nonce: its number, E1's pieces A and C, and all that E2 holds for it.
    pub fn attempt(&mut self, nonce: &Nonce) -> (usize, [Piece; 2], Held) {
        let (sid, t) = (self.first.sid, self.first.masked.len() as u32);
        let drawn = self.keys.map(|key| AttemptPiece::expand(&key, &sid, t));
        let x: [Vec<u64>; 3] = std::array::from_fn(|j| {
            let rounding = (j == 2).then_some(&nonce.rounding[..]);
            let w = pieces::commitment(&self.dealer.public.a, &nonce.pieces[j], &drawn[j], rounding);
            pieces::commit_x(&w, &drawn[j].dither2, j == 2)
        });
        let (xi, xi2) = (nonce.pieces.each_ref().map(|p| p.xi()), x.each_ref().map(|x| pieces::commit_xi(x)));
        let nu = [0, 1].map(|j| pieces::eta(&self.keys[j], &sid, t));
        let w1 = rounded(Side::Commit, [&x[0], &x[1], &x[2]]);
        let masked: Vec<u8> = (0..1536).map(|i| (w1[i] + nu[0][i] + nu[1][i]) & 15).collect();
        let tagged = |j: usize| -> (tags::Gf256, Tag, Tag) {
            let (key, masks) =
                (engine::eta_key(&self.keys[1 - j], &sid, t), tags::tag_masks(&self.keys[1 - j], &sid, t));
            let one = tags::plus(&self.chi[j].apply(&xi[j], &[0; 1536]), &masks.0);
            let two = tags::plus(&self.chi[j].apply(&[0; 1280], &xi2[j]), &masks.1);
            (tags::eta_tag(&key.0, &key.1, &nu[j]), one, two)
        };
        let (first, second) = (tagged(0), tagged(1));
        self.first.tags.extend(tags::field_bytes(&first.0));
        tags::encode(&first.1, &mut self.first.tags);
        tags::encode(&first.2, &mut self.first.tags);
        self.first.masked.push(masked.clone());
        let piece = |j: usize| Piece {
            xi: xi[j].clone(),
            dither: nonce.pieces[j].dither.iter().map(|&u| u32::from(u)).collect(),
            mask: drawn[j].mask.iter().map(|&m| from_signed(m)).collect(),
            xi2: xi2[j].clone(),
        };
        let (nonce_mask, commit_mask) = tags::tag_masks(&self.keys[1], &sid, t);
        let held = Held {
            attempt: t,
            xi: [xi[1].clone(), xi[2].clone()],
            dither: [nonce.pieces[1].dither.clone(), nonce.pieces[2].dither.clone()],
            mask: [drawn[1].mask.clone(), drawn[2].mask.clone()],
            rounding: nonce.rounding.clone(),
            xi2: [xi2[1].clone(), xi2[2].clone()],
            eta: nu[1].clone(),
            masked,
            eta_tag: second.0,
            nonce_tag: second.1,
            commit_tag: second.2,
            eta_key: engine::eta_key(&self.keys[1], &sid, t),
            nonce_mask,
            commit_mask,
        };
        (t as usize, [piece(0), piece(2)], held)
    }
}

/// The key as E2 holds it.
pub fn second_key(e2: &Insider) -> KeyHeld {
    KeyHeld {
        own1: e2.s1[ROLES.b()].clone(),
        own2: e2.s2[ROLES.b()].clone(),
        common1: e2.s1[ROLES.c()].clone(),
        common2: e2.s2[ROLES.c()].clone(),
        t0: e2.t0.clone(),
        pk: e2.public.clone(),
    }
}

/// One ideal batch of count attempts, with the crate's steps 2 and 4 at E2, which has approved a new message for the
/// batch and after each release. A closed attempt leaves its nonce to the next one, and an opened one spends it. A
/// real plan fixes the nonces ahead, and this shortcut only saves expansions. E1 opens an attempt that passes its
/// early test if wanted holds on the least sum psi' that message 2 leaves, and hands each release to take.
pub fn run(
    [e1, e2, dealer]: &[Insider; 3],
    sid: Sid,
    count: usize,
    wanted: impl Fn(&Attempt, &Challenged, &[u32]) -> bool,
    mut take: impl FnMut(&Attempt, &Challenged, &Released, &[u8]),
) {
    let key = second_key(e2);
    let mut ideal = Ideal::new(dealer, e2.pair[ROLES.c()], sid);
    let (mut spent, mut releases, mut nonce) = (0, 0u32, ideal.nonce(&OldNonce { sid, number: 0 }));
    for _ in 0..count {
        let message = [&sid[..], &releases.to_le_bytes()].concat();
        let (t, pieces, held) = ideal.attempt(&nonce);
        let mut a = e1.attempt_on(&ideal.first, t, &formatted(&message), pieces, &nonce.rounding);
        let (state, m2) =
            online::answer(&key, &ideal.second, Box::new(held), &formatted(&message), &a.start()).unwrap();
        let (at, top) = (a.challenged(&m2), tops(&m2));
        let low = sum(&at.psi2[0], &at.psi2[1], &scaled(&top, 128));
        let high: Vec<u32> = low.iter().map(|x| x + 127).collect();
        if !window(&low, &high, &at.w1, &at.ct0) || !wanted(&a, &at, &low) {
            online::close(&key, &ideal.second, state, &a.close()).unwrap();
            continue;
        }
        let m3 = a.open(&at.psi[0], &at.psi2[0], &at.tag);
        if let Some(r) = released(&online::test(&key, &ideal.second, state, &m3).unwrap().1, &top) {
            releases += 1;
            take(&a, &at, &r, &message);
        }
        spent += 1;
        nonce = ideal.nonce(&OldNonce { sid, number: spent });
    }
}

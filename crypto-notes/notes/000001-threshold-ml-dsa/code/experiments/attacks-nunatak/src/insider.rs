//! A corrupt party. It holds its own share, runs the crate's steps of a batch, and forms the messages of signing
//! itself, on any values and in any order. It keeps no mark and tests nothing in signing.
use crate::group::Host;
use crate::ring::{SET, centred, minus, pack, plus, polys, scaled, times, unpack, whole_t};
use mldsa::ring::from_signed;
use mldsa::{Poly, PublicKey, Q};
use nunatak::engine::{self, Keys, OldNonce, Plan};
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::Share;
use nunatak::params::{G, GAMMA2, HINT_DOWN, HINT_UP, OMEGA, T1_END, T1_LOW, T3_END, T3_LOW};
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::tags::{self, Tag};
use nunatak::{Abort, Roles, online};

/// What a corrupt party holds.
pub struct Insider {
    /// Its number.
    pub number: usize,
    /// Its two pair keys, by the party that lacks them.
    pub pair: [Key; 3],
    /// Its two pieces of s1.
    pub s1: [Vec<u32>; 3],
    /// Its two pieces of s2.
    pub s2: [Vec<u32>; 3],
    /// The public key.
    pub pk: Vec<u8>,
    /// The same, expanded.
    pub public: PublicKey,
    /// t0.
    pub t0: Vec<u32>,
    /// The whole t.
    pub t: Vec<u32>,
    /// The nonces of its finished batches, with their roundings g.
    pub nonces: Vec<(OldNonce, Vec<u8>)>,
}

/// A finished batch at a corrupt signer.
pub struct Batch {
    /// Its name.
    pub sid: Sid,
    /// Its plan.
    pub plan: Plan,
    /// The masked w1 of each attempt.
    pub masked: Vec<Vec<u8>>,
    /// The dealer's signing tags for this signer.
    pub tags: Vec<u8>,
}

impl Batch {
    /// The name of the nonce of attempt t.
    pub fn nonce(&self, t: usize) -> OldNonce {
        nonce_of(&self.plan, &self.sid, t)
    }
}

/// The name of the nonce of attempt t in a plan.
pub fn nonce_of(plan: &Plan, sid: &Sid, t: usize) -> OldNonce {
    let place = plan.attempts[t];
    if place < plan.fresh {
        OldNonce { sid: *sid, number: place as u32 }
    } else {
        plan.old[place - plan.fresh]
    }
}

/// The values of one piece of an attempt (section 3 of the specification).
pub struct Piece {
    /// xi_J.
    pub xi: Vec<u32>,
    /// u_J.
    pub dither: Vec<u32>,
    /// m_J modulo q.
    pub mask: Vec<u32>,
    /// xi'_J.
    pub xi2: Vec<u32>,
}

fn widened(v: &[u8]) -> Vec<u32> {
    v.iter().map(|&x| u32::from(x)).collect()
}

impl Insider {
    /// The corrupt party with this share.
    pub fn new(share: &Share) -> Insider {
        Insider {
            number: share.party(),
            pair: *share.keys(),
            s1: share.s1().clone(),
            s2: share.s2().clone(),
            pk: share.pk().to_vec(),
            public: PublicKey::expand(SET, share.pk()).unwrap(),
            t0: share.t0().to_vec(),
            t: whole_t(share.pk(), share.t0()),
            nonces: Vec::new(),
        }
    }

    /// Its key as the engine reads it.
    pub fn keys(&self) -> Keys<'_> {
        let (a, tr) = (&self.public.a, &self.public.tr);
        Keys { party: self.number, pair: &self.pair, s1: &self.s1, s2: &self.s2, a, tr }
    }

    /// The rounding g of a nonce of its finished batches.
    pub fn rounding(&self, nonce: &OldNonce) -> &[u8] {
        &self.nonces.iter().find(|n| n.0 == *nonce).expect("a nonce of a finished batch").1
    }

    fn keep(&mut self, signer: &engine::Signer) -> Result<Batch, Abort> {
        let p = signer.prepared()?;
        for (j, g) in p.rounding.iter().enumerate() {
            self.nonces.push((OldNonce { sid: p.sid, number: j as u32 }, g.clone()));
        }
        Ok(Batch { sid: p.sid, plan: p.plan.clone(), masked: p.masked.clone(), tags: p.tags.clone() })
    }

    fn old_roundings(&self, plan: &Plan) -> Vec<Vec<u8>> {
        plan.old.iter().map(|n| self.rounding(n).to_vec()).collect()
    }

    /// A batch as E1, by the steps of section 4, on any plan and any string n1.
    pub fn batch_as_first(
        &mut self,
        second: &mut Host,
        dealer: &Host,
        plan: &Plan,
        n1: &[u8; 32],
    ) -> Result<Batch, Abort> {
        let answer = second.join(plan.roles, &engine::begin(plan, n1))?;
        let rq = engine::request(&self.public.tr, plan, n1, answer[..32].try_into().unwrap());
        let tag = engine::request_tag(&self.pair[plan.roles.a()], &hash::sid(&rq), true);
        let reply = dealer.party.deal(plan.roles, &[&rq, &tag[..], &answer[32..]].concat())?;
        let (one, two) = reply[4..].split_at(u32::from_le_bytes(reply[..4].try_into().unwrap()) as usize);
        let (mut signer, first) = engine::open_first(&self.keys(), &rq, self.old_roundings(plan), one, two)?;
        let mut next = Some(first);
        while let Some(message) = next {
            next = match second.party.exchange(&message)? {
                Some(body) => signer.exchange(&body)?,
                None => None,
            };
        }
        self.keep(&signer)
    }

    /// A batch as E2, by the steps of section 4, on the plan of E1's caller and any string n2.
    pub fn batch_as_second(
        &mut self,
        first: &mut Host,
        dealer: &Host,
        plan: &Plan,
        n2: &[u8; 32],
    ) -> Result<Batch, Abort> {
        let (_, n1) = engine::read_begin(&first.begin(plan.clone())?)?;
        let sid = hash::sid(&engine::request(&self.public.tr, plan, &n1, n2));
        let tag = engine::request_tag(&self.pair[plan.roles.b()], &sid, false);
        let request = first.party.ask(&[&n2[..], &tag].concat())?;
        let message = first.party.dealt(&dealer.party.deal(plan.roles, &request)?)?;
        let old = self.old_roundings(plan);
        let (mut signer, reply) = engine::open_second(&self.keys(), plan.clone(), &n1, n2, old, &message)?;
        let mut next = Some(reply);
        while let Some(body) = next {
            next = match first.party.exchange(&body)? {
                Some(message) => signer.exchange(&message)?,
                None => None,
            };
        }
        self.keep(&signer)
    }

    /// Piece j of attempt t of the batch sid on a nonce. Piece C takes the nonce's rounding.
    pub fn piece(&self, j: usize, sid: &Sid, t: usize, nonce: &OldNonce, rounding: Option<&[u8]>) -> Piece {
        let n = NoncePiece::expand(&self.pair[j], &nonce.sid, nonce.number);
        let a = AttemptPiece::expand(&self.pair[j], sid, t as u32);
        let w = pieces::commitment(&self.public.a, &n, &a, rounding);
        Piece {
            xi: n.xi(),
            dither: widened(&n.dither),
            mask: a.mask.iter().map(|&m| from_signed(m)).collect(),
            xi2: pieces::commit_xi(&pieces::commit_x(&w, &a.dither2, rounding.is_some())),
        }
    }

    /// Attempt t of a batch in which it signs, on the formatted message M'.
    pub fn attempt(&self, batch: &Batch, t: usize, formatted: &[u8]) -> Attempt<'_> {
        let (roles, nonce) = (batch.plan.roles, batch.nonce(t));
        let rounding = self.rounding(&nonce);
        let own = self.piece(own_piece(roles, self.number), &batch.sid, t, &nonce, None);
        let common = self.piece(roles.c(), &batch.sid, t, &nonce, Some(rounding));
        self.attempt_on(batch, t, formatted, [own, common], rounding)
    }

    /// The same, on pieces and a rounding that are expanded already.
    pub fn attempt_on(
        &self,
        batch: &Batch,
        t: usize,
        formatted: &[u8],
        pieces: [Piece; 2],
        rounding: &[u8],
    ) -> Attempt<'_> {
        let roles = batch.plan.roles;
        let own = own_piece(roles, self.number);
        let at = 256 * tags::TAG_BYTES + 86 * t;
        let tag = |at| tags::decode(&batch.tags, at).unwrap();
        Attempt {
            insider: self,
            own,
            common: roles.c(),
            pieces,
            rounding: widened(rounding),
            masked: widened(&batch.masked[t]),
            nu: widened(&pieces::eta(&self.pair[own], &batch.sid, t as u32)),
            nu_tag: batch.tags[at..at + 32].to_vec(),
            tag: tags::plus(&tag(at + 32), &tag(at + 59)),
            key_tags: (0..256).map(|k| tag(k * tags::TAG_BYTES)).collect(),
            mac_key: hash::online_mac_key(&self.pair[roles.c()], &batch.sid),
            log: online::transcript(&batch.sid, t as u32, formatted),
            mu: mldsa::hash::mu_internal(&self.public.tr, formatted),
        }
    }
}

/// The own piece of a signer: A for E1 and B for E2.
pub fn own_piece(roles: Roles, signer: usize) -> usize {
    if signer == roles.first { roles.a() } else { roles.b() }
}

/// An attempt at a corrupt signer.
pub struct Attempt<'a> {
    insider: &'a Insider,
    own: usize,
    common: usize,
    /// Its own piece and piece C.
    pub pieces: [Piece; 2],
    /// g.
    pub rounding: Vec<u32>,
    masked: Vec<u32>,
    nu: Vec<u32>,
    nu_tag: Vec<u8>,
    tag: Tag,
    key_tags: Vec<Tag>,
    mac_key: Key,
    log: Vec<u8>,
    mu: [u8; 64],
}

/// What a signer computes once it has the other's nu.
pub struct Challenged {
    /// w1.
    pub w1: Vec<u32>,
    /// The commitment hash.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: Poly,
    /// c t0 over the integers.
    pub ct0: Vec<i32>,
    /// psi of the own piece and of piece C.
    pub psi: [Vec<u32>; 2],
    /// psi' of the own piece and of piece C.
    pub psi2: [Vec<u32>; 2],
    /// The true response tag on the own psi and psi'.
    pub tag: Tag,
}

/// The values of a release, with psi'_B whole.
pub struct Released {
    /// psi_B.
    pub psi: Vec<u32>,
    /// psi'_B.
    pub psi2: Vec<u32>,
    /// u_B.
    pub dither: Vec<u32>,
    /// m_B modulo q.
    pub mask: Vec<u32>,
}

/// The top values in message 2.
pub fn tops(message_2: &[u8]) -> Vec<u32> {
    unpack(&message_2[800..], 1536, 16)
}

/// psi_A and psi'_A in message 3.
pub fn opened(message_3: &[u8]) -> (Vec<u32>, Vec<u32>) {
    (unpack(&message_3[4416..], 1280, 23), unpack(message_3, 1536, 23))
}

/// The values of message 4 beside the top values of message 2, or None for a reject.
pub fn released(message_4: &[u8], tops: &[u32]) -> Option<Released> {
    (message_4[0] == 1).then(|| Released {
        psi: unpack(&message_4[1345..], 1280, 23),
        psi2: unpack(&message_4[1..], 1536, 7).iter().zip(tops).map(|(low, top)| top << 7 | low).collect(),
        dither: unpack(&message_4[5052..], 1280, 3),
        mask: minus(&unpack(&message_4[5532..], 1280, 9), &[171; 1280]),
    })
}

/// Window of section 6: (T1) and (T2) for each psi' from lo to hi.
pub fn window(lo: &[u32], hi: &[u32], w1: &[u32], ct0: &[i32]) -> bool {
    let hint = |i: usize| {
        let shift = w1[i] as i32 - 8 * G as i32;
        ((hi[i] as i32 + shift + HINT_UP) >> 4) + ct0[i] > GAMMA2 as i32
            || ct0[i] - ((HINT_DOWN - shift - lo[i] as i32) >> 4) <= -(GAMMA2 as i32)
    };
    (0..1536).all(|i| lo[i] >= T1_LOW && hi[i] < T1_END)
        && (0..1536).filter(|&i| hint(i)).count() <= OMEGA as usize
}

/// (T3).
pub fn in_range(psi: &[u32]) -> bool {
    psi.iter().all(|&x| x >= T3_LOW && x < T3_END)
}

impl Attempt<'_> {
    fn send(&mut self, step: u8, body: Vec<u8>) -> Vec<u8> {
        self.log.extend(&body);
        let mac = online::mac(&self.mac_key, step, &self.log);
        self.log.extend(mac);
        [&body[..], &mac].concat()
    }

    /// Takes message 1 or 2 of the other signer, and forms w1, the challenge and its own responses.
    pub fn challenged(&mut self, message: &[u8]) -> Challenged {
        self.log.extend(message);
        let other = unpack(message, 1536, 4);
        let w1: Vec<u32> = (0..1536).map(|i| (self.masked[i] + 32 - self.nu[i] - other[i]) & 15).collect();
        let c_tilde = mldsa::hash::commitment_hash(SET, &self.mu, &polys(&w1));
        let c = mldsa::sample::challenge(SET, &c_tilde);
        let (me, at) = (self.insider, [self.own, self.common]);
        let psi = [0, 1].map(|i| plus(&self.pieces[i].xi, &scaled(&times(&c, &me.s1[at[i]]), 8)));
        let psi2 = [0, 1].map(|i| plus(&self.pieces[i].xi2, &scaled(&times(&c, &me.s2[at[i]]), Q - 16)));
        let tag = tags::plus(&self.tag, &tags::combine(&c, &self.key_tags));
        Challenged { w1, c_tilde, ct0: centred(&times(&c, &me.t0)), c, psi, psi2, tag }
    }

    /// Takes message 3 or 4 of the other signer into the transcript.
    pub fn took(&mut self, message: &[u8]) {
        self.log.extend(message);
    }

    /// E1: message 1.
    pub fn start(&mut self) -> Vec<u8> {
        self.send(1, [pack(&self.nu, 4), self.nu_tag.clone()].concat())
    }

    /// E1: the close.
    pub fn close(&self) -> Vec<u8> {
        hash::mac(&self.mac_key, b"nunatak/sign-close", &self.log).to_vec()
    }

    /// E1: message 3 on any values.
    pub fn open(&mut self, psi: &[u32], psi2: &[u32], tag: &Tag) -> Vec<u8> {
        let mut body = [pack(psi2, 23), pack(psi, 23)].concat();
        tags::encode(tag, &mut body);
        self.send(3, body)
    }

    /// E2: message 2, with the top values of any psi'.
    pub fn answer(&mut self, psi2: &[u32]) -> Vec<u8> {
        let tops: Vec<u32> = psi2.iter().map(|x| x >> 7).collect();
        self.send(2, [pack(&self.nu, 4), self.nu_tag.clone(), pack(&tops, 16)].concat())
    }

    /// E2: a release of any values, with its true dither and masks.
    pub fn release(&mut self, psi: &[u32], psi2: &[u32], tag: &Tag) -> Vec<u8> {
        let lows: Vec<u32> = psi2.iter().map(|x| x & 127).collect();
        let mut body = [vec![1], pack(&lows, 7), pack(psi, 23)].concat();
        tags::encode(tag, &mut body);
        body.extend(pack(&self.pieces[0].dither, 3));
        body.extend(pack(&plus(&self.pieces[0].mask, &[171; 1280]), 9));
        self.send(4, body)
    }

    /// E2: the reject.
    pub fn reject(&mut self) -> Vec<u8> {
        self.send(4, vec![0])
    }

    /// E1: z from the sum psi and a release, by step 7 of Finish. Of psi and psi plus or minus q it takes the one
    /// that 8 divides once g and the dithers are counted, so z is the true response also outside (T3). None if
    /// none of the three fits.
    pub fn response(&self, psi: &[u32], from: &Released) -> Option<Vec<u32>> {
        let [own, common] = &self.pieces;
        let masks = plus(&plus(&own.mask, &common.mask), &from.mask);
        let one = |i: usize| {
            let v = (psi[i] + self.rounding[i]) as i32
                - (own.dither[i] + common.dither[i] + from.dither[i]) as i32;
            let v = [v, v - Q as i32, v + Q as i32].into_iter().find(|v| v % 8 == 0)?;
            Some(mldsa::ring::sub(from_signed(v / 8 - G as i32), masks[i]))
        };
        (0..1280).map(one).collect()
    }

    /// The signature with response z, if hints lead to w1 and z is short enough.
    pub fn signature(&self, at: &Challenged, z: &[u32]) -> Option<Vec<u8>> {
        let mut sig = vec![0; SET.sig_len()];
        self.insider.public.assemble(&at.c_tilde, &polys(z), &polys(&at.w1), &mut sig).then_some(sig)
    }
}

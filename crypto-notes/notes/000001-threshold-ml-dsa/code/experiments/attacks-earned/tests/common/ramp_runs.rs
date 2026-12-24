//! Runs of key generation of rime-wider at 7 of 10, and sessions, taken step by step through the calls of a host.
use crate::params::{K, L, RESPONSE};
use crate::steer::Pick;
use crate::*;
use attacks_earned::source;
use mldsa::{Poly, ring};

pub fn ramp() -> Row {
    Row::find(7, 10, 0).unwrap()
}

/// The lasting seeds of ten parties and their enrolments.
pub fn enrolled(label: u64) -> (Vec<[u8; 64]>, Vec<Vec<u8>>) {
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| source("seed", i, label)).collect();
    let keys = seeds.iter().map(enrol).collect();
    (seeds, keys)
}

/// The body of an entry, without its signature.
pub fn body(entry: &[u8]) -> &[u8] {
    &entry[..entry.len() - keygen::SIGNATURE]
}

/// One run at each party. A place with no process sends what the play puts there.
pub struct Run {
    pub seeds: Vec<[u8; 64]>,
    pub description: Vec<u8>,
    pub states: Vec<Option<Box<KeyGen>>>,
    /// The entries of the round that is due, that round, and the entries of each round before it.
    pub entries: Vec<Vec<u8>>,
    pub round: usize,
    pub past: Vec<Vec<Vec<u8>>>,
    pub done: Vec<Option<Box<Signer>>>,
    /// The record and the certificate, once a party has them.
    pub key: Option<(Vec<u8>, Vec<u8>)>,
}

impl Run {
    /// Party i, from 0, takes draw number draw(i) of its source.
    pub fn start(label: u64, draw: impl Fn(usize) -> u64) -> Run {
        let (seeds, keys) = enrolled(label);
        let description = describe(&ramp(), &keys).unwrap();
        let start = |i: usize| {
            let (k, entry) =
                KeyGen::start(&seeds[i], i as Party + 1, &description, &source("run", i, draw(i))).unwrap();
            (Some(Box::new(k)), entry)
        };
        let (states, entries) = (0..10).map(start).unzip();
        let done = (0..10).map(|_| None).collect();
        Run { seeds, description, states, entries, round: 1, past: Vec::new(), done, key: None }
    }

    /// Gives all entries to these parties, and lists those that do not take them or abort.
    pub fn deliver(&mut self, to: Parties) -> Vec<(Party, Abort)> {
        let reply = self.entries.concat();
        self.past.push(self.entries.clone());
        self.round += 1;
        let mut refusals = Vec::new();
        for i in sets::members(to) {
            let at = usize::from(i) - 1;
            let Some(k) = self.states[at].take() else { continue };
            match k.on_reply(&reply) {
                Ok(Heard::Done(Next::Send(k, entry))) => {
                    (self.states[at], self.entries[at]) = (Some(k), entry)
                }
                Ok(Heard::Done(Next::Done(p, record, certificate))) => {
                    (self.done[at], self.key) = (Some(p), Some((record, certificate)))
                }
                Ok(Heard::Back(k, why)) => {
                    self.states[at] = Some(k);
                    refusals.push((i, why));
                }
                Err(why) => refusals.push((i, why)),
            }
        }
        refusals
    }

    pub fn step(&mut self) -> Vec<(Party, Abort)> {
        self.deliver(1023)
    }

    /// Goes on, with no refusal, until the entries of this round are due. Past round 8 the key stands.
    pub fn until(&mut self, round: usize) -> &mut Run {
        while self.round < round {
            assert_eq!(self.step(), [], "round {}", self.round - 1);
        }
        self
    }

    pub fn state(&mut self, i: Party) -> &mut KeyGen {
        self.states[usize::from(i) - 1].as_mut().unwrap()
    }

    /// Reads the seeds that the runs of these parties hold, by the place of their piece.
    pub fn read(&mut self, parties: Parties, out: &mut [Option<Key>]) {
        let holders = family::holders(&ramp());
        for i in sets::members(parties) {
            for (a, m) in sets::holding(&holders, sets::one(i)).into_iter().enumerate() {
                out[m] = Some(self.state(i).seeds_mut()[32 * a..32 * a + 32].try_into().unwrap());
            }
        }
    }

    pub fn did(&self) -> Digest {
        labels::description(&self.description)
    }

    /// view_r, from the relayed entries.
    pub fn view(&self, r: usize) -> Digest {
        (1..=r).fold(self.did(), |view, a| labels::view(&view, a as u8, &self.past[a - 1].concat()))
    }

    /// The salt and rho that the entries of rounds 1 and 4 give.
    pub fn toss(&self, coins: &[Vec<u8>]) -> (Digest, Key) {
        labels::salt(
            &self.did(),
            &self.view(1),
            &coins.iter().flat_map(|e| body(e).to_vec()).collect::<Vec<u8>>(),
        )
    }

    /// The value that party j opened, from its entries of rounds 5 and 7.
    pub fn opening(&self, j: Party) -> Vec<u8> {
        let at = usize::from(j) - 1;
        let mut value = body(&self.past[4][at])[64..].to_vec();
        let pad =
            labels::contribution_pad(&self.did(), &self.view(4), j, body(&self.past[6][at]), value.len());
        wipe::xor(&mut value, &pad.0);
        value
    }

    /// The group, as a relying party checks it.
    pub fn checked(&self) -> Option<Group> {
        let (record, certificate) = self.key.as_ref()?;
        check_record(&self.description, record, certificate).ok()
    }

    pub fn signers(&self, set: Parties) -> Vec<&Signer> {
        sets::members(set).iter().map(|&i| &**self.done[usize::from(i) - 1].as_ref().unwrap()).collect()
    }
}

/// A stock ML-DSA-65 secret of the adversary, and its image under the matrix of rho.
pub fn own_secret(rho: &Key) -> (Vec<Poly>, Vec<Poly>) {
    let mut e = vec![[0; 256]; L + K];
    let (one, two) = e.split_at_mut(L);
    assert!(mldsa::sample::expand_s(mldsa::Set::MlDsa65, &source("own", 0, 0), one, two));
    let image = piece::image(&labels::matrix(rho).0, &e).0.to_vec();
    e.truncate(L);
    (e, image)
}

/// The fraction and the image in a contribution.
pub fn parts_of(value: &[u8]) -> (Vec<Poly>, Vec<Poly>) {
    (pack::take(value, 10, L + K), pack::take(&value[ramp().fraction_len()..], 23, K))
}

/// The contribution that cancels these ones and leaves this image, with the fraction zero.
pub fn cancelling(others: &[Vec<u8>], image: &[Poly]) -> Vec<u8> {
    let (mut phi, mut left) = (vec![[0u32; 256]; L + K], image.to_vec());
    for value in others {
        let (f, y) = parts_of(value);
        let less = |(a, b): (&mut u32, &u32)| *a = (*a + 1024 - b) % 1024;
        phi.as_flattened_mut().iter_mut().zip(f.as_flattened()).for_each(less);
        (0..K).for_each(|l| ring::sub_assign(&mut left[l], &y[l]));
    }
    let mut out = vec![0; others[0].len()];
    pack::put(&phi, 10, &mut out, 0);
    pack::put(&left, 23, &mut out, ramp().fraction_len());
    out
}

/// The first part of the key that the seeds of all pieces give under a salt.
pub fn key_of(row: &Row, salt: &Digest, seeds: &[Option<Key>]) -> Vec<Poly> {
    let (shape, mut total) = (piece::piece_shape(row), vec![[0i64; 256]; L + K]);
    for (m, seed) in seeds.iter().enumerate() {
        if let Some(seed) = seed {
            piece::add_small(&mut total, &piece::piece(&shape, seed, salt, m).0.0);
        }
    }
    total[..L].iter().map(|p| p.map(|x| ring::reduce_signed(x >> row.grid))).collect()
}

/// What a session shows: the attempts that were asked for with their picks, the label of the masks, the responses as
/// their signers sent them, and the signature.
#[derive(Default)]
pub struct Seen {
    pub set: Parties,
    pub asked: Vec<(usize, Pick)>,
    pub label: Vec<u8>,
    pub sent: Vec<Vec<Vec<Poly>>>,
    pub sig: Option<Vec<u8>>,
}

impl Seen {
    /// Takes off z the masks that party i adds at attempt k, under these keys of its pairs.
    pub fn unmask(&self, i: Party, k: usize, key: impl Fn(Party) -> Key, z: &mut [Poly]) {
        for j in sets::members(self.set).into_iter().filter(|&j| j != i) {
            let mask = hash::mask(&key(j), &self.label[..].try_into().unwrap(), k as u16, 2560 * L);
            party::add_mask(&mask.0, i > j, z);
        }
    }
}

/// The first part of the share of a party in a set, modulo q.
pub fn share_of(p: &Signer, set: Parties) -> Vec<Poly> {
    let mut x = piece::reduce(&p.share(set).0.0[..L].to_vec()).0.to_vec();
    piece::scale_by(&mut x, group::power(share::scale(&p.g.row) as u32, mldsa::Q - 2));
    x
}

/// For the judge: the first part of the nonce of attempt k in session number.
pub fn nonce_of(p: &Signer, number: u64, k: usize) -> Vec<Poly> {
    let own = &p.keys[usize::from(p.i) - 1].0;
    let token = hash::token(&p.g.gid, p.i, own, &source("commit", p.i.into(), number));
    let y = piece::draw(&p.g.nonce, &hash::nonce(&token.0, k as u16, p.g.nonce.blocks()).0).0;
    y.0[..L].iter().map(ring::lifted).collect()
}

/// One session with the crate's coordinator. A signer stays silent at Reveal unless its host approves. Before the
/// coordinator reads the response of the first signer on a pick, add(c) is added to it.
pub fn session_with(
    g: &Group,
    signers: &[&Signer],
    message: &[u8],
    number: u64,
    approves: impl Fn(&Signer) -> bool,
    add: impl Fn(&Poly) -> Option<Vec<Poly>>,
) -> Result<Seen, Abort> {
    fn ran<S, T>(heard: Result<Heard<S, T>, Abort>) -> Result<T, Abort> {
        match heard? {
            Heard::Done(x) => Ok(x),
            Heard::Back(_, why) => Err(why),
        }
    }
    let set = signers.iter().map(|p| sets::one(p.party())).sum();
    let name: Name = source("name", 0, number);
    let ask = Session::ask(g, &name);
    let each = signers.iter().map(|p| p.on_commit(&ask, &source("commit", p.party().into(), number)));
    let (states, values): (Vec<_>, Vec<_>) = each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let mut desk = Session::committed(g, set, &name, &values)?;
    let reveal = desk.reveal(g, b"", message)?;
    if !signers.iter().all(|p| approves(p)) {
        return desk.revealed(g, &vec![Vec::new(); signers.len()]).map(|_| Seen::default());
    }
    let each = signers.iter().zip(states).map(|(p, c)| ran(p.on_reveal(c, &reveal, b"", message)));
    let (states, values): (Vec<_>, Vec<_>) = each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let flag = desk.revealed(g, &values)?;
    let each = signers.iter().zip(states).map(|(p, r)| ran(p.on_flag(r, &flag)));
    let (states, values): (Vec<_>, Vec<_>) = each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let Some(respond) = desk.flagged(g, &values)? else { return Ok(Seen::default()) };
    let each = signers.iter().zip(states).map(|(p, f)| ran(p.on_respond(f, &respond)));
    let mut values = each.collect::<Result<Vec<_>, _>>()?;
    // Anyone forms the picks and the label from the requests.
    let (sum, mu) = (&reveal[HEAD + 8 + 64 * signers.len()..], g.mu(b"", message)?);
    let pick = |k: usize| {
        let w = padded::open(g, &sets::members(set), sum, &flag[LONG_HEAD..], k, 1);
        steer::steer(&g.steer, g.row.hidden, &mu, &w)
    };
    let hash_of = |k: usize| pick(k).map_or(vec![0; 49], |p| [&[1], &p.hash[..]].concat());
    let hashes: Vec<u8> = (0..g.row.attempts).flat_map(hash_of).collect();
    let label = hash::label(&flag[3..LONG_HEAD].try_into().unwrap(), &hashes).to_vec();
    let numbers = respond[LONG_HEAD..].chunks(2).map(|k| usize::from(u16::from_le_bytes([k[0], k[1]])));
    let asked: Vec<(usize, Pick)> = numbers.map(|k| (k, pick(k).unwrap())).collect();
    let read = |v: &Vec<u8>| v[LONG_HEAD..].chunks(RESPONSE).map(|z| pack::take(z, 23, L)).collect();
    let sent: Vec<Vec<Vec<Poly>>> = values.iter().map(read).collect();
    for (m, (_, p)) in asked.iter().enumerate() {
        if let Some(more) = add(&p.c) {
            let mut z = sent[0][m].clone();
            (0..L).for_each(|l| ring::add_assign(&mut z[l], &more[l]));
            let at = LONG_HEAD + RESPONSE * m;
            values[0][at..at + RESPONSE].fill(0);
            pack::put(&z, 23, &mut values[0], at);
        }
    }
    let sig = desk.responded(g, &values)?;
    Ok(Seen { set, asked, label, sent, sig })
}

/// The same with hosts that approve.
pub fn session(
    g: &Group,
    signers: &[&Signer],
    number: u64,
    add: impl Fn(&Poly) -> Option<Vec<Poly>>,
) -> Result<Seen, Abort> {
    session_with(g, signers, b"test", number, |_| true, add)
}

/// The number of these sessions that end in a signature which the stock verifiers accept. A refusal stops the test.
pub fn signed(
    g: &Group,
    signers: &[&Signer],
    numbers: std::ops::Range<u64>,
    add: impl Fn(&Poly) -> Option<Vec<Poly>>,
) -> usize {
    let passes = |n: &u64| {
        let sig = session(g, signers, *n, &add).unwrap().sig;
        sig.is_some_and(|s| harness::stock::verifies(g.public_key(), b"", b"test", &s))
    };
    numbers.filter(passes).count()
}

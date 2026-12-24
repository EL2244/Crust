//! Key generation (section 7 of the specification) as the adversary computes it from the seeds and pair keys that
//! it holds: pair keys from an own seed, pads and tags of messages, the tables of the proofs, and the proofs.
use crate::ring::{matrix_times, pack, plus};
use kem::Set::MlKem1024;
use mldsa::ring::{add, mul, sub};
use mldsa::{Matrix, Stream};
use nunatak::field::{Field, Fq11};
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{self, COEFFS, DEALT, DIGITS, Job, S1_LEN};
use nunatak::proof::{Coin, First, Prover, Second, Shape, sent};
use nunatak::{Roles, draw};

/// Bytes of an encapsulation key or a ciphertext.
const KEM: usize = 1568;

fn first_32(bytes: &[u8]) -> Key {
    bytes[..32].try_into().unwrap()
}

fn squeezed<const N: usize>(mut stream: Stream) -> [u8; N] {
    let mut out = [0; N];
    stream.squeeze(&mut out);
    out
}

/// seed_i, from the job, the number, the list, the fresh seed and the lasting secret.
pub fn own_seed(job: Job, party: usize, keys: &[Vec<u8>; 3], fresh: &Key, identity: &Key) -> Key {
    let roles = if let Job::Generate(roles) = job { roles.byte() } else { 0 };
    let mut data = [b"nunatak/keygen-identity", &fresh[..], &[roles, party as u8]].concat();
    keys.iter().for_each(|key| data.extend([&(key.len() as u64).to_le_bytes()[..], key].concat()));
    first_32(&hash::digest(identity, &data))
}

/// The seed of the decapsulation key that a party uses with a higher peer.
pub fn decapsulation_seed(own: &Key, peer: usize) -> [u8; 64] {
    squeezed(hash::stream(own, &[0; 64], b"nunatak/keygen-kem", peer as u32))
}

/// The messages of rounds 0 and 1 as one party holds them, without heads.
#[derive(Clone)]
pub struct Heard {
    /// The job.
    pub job: Job,
    /// The broadcasts of round 0.
    pub hello: [Vec<u8>; 3],
    /// The ciphertexts of round 1.
    pub ciphertexts: [Vec<u8>; 3],
}

fn job_byte(job: Job) -> u8 {
    if let Job::Generate(roles) = job { roles.byte() } else { 0 }
}

/// The bytes that the run digest reads before the broadcasts.
pub fn digest_head(job: Job, keys: &[Vec<u8>; 3]) -> Vec<u8> {
    let key = |k: &Vec<u8>| [&(k.len() as u64).to_le_bytes()[..], k].concat();
    [b"nunatak/keygen-run".to_vec(), vec![job_byte(job)], keys.iter().flat_map(key).collect()].concat()
}

/// The head of a message of round 1.
pub fn head(party: usize, digest: &[u8]) -> Vec<u8> {
    [b"nunatak/keygen-bound", &[party as u8][..], digest].concat()
}

impl Heard {
    /// sid.
    pub fn sid(&self) -> Sid {
        let all = [self.hello.concat(), self.ciphertexts.concat()].concat();
        hash::sid(&[b"nunatak/keygen", &[job_byte(self.job)][..], &all].concat())
    }

    /// The encapsulation key of a party for a higher peer.
    pub fn key_of(&self, party: usize, peer: usize) -> &[u8] {
        &self.hello[party][32 + (peer - party - 1) * KEM..][..KEM]
    }

    /// The shared secret that a decapsulation key of party gives on the ciphertext of a higher peer.
    pub fn decapsulated(&self, seed: &[u8; 64], party: usize, peer: usize) -> Key {
        *kem::decapsulate(MlKem1024, seed, &self.ciphertexts[peer][party * KEM..][..KEM]).unwrap()
    }

    /// The shared secret of party and peer, as the own seed of party gives it.
    pub fn secret(&self, own: &Key, party: usize, peer: usize) -> Key {
        if party < peer {
            return self.decapsulated(&decapsulation_seed(own, peer), party, peer);
        }
        let ek = self.key_of(peer, party);
        let mine = squeezed(hash::stream(own, &[0; 64], b"nunatak/keygen-coins", peer as u32));
        *kem::encapsulate(MlKem1024, ek, &hash::coins(&mine, ek)).unwrap().1
    }

    /// The pair keys of these shared secrets, each given with the party that lacks it. Other keys are zero.
    pub fn pairs(&self, secrets: &[(usize, Key)]) -> Pairs {
        let (sid, mut keys) = (self.sid(), [[0; 32]; 3]);
        for (j, secret) in secrets {
            keys[*j] = squeezed(hash::stream(secret, &sid, b"nunatak/keygen-pair", 0));
        }
        Pairs { sid, keys }
    }

    /// The pair keys that these own seeds give, each given with its party.
    pub fn pairs_of(&self, seeds: &[(usize, Key)]) -> Pairs {
        let links = |&(i, own): &(usize, Key)| {
            (0..3).filter(move |&j| j != i).map(move |j| (3 - i - j, self.secret(&own, i, j)))
        };
        self.pairs(&seeds.iter().flat_map(links).collect::<Vec<_>>())
    }
}

/// sid and the pair keys of a run.
#[derive(Clone)]
pub struct Pairs {
    /// sid.
    pub sid: Sid,
    /// The pair keys, by the party that lacks them.
    pub keys: [Key; 3],
}

impl Pairs {
    fn stream(&self, j: usize, label: &str, number: usize) -> Stream {
        hash::stream(&self.keys[j], &self.sid, format!("nunatak/keygen-{label}").as_bytes(), number as u32)
    }

    fn one(&self, j: usize, label: &str, number: usize) -> Key {
        squeezed(self.stream(j, label, number))
    }

    fn uniform(&self, j: usize, label: &str, count: usize) -> Vec<u32> {
        let mut stream = self.stream(j, label, 0);
        (0..count).map(|_| draw::below_q(&mut stream)).collect()
    }

    /// The digits x_J.
    pub fn digits(&self, j: usize) -> Vec<u32> {
        let mut stream = self.stream(j, "digit", 0);
        (0..DIGITS).map(|_| draw::below(&mut stream, 3, 3)).collect()
    }

    /// o^(1), from the pair key of piece A.
    pub fn dealt(&self, a: usize) -> Vec<u32> {
        self.uniform(a, "dealt", DEALT)
    }

    /// The piece s_A or s_B.
    pub fn piece(&self, j: usize) -> Vec<u32> {
        self.uniform(j, "piece", COEFFS)
    }

    /// rho_J.
    pub fn rho(&self, j: usize) -> Key {
        self.one(j, "rho", 0)
    }

    /// The key of an honest generation, s1 and then s2, from all three pair keys.
    pub fn key(&self) -> Vec<u32> {
        let x = [0, 1, 2].map(|j| self.digits(j));
        let digit = |d: usize| (x[0][d] + x[1][d] + x[2][d]) % 3;
        (0..COEFFS).map(|c| sub(3 * digit(2 * c) + digit(2 * c + 1), 4)).collect()
    }

    /// A signer's digest of the dealing, under the pair key that it shares with D.
    pub fn held(&self, j: usize, dealt: &[u32]) -> Vec<u8> {
        let data = [b"nunatak/keygen-held".to_vec(), pack(dealt, 23)].concat();
        hash::digest(&self.one(j, "held", 0), &data).to_vec()
    }

    fn padded(&self, step: usize, from: usize, to: usize, tag: &[u8], body: &[u8]) -> Vec<u8> {
        let name = hash::sid(&[&self.sid[..], tag].concat());
        let place = (3 * step + from) as u32;
        let mut pad = hash::stream(&self.keys[3 - from - to], &name, b"nunatak/keygen-pad", place);
        body.iter().map(|b| b ^ pad.byte()).collect()
    }

    /// The body of a message of a round from 2 on.
    pub fn opened(&self, step: usize, from: usize, to: usize, message: &[u8]) -> Vec<u8> {
        let (body, tag) = message.split_at(message.len() - 32);
        self.padded(step, from, to, tag, body)
    }

    /// The message on a body, with the heads that its tag reads.
    pub fn sealed(&self, step: usize, from: usize, to: usize, heads: &[u8], body: &[u8]) -> Vec<u8> {
        let key = self.one(3 - from - to, "link", 3 * step + from);
        let tag = hash::mac(&key, b"nunatak/keygen-link", &[heads, body].concat());
        [self.padded(step, from, to, &tag, body), tag.to_vec()].concat()
    }

    /// The opening of piece j of rho (what = 0) or t (what = 1) that a party sends: the value or its keyed hash.
    pub fn opening(&self, from: usize, j: usize, what: usize, value: &[u8]) -> Vec<u8> {
        if from == (j + 1) % 3 {
            return value.to_vec();
        }
        hash::mac(&self.one((j + 1) % 3, "open", 2 * j + what), b"nunatak/keygen-open", value).to_vec()
    }

    /// The echo from one party to another, on the piece that both hold.
    pub fn echo(&self, from: usize, to: usize, rho: &Key, t: &[u32], common: &[u32]) -> Vec<u8> {
        let data = [b"nunatak/keygen-echo", &self.sid[..], rho, &pack(t, 23), &pack(common, 23)].concat();
        hash::digest(&self.one(3 - from - to, "echo", from), &data).to_vec()
    }

    /// The piece hash of piece j.
    pub fn seal(&self, j: usize, piece: &[u32]) -> Vec<u8> {
        keygen::seal(&self.one(j, "seal", 0), &piece[..S1_LEN], &piece[S1_LEN..]).unwrap().to_vec()
    }
}

/// A s1 + s2 of a piece.
pub fn public_piece(a: &Matrix, piece: &[u32]) -> Vec<u32> {
    plus(&matrix_times(a, &piece[..S1_LEN]), &piece[S1_LEN..])
}

/// The factors of proof 0 at E1.
pub fn bits_first(xa: &[u32]) -> Vec<u32> {
    xa.iter().flat_map(|&x| [0, 1, 2, 0, 1, 2].map(|i| u32::from(x == i))).collect()
}

/// The factors of proof 0 at E2.
pub fn bits_second(xb: &[u32]) -> Vec<u32> {
    xb.iter().flat_map(|&x| [1, 0, 2, 2, 1, 0].map(|i| u32::from(x == i))).collect()
}

/// The true o^(2).
pub fn dealt_second(xa: &[u32], xb: &[u32], first: &[u32]) -> Vec<u32> {
    (0..DEALT).map(|i| sub(u32::from((xa[i / 2] + xb[i / 2]) % 3 == 1 + i as u32 % 2), first[i])).collect()
}

/// The factors of proof 1 or 2 at D.
pub fn dealt_factors(dealt: &[u32]) -> Vec<u32> {
    (0..DEALT).map(|i| mul([3, 3, 1, 1][i % 4], dealt[i])).collect()
}

/// (k_1, k_2) of a digit of piece C.
pub fn digit_factors(x: u32) -> [u32; 2] {
    [[1, 2], [1, sub(0, 1)], [sub(0, 2), sub(0, 1)]][x as usize]
}

/// d_1 or d_2 at coefficient c, for the two digits of piece C there.
pub fn signer_value(u: &[u32], piece: &[u32], c: usize, x: u32, x2: u32) -> u32 {
    let v = [digit_factors(x), digit_factors(x2)].concat();
    sub((0..4).fold(0, |sum, i| add(sum, mul(u[4 * c + i], v[i]))), piece[c])
}

/// A verifier's final: its factor, its share and the last point.
pub type Final = [Fq11; 3];

/// The bytes of a final.
pub fn final_bytes(values: &Final) -> Vec<u8> {
    let mut out = vec![0; 99];
    out.chunks_mut(33).zip(values).for_each(|(place, x)| x.to_bytes(place));
    out
}

/// The final in the last 99 bytes of a body.
pub fn final_of(body: &[u8]) -> Final {
    std::array::from_fn(|i| Fq11::from_bytes(&body[body.len() - 99 + 33 * i..][..33]).unwrap())
}

/// Proof p of a run: 0 of D, 1 of E1 and 2 of E2.
pub struct Proof<'a> {
    pairs: &'a Pairs,
    p: usize,
    /// The prover, V1 and V2.
    pub parties: [usize; 3],
}

impl Proof<'_> {
    /// Proof p under these roles.
    pub fn new(pairs: &Pairs, roles: Roles, p: usize) -> Proof<'_> {
        let Roles { dealer, first, second } = roles;
        Proof {
            pairs,
            p,
            parties: [[dealer, first, second], [first, dealer, second], [second, dealer, first]][p],
        }
    }

    fn shape(&self) -> Shape {
        Shape { products: if self.p == 0 { vec![3; DEALT / 16] } else { vec![4; COEFFS / 16] } }
    }

    fn stream(&self, verifier: usize) -> Stream {
        self.pairs.stream(3 - self.parties[0] - self.parties[verifier], "proof", self.p)
    }

    fn point(&self, chain: &[u8]) -> Fq11 {
        let sid = &self.pairs.sid;
        let (mut input, mut point) =
            ([&chain[..64], &hash::coin_head(sid, &chain[..64])].concat(), Fq11::zero());
        for digest in chain.chunks(64).skip(1) {
            input.extend(digest);
            point = Fq11::point(sid, &input);
            input.extend(&final_bytes(&[point; 3])[..33]);
        }
        point
    }

    fn coin(&self, chain: &[u8], level: usize) -> Coin<Fq11> {
        match level {
            0 => Coin::Oracle(self.pairs.sid, chain[..64].try_into().unwrap()),
            _ => Coin::Point(self.point(&chain[..64 * (level + 1)])),
        }
    }

    /// The prover's chain of digests and its levels. held is a signer's digest of the dealing.
    pub fn prove(&self, u: &[u32], v: &[u32], statement: &[u8], held: Option<&[u8]>) -> (Vec<u8>, Vec<u8>) {
        let one = self.pairs.one(self.parties[1], "salt", self.p);
        let salt = held.map_or(one, |held| first_32(&hash::digest(&one, held)));
        let digest = |place: u8, data: &[u8]| {
            hash::digest(&salt, &[&self.pairs.sid[..], &[self.p as u8, place], data].concat())
        };
        let (mut chain, mut levels) = (digest(0, statement).to_vec(), Vec::new());
        let (mut first, mut second) = (self.stream(1), self.stream(2));
        let mut prover = Prover::<Fq11>::new(&self.shape(), u, v).unwrap();
        for level in 0..5 {
            let bytes = prover.level(self.coin(&chain, level), &mut first, &mut second).unwrap();
            chain.extend(digest(level as u8 + 1, &bytes));
            levels.extend(bytes);
        }
        (chain, levels)
    }

    /// The final of V1, whose linear terms are the negatives of less.
    pub fn first(&self, u: &[u32], less: &[u32], chain: &[u8]) -> Final {
        let l: Vec<u32> = less.iter().map(|&x| sub(0, x)).collect();
        let (mut state, mut stream) = (First::<Fq11>::new(&self.shape(), u, &l).unwrap(), self.stream(1));
        (0..5).for_each(|level| state.level(self.coin(chain, level), &mut stream).unwrap());
        let (factor, share) = state.finish(self.point(chain)).unwrap();
        [factor, share, self.point(chain)]
    }

    /// The final of V2.
    pub fn second(&self, v: &[u32], less: &[u32], chain: &[u8], levels: &[u8]) -> Final {
        let l: Vec<u32> = less.iter().map(|&x| sub(0, x)).collect();
        let (mut state, mut stream) = (Second::<Fq11>::new(&self.shape(), v, &l).unwrap(), self.stream(2));
        let mut rest = levels;
        for (level, count) in sent(self.shape().slots()).into_iter().enumerate() {
            let (part, after) = rest.split_at(33 * count);
            state.level(self.coin(chain, level), part, &mut stream).unwrap();
            rest = after;
        }
        let (factor, share) = state.finish(self.point(chain)).unwrap();
        [factor, share, self.point(chain)]
    }
}

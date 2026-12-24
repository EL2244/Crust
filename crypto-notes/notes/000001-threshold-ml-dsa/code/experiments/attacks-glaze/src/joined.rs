//! Shared parts of the plays on the joined form and on its keys on small groups: a deal on many sets, releases as a
//! coordinator sees them, arithmetic on responses and a forger for both parameter sets.
use crate::NEVER;
use glaze::dealer::Member;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::params::Format;
use glaze_joined::coordinator::Block;
use glaze_joined::form::Form;
use glaze_joined::keys::{self, Entry, Group, Key, List};
use glaze_joined::rows::{self, Row};
use glaze_joined::wire::{self, Digest, HEAD, LINK};
use glaze_joined::{install, pool};
use honest::keys::REDUCED;
use honest::run::{Desk, into_window, signers};
use mldsa::{PublicKey, Set};
use rime_wider::big;
use std::sync::Arc;

/// The dealers, the coordinator and the honest runs of the tests of glaze-joined.
#[allow(dead_code, missing_docs)]
#[path = "../../../glaze/joined/tests/common/mod.rs"]
pub mod honest;

/// A polynomial with integer coefficients.
pub type Int = [i64; 256];
/// The prime of the responses.
pub const P: i64 = rows::RESPONSE_PRIME;
/// The modulus of ML-DSA.
pub const Q: i64 = glaze::params::Q;

/// The residue of x modulo m that is least in size.
pub fn centred(x: i64, m: i64) -> i64 {
    let r = x.rem_euclid(m);
    if 2 * r > m { r - m } else { r }
}

/// x^e modulo m.
pub fn power(x: i64, mut e: i64, m: i64) -> i64 {
    let (mut base, mut out) = (x.rem_euclid(m), 1);
    while e > 0 {
        if e & 1 == 1 {
            out = out * base % m;
        }
        (base, e) = (base * base % m, e >> 1);
    }
    out
}

/// a b modulo X^256 + 1 and m, for m below 2^24.
pub fn times(a: &Int, b: &Int, m: i64) -> Int {
    let (a, b, mut out) = (a.map(|x| x.rem_euclid(m)), b.map(|x| x.rem_euclid(m)), [0i64; 256]);
    for i in 0..256 {
        for j in 0..256 {
            let term = a[i] * b[j];
            out[(i + j) % 256] += if i + j < 256 { term } else { -term };
        }
    }
    out.map(|x| x.rem_euclid(m))
}

/// The inverse of c modulo X^256 + 1 and the prime m, if there is one.
pub fn inverse(c: &Int, m: i64) -> Option<Int> {
    let entry = |row: usize, col: usize| if row >= col { c[row - col] } else { -c[256 + row - col] };
    let line = |r: usize| (0..256).map(|x| entry(r, x).rem_euclid(m)).chain([i64::from(r == 0)]).collect();
    let mut a: Vec<Vec<i64>> = (0..256).map(line).collect();
    for k in 0..256 {
        let pivot = (k..256).find(|&r| a[r][k] != 0)?;
        a.swap(k, pivot);
        let by = power(a[k][k], m - 2, m);
        let top: Vec<i64> = a[k].iter().map(|x| x * by % m).collect();
        for r in 0..256 {
            let f = a[r][k];
            (k..257)
                .for_each(|x| a[r][x] = if r == k { top[x] } else { (a[r][x] - f * top[x]).rem_euclid(m) });
        }
    }
    Some(std::array::from_fn(|r| a[r][256]))
}

/// Whether s1 and the public key alone sign a message that nobody approved, for the stock verifiers.
pub fn forges(pk: &[u8], s1: &[Int]) -> bool {
    let set = if pk.len() == Set::MlDsa87.pk_len() { Set::MlDsa87 } else { Set::MlDsa65 };
    let (key, p) = (PublicKey::expand(set, pk).expect("a key"), set.params());
    let mu = mldsa::hash::mu(&key.tr, b"", NEVER).expect("a digest");
    let mut d = Draw::new("attacks-glaze/forge", &[pk]);
    (0..300).any(|_| {
        let mut mask =
            || mldsa::ring::reduce_signed(d.below(u64::from(p.gamma1)) as i64 - i64::from(p.gamma1 / 2));
        let mut z: Vec<mldsa::Poly> = (0..p.l).map(|_| std::array::from_fn(|_| mask())).collect();
        let (mut w, mut sig) = (vec![[0; 256]; p.k], vec![0; set.sig_len()]);
        key.a.times(&z, &mut w);
        let w1: Vec<mldsa::Poly> = w.iter().map(|x| mldsa::round::high_bits(set, x)).collect();
        let c_tilde = mldsa::hash::commitment_hash(set, &mu, &w1);
        let c = mldsa::sample::challenge(set, &c_tilde);
        for j in 0..p.l {
            let s = s1[j].map(mldsa::ring::reduce_signed);
            mldsa::ring::add_assign(&mut z[j], &mldsa::ring::multiply(&c, &s));
        }
        key.assemble(&c_tilde, &z, &w1, &mut sig) && harness::stock::verifies(pk, b"", NEVER, &sig)
    })
}

/// The members of a set.
pub fn members(set: u32) -> Vec<usize> {
    (0..32).filter(|i| set >> i & 1 == 1).collect()
}

/// A dealt key for N > T with one row and any listed sets, before the dealer's tests. Pieces, shares and rests are
/// formed as in the tests of glaze-joined, and so is the fixed seed of the matrix, which fits the file [REDUCED].
pub struct Deal {
    /// The list.
    pub list: List,
    /// The row.
    pub row: Row,
    /// The public key.
    pub public: Public,
    /// u_0, where the key is recentred.
    pub centre: Option<Vec<Int>>,
    /// The members of each listed set, in the order of the list.
    pub members: Vec<Vec<Member>>,
}

impl Deal {
    /// The first deal from this seed on whose entries pass all tests of the dealer.
    pub fn passing(form: Form, number: u8, sets: &[u32], seed: u8) -> Deal {
        let deal =
            |s: u8| Deal::on(form, number, sets, &std::array::from_fn(|i| if i == 0 { s } else { seed }));
        let passes = |d: &Deal| (0..sets.len()).all(|x| d.entries(x).is_some());
        (0..4).map(deal).find(passes).expect("a key passes its check")
    }

    /// The deal on these bytes.
    pub fn on(form: Form, number: u8, sets: &[u32], fresh: &[u8; 32]) -> Deal {
        let (mut sets, row) = (sets.to_vec(), rows::formed(number, form).expect("a row"));
        sets.sort();
        let (list, class, mut seed) =
            (List::formed(form, &[number], &sets).expect("a list"), row.core, [0; 64]);
        list.seed(fresh, &mut seed);
        // The variances of Table 3a of proofs/glaze.md, in thousandths of rho^2.
        let (alpha, noise): (u64, &[u64]) = match (class.t, class.n) {
            (7, 10) => (5026, &[20_090, 15_130, 19_520]),
            (13, 19) => (10_170, &[56_250, 73_440, 300_400, 244_000, 184_300, 65_510]),
            _ => (13_630, &[87_200, 144_800, 927_600, 986_800, 1_347_000, 917_800, 433_200, 115_500]),
        };
        let spec = big::Spec {
            set: if class.format == Format::MlDsa87 { 87 } else { 65 },
            t: class.t as u16,
            n: class.n as u16,
            rho2: class.widths.map(|w| ((w * w) as u64, 1_000_000)),
            alpha: (alpha, 1000),
            noise: noise.iter().map(|&v| (v, 1000)).collect(),
            recentre: class.recentred().then_some((100, 1)),
        };
        let each = |&s: &u32| members(s).into_iter().map(move |i| (i as u16 + 1, u64::from(s)));
        let mut asked: Vec<(u16, u64)> = sets.iter().flat_map(each).collect();
        asked.sort();
        let parts = std::thread::scope(|scope| {
            let (spec, seed, asked) = (&spec, &seed, &asked);
            let part = |from| scope.spawn(move || big::partial(spec, seed, asked, from, 8).expect("a part"));
            let running: Vec<_> = (0..8).map(part).collect();
            running.into_iter().map(|h| h.join().expect("a thread ends")).collect()
        });
        let dealt = big::finish(&spec, &seed, &asked, parts).expect("a deal");
        let pair = |i: usize, j: usize| {
            Draw::new("attacks-glaze/pairs", &[&seed, &[i.min(j) as u8], &[i.max(j) as u8]]).key()
        };
        let member = |id: usize, s: u32| {
            let at = asked.binary_search(&(id as u16 + 1, u64::from(s))).expect("asked");
            let (party, set, share, rest, scale) = dealt.rests[at].clone();
            assert_eq!((party, set), asked[at]);
            Member { id, share, rest, scale, pairs: (0..class.n).map(|j| pair(id, j)).collect() }
        };
        let members: Vec<Vec<Member>> =
            sets.iter().map(|&s| members(s).into_iter().map(|i| member(i, s)).collect()).collect();
        let centre = Some(dealt.u0.clone()).filter(|u| !u.is_empty());
        let sum =
            |j: usize, i: usize| members[0].iter().map(|m| m.share[j][i]).sum::<i64>() / members[0][0].scale;
        let less = |j: usize, i: usize| centre.as_ref().map_or(0, |u| u[j][i]);
        let polys = class.format.l() + class.format.k();
        let key: Vec<Int> = (0..polys).map(|j| std::array::from_fn(|i| sum(j, i) - less(j, i))).collect();
        Deal { list, row, public: Public::of_key(class.format, [1; 32], &key), centre, members }
    }

    /// The entries of listed set number x, if the dealer's tests pass.
    pub fn entries(&self, x: usize) -> Option<Vec<Entry>> {
        let centre = self.centre.as_deref();
        keys::entries(&self.list, self.row.core.number, &self.public, centre, &self.members[x]).ok()
    }

    /// The keys that its members load, if the tests of dealer and load pass.
    pub fn keys(&self, x: usize) -> Option<Vec<Key>> {
        let g = glaze::session::key_name(&self.public);
        self.entries(x)?.into_iter().map(|e| keys::load(&g, &self.list, e).ok()).collect()
    }

    /// The group under the file [REDUCED], with no run of the test of a file.
    pub fn group(&self) -> Arc<Group> {
        let (p, number) = (&self.public, self.row.core.number);
        let bd = install::kept_digest(&self.row, &glaze::centred::digest(&p.rho, REDUCED));
        let kept = glaze::centred::Passed { row: number, bd, pd: [0; 64] };
        let tables = install::install(p, &self.list, number, REDUCED, Some(kept)).expect("tables");
        let t1: Vec<Int> = p.t1.iter().map(|x| x.map(i64::from)).collect();
        let public = Public::from_parts(p.format, p.rho, &t1, &p.t0);
        Arc::new(keys::group(public, self.centre.clone(), tables).expect("a group"))
    }
}

/// What leaves the signers in one call, with the public values that name it.
pub struct Release {
    /// The challenge.
    pub c: Int,
    /// The label of the masks.
    pub label: Digest,
    /// The responses, in the order of the set.
    pub responses: Vec<Vec<Int>>,
    /// Whether they gave a signature that the stock verifiers accept.
    pub signed: bool,
}

/// The values of a response.
pub fn values(reply: &[u8]) -> Vec<Int> {
    let flat = wire::unpack_bits(reply, wire::RESPONSE_BITS, reply.len() * 2 / 5).expect("values");
    flat.chunks(256).map(|x| std::array::from_fn(|i| i64::from(x[i]))).collect()
}

/// Signers of the plain form on a pool whose coins a dealer draws. With sure the coins lie in the middle of the window,
/// so that each attempt passes.
pub fn desk(group: &Arc<Group>, keys: Vec<Key>, blocks: usize, label: &str, sure: bool) -> Desk {
    let (seed, middle) = (harness::seed::fixed(label, 0), into_window(group));
    let change = |e: &mut [glaze_proof::Fp]| {
        if sure {
            middle(e)
        }
    };
    let (ready, pool) = pool::dealt(group, &keys, blocks, &seed, &change).expect("a pool");
    Desk { signers: signers(group, keys, ready), group: group.clone(), pool }
}

/// All steps on block b under an honest coordinator, on an approved message. None if no attempt passes.
pub fn release(d: &mut Desk, b: usize, message: &[u8]) -> Option<Release> {
    let (g, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(b));
    let mut block = Block::new(&g, &pool, b, &committed).expect("sums");
    let request = d.reveal(&mut block, message);
    d.score(&mut block, &request);
    let k = block.call()?;
    let call = block.prove_request(k);
    let each = block.answer_requests(&d.prove(&call).expect("proofs")).expect("requests");
    let replies = std::thread::scope(|scope| {
        let answer =
            |(s, r)| scope.spawn(move || glaze_joined::sign::Signer::answer(s, r).expect("a response"));
        let running: Vec<_> = d.signers.iter_mut().zip(each.iter().map(Vec::as_slice)).map(answer).collect();
        running.into_iter().map(|t| t.join().expect("a signer ends")).collect::<Vec<_>>()
    });
    // The toss seed is public, a hash of listed values. A dealt pool has no list, so it is read from a signer.
    let toss = d.signers[0].held(b).expect("a pool").0.toss;
    let set: Vec<u8> = pool.set.iter().flat_map(|&i| (i as u16).to_le_bytes()).collect();
    let (mu, bound) = (glaze::fips::mu(&g.public, message), &block.reveal_request()[HEAD..]);
    let parts: [&[u8]; 6] = [&pool.last, &toss, &(b as u32).to_le_bytes(), &set, &mu, bound];
    let content = wire::digest("glaze-joined/content", &parts);
    let scores = &call[call.len() - glaze_proof::pack::fp_bytes(pool.set.len())..];
    let links = &each[0][HEAD..HEAD + LINK * pool.set.len()];
    let label = wire::digest("glaze-joined/label", &[&content, &(k as u16).to_le_bytes(), scores, links]);
    let sig = block.combine(k, &replies);
    Some(Release {
        c: block.steer(k).expect("a pick").c,
        label,
        responses: replies.iter().map(|r| values(r)).collect(),
        signed: sig.is_some_and(|s| harness::stock::verifies(&g.public.pk, b"", message, &s)),
    })
}

/// Takes the mask that party id shares with party other off its response.
pub fn unmask(response: &mut [Int], label: &Digest, pair: &[u8; 32], id: usize, other: usize) {
    let mut d = Draw::new("glaze-joined/mask", &[pair, label]);
    for x in response.as_flattened_mut() {
        let mut b = [0u8; 16];
        d.fill(&mut b[..10]);
        let mask = (u128::from_le_bytes(b) % P as u128) as i64;
        *x = (*x - if other > id { mask } else { -mask }).rem_euclid(P);
    }
}

//! What a coalition reads from releases of honest signers whose stored values have changed. The readers take messages
//! of Table 2, public values and the stores of corrupt parties, and nothing else.
use crate::honest;
use crate::honest::Dealt;
use crate::plain::{self, Scored, World};
use glaze::dealer::{self, Member};
use glaze::draw::Draw;
use glaze::fips::{self, Public};
use glaze::key;
use glaze::list::{self, Entry, List};
use glaze::params::{self, Q, Row};
use glaze::ring::{Int, mul_ints, mul_sparse};
use glaze::session::{self, Abort, Group, Key, Signer};
use glaze::steer::Pick;
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring;
use rime_wider::big;
use std::collections::HashMap;
use std::sync::Arc;

/// Integer polynomials.
pub type Ints = Vec<Int>;

/// What the coordinator holds after one release.
pub struct Shown {
    /// The challenge.
    pub c: Int,
    /// The content of the block.
    pub content: Vec<u8>,
    /// The number of the attempt in its pool.
    pub number: usize,
    /// The masked responses, by place.
    pub z: Vec<Vec<u32>>,
    /// The cells of each member, from its padded cells and its opened seed.
    pub cells: Vec<Vec<[u16; 256]>>,
    /// Whether the responses combine into a signature that the stock verifiers accept.
    pub signed: bool,
}

/// The attempt that a coordinator names in a scored block, with its pick and the request of Prove.
pub type Named = Option<(usize, Pick, Vec<u8>)>;

/// The message that the honest parties approve.
pub const APPROVED: &[u8] = b"approved";

/// Pools of two blocks on dealt coins, numbered from pool on, until the signers answer an attempt that name picks.
/// name also sees the coins, of which a coalition reads the shares of its members. None after so many blocks.
pub fn release_by(
    w: &World,
    s: &mut [Signer],
    pool: &mut u64,
    blocks: usize,
    name: &dyn Fn(&Scored, &Dealt) -> Named,
) -> Result<Option<Shown>, Abort> {
    for _ in 0..blocks.div_ceil(2) {
        *pool += 1;
        let (n, (id, coins)) = (*pool, w.coins(*pool, 2));
        s.iter_mut().enumerate().for_each(|(place, x)| x.take_coins(coins.coins(id, &w.set, place)));
        w.pool(s, &id, 2, |_| n)?;
        for b in 0..2 {
            let draw = 2 * n + b as u64;
            let block = w.scored(s, &id, b, APPROVED, |_| draw, |_| draw)?;
            if let Some((k, pick, request)) = name(&block, &coins) {
                let (proofs, responses) = plain::release(s, &request)?;
                return Ok(Some(shown(w, &block, k, &pick, &proofs, &responses)));
            }
        }
    }
    Ok(None)
}

/// The same under an honest coordinator, which names the first attempt in the window.
pub fn release(w: &World, s: &mut [Signer], pool: &mut u64) -> Result<Shown, Abort> {
    Ok(release_by(w, s, pool, 40, &|block, _| w.first_call(block))?.expect("an attempt passes"))
}

/// What the messages of a released attempt show.
pub fn shown(w: &World, b: &Scored, k: usize, pick: &Pick, proofs: &[Vec<u8>], z: &[Vec<u8>]) -> Shown {
    let cells = |place: usize| {
        let pad: [u8; 32] = b.pads[place][..].try_into().expect("32 bytes");
        let own = &w.set[place..place + 1];
        session::open_sums(&w.group, &b.id, own, b.b, &b.commits[place][64..], &[pad])
            .expect("cells")
            .swap_remove(k)
    };
    let sig = plain::combine(&w.group, pick, z);
    Shown {
        c: pick.c,
        content: proofs[0][..64].to_vec(),
        number: b.b * w.group.per_block() + k,
        z: z.iter().map(|r| plain::unpack(r)).collect(),
        cells: (0..w.set.len()).map(cells).collect(),
        signed: sig.is_some_and(|sig| harness::stock::verifies(&w.group.public().pk, b"", &b.message, &sig)),
    }
}

impl Shown {
    /// The sum of the responses at these places, less the masks under each pair key that known gives for two parties.
    pub fn bare(
        &self,
        set: &[usize],
        places: &[usize],
        known: &dyn Fn(usize, usize) -> Option<[u8; 32]>,
    ) -> Vec<Poly> {
        let mut sum = vec![[0u32; 256]; self.z[0].len() / 256];
        for &place in places {
            let me = set[place];
            sum.as_flattened_mut().iter_mut().zip(&self.z[place]).for_each(|(s, &z)| *s = ring::add(*s, z));
            for &other in set.iter().filter(|&&o| o != me) {
                let Some(pair) = known(me, other) else { continue };
                let number = (self.number as u64).to_le_bytes();
                let mut d = Draw::new("glaze/mask", &[&pair, &self.content, &number]);
                for s in sum.as_flattened_mut() {
                    let mut bytes = [0u8; 16];
                    d.fill(&mut bytes[..10]);
                    let r = (u128::from_le_bytes(bytes) % Q as u128) as u32;
                    *s = if other > me { ring::sub(*s, r) } else { ring::add(*s, r) };
                }
            }
        }
        sum
    }

    /// The sum of the images of the nonces at these places, up to the rounding of the cells.
    pub fn images(&self, g: &Group, places: &[usize]) -> Vec<Poly> {
        let cell = g.derived().cell;
        let at =
            |r: usize, i: usize| places.iter().map(move |&p| self.cells[p][r][i] as i64 * cell + cell / 2);
        (0..g.row().format.k())
            .map(|r| std::array::from_fn(|i| ring::reduce_signed(at(r, i).sum())))
            .collect()
    }

    /// z less c x / scale.
    pub fn less(&self, z: &[Poly], x: &[Int], scale: i64) -> Vec<Poly> {
        let by = inverse_q(scale as u32);
        let one = |(z, x): (&Poly, &Int)| {
            let cx = fips::reduce(&mul_sparse(&self.c, x));
            std::array::from_fn(|i| ring::sub(z[i], ring::mul(cx[i], by)))
        };
        z.iter().zip(x).map(one).collect()
    }

    /// For a response z = y_1 + (a / k) c s_1 on nonces y with these images, and the image t of s: k z and
    /// k (images - A z) + a c t, centred. They equal k (y - rounding) + a c s over the integers while this is below q / 2.
    pub fn lifted(&self, p: &Public, z: &[Poly], images: &[Poly], (a, k): (i64, i64), t: &[Poly]) -> Ints {
        let mut az = vec![[0; 256]; images.len()];
        p.a.times(z, &mut az);
        let (ac, k) = (fips::reduce(&self.c.map(|x| a * x)), k as u32);
        let first = z.iter().map(|z| z.map(|x| ring::mul(x, k)));
        let second = (0..images.len()).map(|r| {
            let ct = ring::multiply(&ac, &t[r]);
            std::array::from_fn(|i| ring::add(ring::mul(ring::sub(images[r][i], az[r][i]), k), ct[i]))
        });
        first.chain(second).map(|x: Poly| x.map(|v| ring::centre(v) as i64)).collect()
    }

    /// s modulo k, from the same.
    pub fn residues(&self, p: &Public, z: &[Poly], images: &[Poly], part: (i64, i64), t: &[Poly]) -> Ints {
        let by = inverse_mod(&self.c.map(|x| part.0 * x), part.1);
        self.lifted(p, z, images, part, t).iter().map(|v| times_mod(v, &by, part.1)).collect()
    }
}

/// The inverse of x modulo q.
pub fn inverse_q(x: u32) -> u32 {
    (0..23).rev().fold(1, |r, bit| {
        let square = ring::mul(r, r);
        if (ring::Q - 2) >> bit & 1 == 1 { ring::mul(square, x) } else { square }
    })
}

/// a b in the ring modulo m.
pub fn times_mod(a: &Int, b: &Int, m: i64) -> Int {
    mul_ints(&a.map(|x| x.rem_euclid(m)), b).map(|x| x.rem_euclid(m.into()) as i64)
}

/// The solution of a square system modulo a prime, for several right sides, which stand after the square part of each
/// row. None if the matrix is singular.
fn eliminate(mut rows: Vec<Vec<u64>>, p: u64) -> Option<Vec<Vec<u64>>> {
    let n = rows.len();
    let power =
        |x: u64| (0..64).rev().fold(1, |r, bit| r * r % p * if (p - 2) >> bit & 1 == 1 { x } else { 1 } % p);
    for c in 0..n {
        let at = (c..n).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, at);
        let by = power(rows[c][c]);
        let pivot: Vec<u64> = rows[c].iter().map(|x| x * by % p).collect();
        for row in rows.iter_mut() {
            let f = p - row[c];
            row.iter_mut().zip(&pivot).skip(c).for_each(|(x, y)| *x = (*x + f * y) % p);
        }
        rows[c] = pivot;
    }
    Some(rows.into_iter().map(|r| r[n..].to_vec()).collect())
}

/// The inverse of c in the ring modulo m, for m with prime factors 2, 3 and 5, each at most twice.
pub fn inverse_mod(c: &Int, m: i64) -> Int {
    let primes: Vec<i64> = [2, 3, 5].into_iter().filter(|p| m % p == 0).collect();
    let radical: i64 = primes.iter().product();
    let mut u = [0; 256];
    for p in primes {
        let entry = |i: usize, j: usize| if j <= i { c[i - j] } else { -c[256 + i - j] };
        let row = |i| (0..256).map(|j| entry(i, j).rem_euclid(p) as u64).chain([u64::from(i == 0)]).collect();
        let x = eliminate((0..256).map(row).collect(), p as u64).expect("a unit");
        let one = (0..radical)
            .find(|v| v % p == 1 && v % (radical / p) == 0)
            .expect("a unit of the remainder theorem");
        (0..256).for_each(|i| u[i] += one * x[i][0] as i64);
    }
    // One step of Newton squares the error, which is a multiple of the radical.
    let mut rest = times_mod(c, &u, m).map(|x| -x);
    rest[0] += 2;
    times_mod(&rest, &u, m)
}

/// The values of least size with these residues modulo 3, 4 and 5.
pub fn modulo_sixty(three: &[Int], four: &[Int], five: &[Int]) -> Ints {
    let one =
        |j: usize, i: usize| (40 * three[j][i] + 45 * four[j][i] + 36 * five[j][i] + 30).rem_euclid(60) - 30;
    (0..three.len()).map(|j| std::array::from_fn(|i| one(j, i))).collect()
}

/// t, less the image of what is known.
pub fn image_left(p: &Public, known: &[Int]) -> Vec<Poly> {
    let image = p.image(known);
    let t = |r: usize, i: usize| ring::reduce_signed(((p.t1[r][i] as i64) << 13) + p.t0[r][i]);
    (0..image.len()).map(|r| std::array::from_fn(|i| ring::sub(t(r, i), image[r][i]))).collect()
}

/// The first part s_1 with A s_1 + s_2 = t on the first five rows, centred.
pub fn first_part(p: &Public, t: &[Poly], second: &[Int]) -> Ints {
    let mut left: Vec<Poly> =
        t.iter().zip(second).map(|(t, s)| crate::algebra::minus(t, &fips::reduce(s))).collect();
    left.iter_mut().for_each(ring::ntt);
    let mut out = [[0u32; 256]; 5];
    for i in 0..256 {
        let row = |r: usize| (0..5).map(|j| p.a.rows[r][j][i] as u64).chain([left[r][i] as u64]).collect();
        let x = eliminate((0..5).map(row).collect(), Q as u64).expect("five independent rows");
        (0..5).for_each(|j| out[j][i] = x[j][0] as u32);
    }
    out.iter_mut().for_each(ring::intt);
    out.iter().map(|x| x.map(|v| ring::centre(v) as i64)).collect()
}

/// a + by b.
pub fn plus(a: &[Int], by: i64, b: &[Int]) -> Ints {
    a.iter().zip(b).map(|(a, b)| std::array::from_fn(|i| a[i] + by * b[i])).collect()
}

/// The count of places at which two vectors agree modulo m.
pub fn agree(a: &[Int], b: &[Int], m: i64) -> usize {
    a.as_flattened().iter().zip(b.as_flattened()).filter(|(x, y)| (*x - *y) % m == 0).count()
}

/// Reports a play, whose outcome on the crates as built stands in tests/loads.out.
pub fn stored(play: &str, outcome: &str) {
    let mut lines = include_str!("../tests/loads.out").lines();
    let line = lines.find_map(|l| l.strip_prefix(play)?.strip_prefix(": "));
    crate::report(play, outcome, line.unwrap_or("a line of tests/loads.out"));
}

/// The words for a verdict of forges.
pub fn verdict(pk: &[u8], s1: &[Int]) -> &'static str {
    if crate::forges(pk, s1) { "a forgery" } else { "no forgery" }
}

/// A key as a party with no list loads it, from values that may have changed.
pub fn loaded(
    g: &Group,
    k: &Key,
    share: &[Int],
    rest: &[Int],
    kappa: &Int,
    scale: i64,
) -> Result<Key, key::KeyCheck> {
    let (rest, half) = (key::Rest { x: rest.to_vec(), scale }, std::array::from_fn(|t| kappa[t]));
    let tested = key::from_dealer(
        g.row(),
        g.derived(),
        rest,
        &half,
        k.tested.variances,
        k.tested.bound,
        list::VERSION,
    )?;
    let (pairs, set) = (k.pairs.clone(), k.set.clone());
    Ok(Key { id: k.id, share: share.to_vec(), scale, tested, pairs, set, group: k.group, list: None })
}

/// The members of a set.
pub fn members(set: u32) -> Vec<usize> {
    (0..32).filter(|i| set >> i & 1 == 1).collect()
}

/// All subsets of this size.
fn subsets(of: u32, size: usize) -> Vec<u32> {
    (0..=of).filter(|s| s & !of == 0 && s.count_ones() as usize == size).collect()
}

fn side_by_side<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let part = &|from| (from..count).step_by(6).map(|x| (x, work(x))).collect::<Vec<_>>();
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let runs: Vec<_> = (0..6).map(|from| scope.spawn(move || part(from))).collect();
        runs.into_iter().flat_map(|run| run.join().expect("a thread ends")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// A key at T of N from the big deal, with all sets of T parties listed, and secret pair keys.
pub struct Deal {
    /// The row of Table 1.
    pub row: Row,
    /// The list of a centred row and of the plain row with the numbers of Table 1.
    pub list: List,
    parts: ([u8; 32], Ints, Ints),
    held: HashMap<(usize, u32), (Ints, Ints)>,
    /// The pair keys, with the own keys.
    pub pairs: Vec<Vec<[u8; 32]>>,
}

impl Deal {
    /// The first deal whose rests pass the key check in all sets, at both rows of the list.
    pub fn new(rows: [u8; 2], seeds: Seeds) -> Deal {
        (0..8).find_map(|attempt| Deal::once(rows, seeds, attempt)).expect("a key passes its check")
    }

    fn once(rows: [u8; 2], seeds: Seeds, attempt: u64) -> Option<Deal> {
        let listed = rows.map(|x| list::row(x).expect("a row"));
        let row = params::row(listed[1].t, listed[1].n).expect("a row");
        let list = List::new(&listed[0], &rows, &[]).expect("a list");
        let (spec, mut seed) = (honest::spec(&row).expect("a budget"), [0; 64]);
        list.seed(&seeds.get("deal", 0, attempt), &mut seed);
        let all = subsets((1 << row.n) - 1, row.t);
        let parties = side_by_side(row.n, |i| {
            let own = all.iter().filter(|&s| s >> i & 1 == 1);
            let asked: Vec<(u16, u64)> = own.map(|&s| (i as u16 + 1, s as u64)).collect();
            let dealt = big::deal(&spec, &seed, &asked).expect("a deal");
            let passes = |x: &Ints, scale, r: &Row| {
                key::design(r, &params::derive(r), &key::Rest { x: x.clone(), scale }).is_ok()
            };
            dealt.rests.iter().all(|x| listed.iter().all(|r| passes(&x.3, x.4, r))).then_some(dealt)
        });
        let parties: Vec<big::Dealt> = parties.into_iter().collect::<Option<_>>()?;
        let parts = (parties[0].rho, parties[0].t1.clone(), parties[0].t0.clone());
        let rests = parties.into_iter().flat_map(|d| d.rests);
        let held = rests.map(|(i, s, share, rest, _)| ((i as usize - 1, s as u32), (share, rest))).collect();
        let pair = |i: usize, j: usize| seeds.get("pair", i.min(j), i.max(j) as u64);
        let pairs = (0..row.n).map(|i| (0..row.n).map(|j| pair(i, j)).collect()).collect();
        Some(Deal { row, list, parts, held, pairs })
    }

    /// The public key, with t0.
    pub fn public(&self) -> Public {
        Public::from_parts(self.row.format, self.parts.0, &self.parts.1, &self.parts.2)
    }

    /// The scaled share of a party for a set.
    pub fn share(&self, party: usize, set: u32) -> &Ints {
        &self.held[&(party, set)].0
    }

    fn members(&self, set: u32) -> Vec<Member> {
        let member = |id: usize| {
            let (share, rest) = self.held[&(id, set)].clone();
            Member { id, share, rest, scale: list::scale(&self.row), pairs: self.pairs[id].clone() }
        };
        members(set).into_iter().map(member).collect()
    }

    /// The group and the stored keys of a set, for a key with no list.
    pub fn plain(&self, set: u32) -> (Arc<Group>, Vec<Key>) {
        let proof = glaze_proof::Params::level192();
        dealer::assemble(self.row, proof, self.public(), None, self.members(set)).expect("a set that passed")
    }

    /// The group at the plain row of the list, and the entries of a set.
    pub fn listed(&self, set: u32) -> (Arc<Group>, Vec<Entry>) {
        let (number, proof) = (self.list.rows()[1], glaze_proof::Params::level192());
        let entries = dealer::entries(&self.list, number, &self.public(), None, &self.members(set));
        let group = dealer::group_listed(number, proof, self.public(), None, None);
        (group.expect("a plain row"), entries.expect("a set that passed"))
    }
}

/// The pieces that a coalition holds, by their sets of holders.
pub struct Pieces {
    row: Row,
    by_holders: HashMap<u32, Ints>,
}

impl Pieces {
    /// Solves for them from the shares of the coalition's members. A party has as many shares as pieces: the share for
    /// the set that leaves out V weighs the piece of the holders G by D / (m - |G meet V|).
    pub fn solve(row: Row, corrupt: u32, share: &(dyn Fn(usize, u32) -> Ints + Sync)) -> Pieces {
        let (m, scale, everyone) = (row.n - row.t + 1, list::scale(&row), (1u32 << row.n) - 1);
        let base = subsets(everyone >> 1, m - 1);
        let weight = |v: u32, g: u32| (scale / (m as i64 - (v & g).count_ones() as i64)) as u64;
        let line = |v: &u32| {
            base.iter().map(|&g| weight(*v, g)).chain(base.iter().map(|g| u64::from(g == v))).collect()
        };
        let inverse = eliminate(base.iter().map(line).collect(), Q as u64).expect("a regular matrix");
        let coalition = members(corrupt);
        let solved = side_by_side(coalition.len(), |x| {
            let i = coalition[x];
            let skip = |v: u32| v & ((1 << i) - 1) | (v >> i) << (i + 1);
            let reduced =
                |v: &u32| share(i, everyone ^ skip(*v)).iter().map(fips::reduce).collect::<Vec<_>>();
            let shares: Vec<Vec<Poly>> = base.iter().map(reduced).collect();
            let new = (0..base.len()).filter(|&g| skip(base[g]) & corrupt & ((1 << i) - 1) == 0);
            let piece = |g: usize| {
                let mut sum = vec![[0u64; 256]; shares[0].len()];
                for (by, share) in inverse[g].iter().zip(&shares) {
                    sum.as_flattened_mut()
                        .iter_mut()
                        .zip(share.as_flattened())
                        .for_each(|(s, &v)| *s += by * v as u64);
                }
                let value =
                    sum.iter().map(|p| p.map(|s| ring::centre(ring::reduce(s % Q as u64)) as i64)).collect();
                (skip(base[g]) | 1 << i, value)
            };
            new.map(piece).collect::<Vec<_>>()
        });
        Pieces { row, by_holders: solved.into_iter().flatten().collect() }
    }

    /// The sum of all pieces that the coalition holds.
    pub fn sum(&self) -> Ints {
        let zero = vec![[0; 256]; self.row.format.l() + self.row.format.k()];
        self.by_holders.values().fold(zero, |sum, x| plus(&sum, 1, x))
    }

    /// The part of the scaled share of a party for a set that these pieces give.
    pub fn part(&self, party: usize, set: u32) -> Ints {
        let (zero, scale) =
            (vec![[0; 256]; self.row.format.l() + self.row.format.k()], list::scale(&self.row));
        let own = self.by_holders.iter().filter(|(g, _)| *g >> party & 1 == 1);
        own.fold(zero, |sum, (g, x)| plus(&sum, scale / (g & set).count_ones() as i64, x))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverses_are_inverses() {
        let (_, c) = fips::challenge(params::Format::MlDsa65, &[1; 64], &[[0; 256]; 6]);
        for m in [2, 3, 4, 5, 6, 15, 60] {
            let one = times_mod(&c, &inverse_mod(&c, m), m);
            assert!(one[0] == 1 && one[1..].iter().all(|&x| x == 0));
        }
        assert_eq!(ring::mul(60, inverse_q(60)), 1);
    }

    #[test]
    fn a_coalition_solves_for_all_pieces_but_one() {
        let deal = Deal::new([1, 101], Seeds::Fixed("attacks-glaze/loads"));
        let pieces = Pieces::solve(deal.row, 0b1111, &|i, s| deal.share(i, s).clone());
        assert_eq!(pieces.by_holders.len(), 34);
        assert!(pieces.part(2, 0b1100111) == *deal.share(2, 0b1100111));
        let hidden = plus(deal.share(5, 0b101111), -1, &pieces.part(5, 0b101111));
        let hidden: Ints = hidden.iter().map(|p| p.map(|x| x / 6)).collect();
        let t = image_left(&deal.public(), &pieces.sum());
        assert!(
            deal.public().image(&hidden) == t && first_part(&deal.public(), &t, &hidden[5..]) == hidden[..5]
        );
    }
}

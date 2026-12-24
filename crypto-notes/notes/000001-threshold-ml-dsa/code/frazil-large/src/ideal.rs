//! A trusted party in place of batches and of key generation, for tests. It draws from the alias tables of a batch.
use crate::dealer::{correlation, dealt, loaded, share};
use crate::items::{Items, Kits, Made, Nonces, Order, Seat};
use crate::key::{GROUP_BYTES, Group, Share, Vectors};
use crate::profile::{AHEAD, BOTH, CELLS, PLACES, Profile, WHOLE};
use frazil::profile::Row;
use frazil::tables::{self, Table};
use large_engine::base::{Base, Bit, Planes, Q, Small, Wide};
use large_engine::hash::{self, Digest};
use large_engine::keys::Keys;
use large_engine::points;
use mldsa::Stream;

/// What a batch holds in the clear.
#[derive(Default)]
pub struct Clear {
    /// x of each attempt, 2,816 values.
    pub x: Vec<Vec<i64>>,
    /// u of each attempt.
    pub u: Vec<Vec<i64>>,
    /// mu of each attempt.
    pub mu: Vec<Vec<u32>>,
    /// rho and the verdict bits of each kit.
    pub kits: Vec<(u64, Vec<u8>)>,
}

/// Shares on any profile, and the key in the clear.
pub fn keys(p: &Profile, keys: &[Keys], seed: &[u8; 64]) -> (Vec<Share>, Vec<i64>) {
    let tries = (0u8..).map(|i| dealt(p, &keys[0].name(), &hash::digest("frazil-large/lab", &[seed, &[i]])));
    let (strings, key) = tries.flatten().next().unwrap();
    let row = [&[5, 7, 2, 0, 1], &strings[0][5..GROUP_BYTES]].concat();
    let group = Group { profile: *p, ..Group::decode(&row).unwrap() };
    let take = |(b, k): (&zeroize::Zeroizing<Vec<u8>>, &Keys)| {
        Share::new(
            group.clone(),
            k,
            Vectors::take(p, &b[GROUP_BYTES + 1..b.len() - 64]).unwrap(),
            &[k.me() as u8; 32],
        )
    };
    (strings.iter().zip(keys).map(take).collect(), key.to_vec())
}

/// Puts selectors times wires with equal slots in the place of the turns, and gives the points of these wires.
pub fn unturn(shares: &mut [Share], key: &[i64]) -> Vec<Planes<Q>> {
    let p = shares[0].group.profile;
    let (mut slots, turns) = (Planes::<Q>::new(p.terms.slots, 1280), p.turns());
    (0..slots.data.len()).for_each(|i| slots.data[i] = mldsa::ring::from_signed(key[i % 1280] as i32));
    let equal = share(&p, &slots, &mut hash::oracle("frazil-large/lab", &[]));
    let at: Vec<_> = (0..p.terms.slots).map(|s| p.terms.slot::<Q>(s)).collect();
    for (j, x) in shares.iter_mut().enumerate() {
        let by = points::lagrange::<Q>(&at, &[p.terms.point::<Q>(j)]);
        x.vectors.turns.data.fill(0);
        for (lane, s) in (0..1280 * turns).map(|k| (k / turns, k % turns)) {
            let (turn, i) = (lane / p.bundles(), turns * (lane % p.bundles()) + s);
            let (sign, from) = if i % 256 < turn { (Q::neg(1), i + 256 - turn) } else { (1, i - turn) };
            Q::put(
                &mut x.vectors.turns.data,
                lane,
                Q::mul(Q::mul(by[s][0], sign), equal[j].data[from] as u64),
            );
        }
    }
    equal
}

/// Eight bytes of a stream.
pub fn word(s: &mut Stream) -> u64 {
    let mut b = [0; 8];
    s.squeeze(&mut b);
    u64::from_le_bytes(b)
}

/// A value of an alias table.
fn pick(table: &Table, s: &mut Stream) -> u64 {
    let (cell, fair) = (word(s) % table.cells.len() as u64, word(s) >> (64 - table.bits));
    let (threshold, alias) = table.cells[cell as usize];
    if fair < threshold { cell } else { alias as u64 }
}

/// A nonce.
pub fn nonce(s: &mut Stream) -> Vec<i64> {
    let cells = tables::constants(Row::Three).cells;
    let sizes: Vec<_> = (0..BOTH).map(|i| pick(&cells[(i >= PLACES[0]) as usize], s) as i64).collect();
    sizes.iter().map(|x| if word(s) & 1 == 0 { *x } else { -x }).collect()
}

/// rho and the verdict bits of a kit. U and the first bit of E_lo are 21 fair bits, and the digits follow them.
pub fn kit(s: &mut Stream) -> (u64, Vec<u8>) {
    let (k, o, mut low, mut at) = (tables::constants(Row::Three), word(s), word(s) >> 43, 21);
    for digit in &k.digits {
        low |= pick(digit, s) << at;
        at += digit.index();
    }
    let high = (pick(&k.top, s) as usize).min(CELLS - 1 - AHEAD);
    (o.wrapping_sub(low << 22), verdicts((o >> 57) as usize, high))
}

/// u for a nonce and a key.
pub fn star(x: &[i64], s: &[i64]) -> Vec<i64> {
    let mut u = vec![0; 256];
    for (at, i) in (0..BOTH).flat_map(|at| (0..256).map(move |i| (at, i))) {
        let (b, twice) = (at % 256, 1 + (at >= PLACES[0]) as i64);
        u[i] += twice * s[at] * x[at - b + (b + i) % 256] * if b + i < 256 { 1 } else { -1 };
    }
    u
}

/// T'(c).
pub fn number(c: &[i64], cc: &[i64], u: &[i64], s: &[i64]) -> u64 {
    let (gamma, twice) = (correlation(s), |i: usize| if i == 0 { cc[0] } else { 2 * cc[i] });
    let first = ((0..256).map(|k| c[k] * u[k]).sum::<i64>() as u64) << 47;
    let second = (0..128).map(|i| twice(i) * gamma[i]).sum::<i64>() as u64;
    first.wrapping_add(second.wrapping_mul(crate::profile::FACTOR))
}

/// The verdict bits for a cell and E_hi.
pub fn verdicts(cell: usize, high: usize) -> Vec<u8> {
    let back = CELLS - 1 - AHEAD;
    (0..CELLS).map(|j| ((cell + CELLS - j + back) % CELLS + high >= back) as u8).collect()
}

/// Adds in(value) for a lane to a wire in a slot.
pub fn put<B: Base>(slots: &mut Planes<B>, slot: usize, lane: usize, wire: usize, value: u64) {
    let by = points::lane_in::<B>(lane);
    (0..8).for_each(|c| B::put(slots.plane_mut(8 * slot + c), wire, B::mul(by[c], value)));
}

fn drawn<B: Base>(planes: usize, count: usize, s: &mut Stream) -> Planes<B> {
    let mut out = Planes::new(planes, count);
    (0..planes).for_each(|c| B::draw(s, out.plane_mut(c), count, B::RING.bits()));
    out
}

/// What each holder has at the pass of a batch under the key s.
pub fn batch(p: &Profile, s: &[i64], order: Order, digest: &Digest) -> (Vec<Made>, Clear) {
    let (r, sets, values) = (&mut hash::oracle("frazil-large/lab", &[digest]), order.sets(p), p.values());
    let (mut clear, made) = (Clear::default(), |items| Made {
        order,
        seat: Seat { profile: *p, load: [0; 64] },
        digest: *digest,
        items,
    });
    if order.loads() {
        let (equal, turned) = loaded(p, s);
        let all = share(p, &equal, r).into_iter().zip(share(p, &turned, r));
        return (all.map(|(x, y)| made(Items::Load(x, y))).collect(), clear);
    }
    if order.kits {
        let (mut rho, mut bits) =
            (Planes::new(8, p.terms.slots * sets), Planes::new(8, values * sets * CELLS));
        let mut cover = drawn::<Wide>(8, order.count, r);
        let one = crate::view::readers()[4];
        let fix = points::mul::<Wide>(&one, &points::constant(Wide::inverse(crate::view::trace(&one))));
        for y in 0..order.count {
            let (v, set, (mask, b)) = (y % values, y / values, kit(r));
            put::<Wide>(&mut rho, 0, v % 4, v / 4 * sets + set, mask);
            (0..CELLS).for_each(|j| Bit::put(bits.plane_mut(0), CELLS * (sets * v + set) + j, b[j] as u64));
            let off = crate::view::trace(&core::array::from_fn(|c| cover.plane(c)[y])).wrapping_neg();
            (0..8).for_each(|c| Wide::put(cover.plane_mut(c), y, Wide::mul(fix[c], off)));
            clear.kits.push((mask, b));
        }
        let all = share(p, &rho, r).into_iter().zip(share(p, &cover, r)).zip(share::<Bit>(p, &bits, r));
        return (
            all.map(|((rho, cover), bits)| made(Items::Kits(Kits { rho, cover, bits }))).collect(),
            clear,
        );
    }
    let (mut x, mut u) = (Planes::new(8 * p.terms.slots, sets * BOTH), Planes::new(8, values * sets * 64));
    let mut mu = drawn::<Q>(p.terms.slots, order.count * p.bundles(), r);
    (p.turns()..p.terms.slots).for_each(|c| mu.plane_mut(c).fill(0));
    for a in 0..order.count {
        let (v, set, nonce) = (a % values, a / values, nonce(r));
        let (number, twice) = (star(&nonce, s), |i: usize| nonce[i] << (i >= PLACES[0]) as usize);
        (0..BOTH).for_each(|i| put::<Small>(&mut x, v / 4, v % 4, BOTH * set + i, twice(i) as u64));
        (0..256)
            .for_each(|k| put::<Small>(&mut u, 0, k % 4, 64 * (sets * v + set) + k / 4, number[k] as u64));
        clear.mu.push((0..1280).map(|i| mu.plane(i % p.turns())[p.bundles() * a + i / p.turns()]).collect());
        clear.x.push(nonce);
        clear.u.push(number);
    }
    let whole = drawn::<Bit>(8, order.count * (p.t + 1) * WHOLE, r);
    let all = share(p, &x, r).into_iter().zip(share(p, &u, r)).zip(share(p, &mu, r)).zip(share(p, &whole, r));
    (
        all.map(|(((x, u), mu), whole)| made(Items::Nonces(Nonces { fold: 1, x, u, mu, whole }))).collect(),
        clear,
    )
}

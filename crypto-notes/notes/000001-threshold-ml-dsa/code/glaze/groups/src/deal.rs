//! A trusted dealer, who is none of the parties. It draws all seeds, parts, shares and keys under one key.
use crate::class::Class;
use crate::copies::Seeds;
use crate::copies::Source;
use crate::rests;
use crate::rests::Table;
use crate::sets;
use crate::shamir;
use crate::store::Body;
use crate::store::Record;
use crate::store::Store;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::ring::Int;
use glaze_joined::keys::blank;
use glaze_joined::rows::RESPONSE_PRIME;
use glaze_joined::wire::prime;
use zeroize::Zeroizing;

/// A deal before its check. The dealer runs Table::check on all jobs of all parties, hands out the stores
/// only if all pass, and after a failure, which refused memory is not, deals again on fresh bytes.
pub struct Deal {
    source: Source,
    record: Record,
    bodies: Vec<Body>,
}

/// The secret of a kind and a set under the dealer's key.
fn secret(key: &[u8; 64], kind: u8, set: u32, out: &mut [u8]) {
    Draw::new("glaze-groups/deal-draw", &[key, &[kind], &set.to_le_bytes()]).fill(out);
}

/// Whether the shares of the first T parties, interpolated, give the first part of the key at 0 and each other share at
/// its point, and those of the first T - 1 give no polynomial of it. No polynomial of a share is zero. It finds faults of the build, and the verdict is opened.
fn adds_up(class: &Class, bodies: &[Body], key: &[Int]) -> bool {
    let (t, mut off) = (class.t(), 0u32);
    let (set, mut weights) = (sets::members(sets::all(t)), Vec::with_capacity(t));
    for x in 0..t - 1 {
        weights.push(shamir::weight(&set[..t - 1], x, 0));
    }
    for at in t..class.n() + 1 {
        let point = if at == class.n() { 0 } else { at as i64 + 1 };
        let mut sum = Zeroizing::new(vec![[0i64; 256]; class.l()]);
        for x in 0..t {
            let term = Zeroizing::new(shamir::scaled(
                &bodies[set[x]].share,
                shamir::weight(&set, set[x], point),
                class.l(),
            ));
            for j in 0..class.l() {
                for c in 0..256 {
                    sum[j][c] = sum[j][c].wrapping_add(term[j][c]);
                }
            }
        }
        for j in 0..class.l() {
            for c in 0..256 {
                let want = if point == 0 { key[j][c] } else { bodies[at].share[j][c] as i64 };
                off |= prime::reduce_signed(sum[j][c].wrapping_sub(want));
            }
        }
    }
    // A polynomial of too low a degree lets T - 1 shares give a polynomial of the key.
    let mut low = false;
    for j in 0..class.l() {
        let mut differ = 0u32;
        for c in 0..256 {
            let mut sum = key[j][c].wrapping_neg();
            for x in 0..t - 1 {
                sum = sum.wrapping_add(prime::mul(bodies[x].share[j][c], weights[x]) as i64);
            }
            differ |= prime::reduce_signed(sum);
        }
        low |= differ == 0;
        for x in 0..bodies.len() {
            let mut any = 0;
            for c in 0..256 {
                any |= bodies[x].share[j][c];
            }
            low |= any == 0;
        }
    }
    ct::open(off == 0) && !ct::open(low)
}

/// The keys and seeds of party i, with no share yet. It adds the part of i to sum. None if a draw fails.
fn body(source: &Source, key: &[u8; 64], i: usize, sum: &mut [Int]) -> Option<Body> {
    let (class, n) = (source.class(), source.class().n());
    let groups = sets::holders(n, class.h(), i);
    let seeds = Seeds { own: Box::new([0; 32]), shared: vec![[0; 32]; groups.len()] };
    let (pairs, share) = (vec![[0; 32]; n], vec![[0; 256]; class.l()]);
    let mut b = Body { pairs, seeds, share, drawn: Box::new([0; 64]) };
    secret(key, 1, 1 << i, &mut b.seeds.own[..]);
    for x in 0..groups.len() {
        secret(key, 1, groups[x], &mut b.seeds.shared[x]);
    }
    for j in 0..n {
        if j != i {
            secret(key, 2, 1 << i | 1 << j, &mut b.pairs[j]);
        }
    }
    let mut noise = Zeroizing::new([0u8; 64]);
    secret(key, 3, 1 << i, &mut noise[..]);
    let part = source.part(i, &b.seeds, &noise)?;
    for j in 0..sum.len() {
        for c in 0..256 {
            let value = sum[j][c].wrapping_add(part[j][c]);
            sum[j][c] = value;
        }
    }
    Some(b)
}

/// Writes the next coefficient of the polynomial: uniform residues, or the first part of the key if it is the last.
fn coefficient(d: &mut Draw, key: &[Int], last: bool, next: &mut [[u32; 256]]) {
    for j in 0..next.len() {
        for c in 0..256 {
            let value =
                if last { prime::reduce_signed(key[j][c]) } else { d.below(RESPONSE_PRIME as u64) as u32 };
            next[j][c] = value;
        }
    }
}

/// Moves the last body into a store. False if the store refuses it.
fn last(record: &Record, bodies: &mut Vec<Body>, out: &mut Vec<Store>) -> bool {
    let Some(body) = bodies.pop() else { return false };
    let Some(store) = Store::new(bodies.len(), record.clone(), body) else { return false };
    out.push(store);
    true
}

/// Writes the digest of the draws of party i. False if a draw fails.
fn stamp(source: &Source, i: usize, b: &mut Body) -> bool {
    match Table::new(source, i, &b.seeds) {
        Ok(table) => table.drawn(&mut b.drawn).is_ok(),
        Err(_) => false,
    }
}

impl Deal {
    /// From the name of the group's description and 64 fresh secret bytes, not all zero, which the caller erases. None
    /// if a draw or the test of the shares fails.
    pub fn new(class: &Class, did: &[u8; 64], fresh: &[u8; 64]) -> Option<Deal> {
        ct::wiped!(1 << 18, { Deal::draw(class, did, fresh, None) })
    }

    /// For tests: the same under a seed of the matrix that the caller names. No real key chooses it.
    #[cfg(feature = "lab")]
    pub fn under(class: &Class, did: &[u8; 64], fresh: &[u8; 64], rho: [u8; 32]) -> Option<Deal> {
        Deal::draw(class, did, fresh, Some(rho))
    }

    fn draw(class: &Class, did: &[u8; 64], fresh: &[u8; 64], chosen: Option<[u8; 32]>) -> Option<Deal> {
        if blank(fresh) {
            return None;
        }
        let (n, l, mut key) = (class.n(), class.l(), Zeroizing::new([0u8; 64]));
        Draw::new("glaze-groups/deal", &[did, &class.digest(), fresh]).fill(&mut key[..]);
        let mut names = [0u8; 160];
        secret(&key, 0, 0, &mut names);
        ct::open_slice(&names);
        let (mut sid, mut salt, mut rho) = ([0u8; 64], [0u8; 64], [0u8; 32]);
        sid.copy_from_slice(&names[..64]);
        salt.copy_from_slice(&names[64..128]);
        rho.copy_from_slice(&names[128..]);
        let source = Source::new(class, &sid, &salt);
        let (mut bodies, mut sum) = (Vec::with_capacity(n), Zeroizing::new(vec![[0i64; 256]; class.polys()]));
        let mut good = true;
        while bodies.len() < n && good {
            match body(&source, &key, bodies.len(), &mut sum) {
                Some(b) => bodies.push(b),
                None => good = false,
            }
        }
        if !good {
            return None;
        }
        // The coefficients of degree T - 1 down to 1 are uniform, and the last is the first part of the key.
        let mut d = Draw::new("glaze-groups/deal-shares", &[&key[..]]);
        let mut next = Zeroizing::new(vec![[0u32; 256]; l]);
        for left in 0..class.t() {
            coefficient(&mut d, &sum, left + 1 == class.t(), &mut next);
            for i in 0..n {
                shamir::step(&mut bodies[i].share, i, &next);
            }
        }
        if !adds_up(class, &bodies, &sum) {
            return None;
        }
        let public = Public::of_key(class.rows()[0].core.format, chosen.unwrap_or(rho), &sum);
        Some(Deal { record: Record::new(class, did, &sid, &salt, &public), source, bodies })
    }

    /// The record. It stays with the dealer until finish.
    pub fn record(&self) -> &Record {
        &self.record
    }

    /// The table of party i. A failure fails the deal.
    pub fn table(&self, i: usize) -> Result<Table<'_>, rests::Fail> {
        Table::new(&self.source, i, &self.bodies.get(i).ok_or(rests::Fail::Form)?.seeds)
    }

    /// The stores. It refuses, and drops the deal, unless the passes hold each rest of each party once.
    pub fn finish(self, passes: &[rests::Pass]) -> Option<Vec<Store>> {
        let mut held = true;
        for i in 0..self.bodies.len() {
            held = held && rests::covers(&self.source, i, &self.bodies[i].seeds, passes);
        }
        if held { self.stores() } else { None }
    }

    /// For tests: the stores with no check.
    #[cfg(feature = "lab")]
    pub fn unchecked(self) -> Option<Vec<Store>> {
        self.stores()
    }

    fn stores(self) -> Option<Vec<Store>> {
        ct::wiped!(1 << 15, {
            let Deal { source, record, mut bodies } = self;
            let (mut out, mut good) = (Vec::with_capacity(bodies.len()), true);
            for i in 0..bodies.len() {
                good = good && stamp(&source, i, &mut bodies[i]);
            }
            while good && !bodies.is_empty() {
                good = last(&record, &mut bodies, &mut out);
            }
            out.reverse();
            if good { Some(out) } else { None }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deal at 7 of 10, and the values of its shares at 0.
    fn dealt() -> (Class, Vec<Body>, Vec<Int>) {
        let class = Class::of(&glaze_joined::keys::List::new(&[148], &[]).unwrap()).unwrap();
        let bodies = Deal::new(&class, &[1; 64], &[2; 64]).unwrap().bodies;
        let at_zero = |j: usize, c: usize| -> i64 {
            let term =
                |x: usize| prime::mul(bodies[x].share[j][c], shamir::weight(&[0, 1, 2, 3, 4, 5, 6], x, 0));
            (0..7).map(|x| term(x) as i64).sum()
        };
        let key = (0..7).map(|j| core::array::from_fn(|c| at_zero(j, c))).collect();
        (class, bodies, key)
    }

    /// Whether that deal adds up after a change at each of these places (j, c).
    fn after(places: &[(usize, usize)], change: fn(&mut [Body], &mut [Int], usize, usize)) -> bool {
        let (class, mut bodies, mut key) = dealt();
        places.iter().for_each(|&(j, c)| change(&mut bodies, &mut key, j, c));
        adds_up(&class, &bodies, &key)
    }

    /// The share of party 8 is off by one.
    fn false_share(bodies: &mut [Body], _: &mut [Int], j: usize, c: usize) {
        bodies[8].share[j][c] = prime::reduce(bodies[8].share[j][c] as u64 + 1);
    }

    /// Each share is the key.
    fn no_degree(bodies: &mut [Body], key: &mut [Int], j: usize, c: usize) {
        bodies.iter_mut().for_each(|b| b.share[j][c] = prime::reduce_signed(key[j][c]));
    }

    /// The key and all shares move, so that the share of party 8 is zero.
    fn zero_share(bodies: &mut [Body], key: &mut [Int], j: usize, c: usize) {
        let by = bodies[8].share[j][c] as i64;
        bodies.iter_mut().for_each(|b| b.share[j][c] = prime::reduce_signed(b.share[j][c] as i64 - by));
        key[j][c] -= by;
    }

    /// The key and all shares repeat the place before.
    fn repeat(bodies: &mut [Body], key: &mut [Int], j: usize, c: usize) {
        bodies.iter_mut().for_each(|b| b.share[j][c] = b.share[j][c - 1]);
        key[j][c] = key[j][c - 1];
    }

    #[test]
    fn two_equal_faults_do_not_cancel() {
        let two_polynomials = Vec::from_iter((0..256).flat_map(|c| [(1, c), (5, c)]));
        assert!(!after(&[(1, 3), (5, 4)], false_share));
        assert!(!after(&two_polynomials, no_degree));
        assert!(!after(&two_polynomials, zero_share));
    }

    // A true deal meets the key or zero at one place by chance, so only a whole polynomial counts as low or as zero.
    #[test]
    fn all_places_of_a_polynomial_decide_on_its_degree_and_on_a_zero_share() {
        for c in [0, 100, 255] {
            assert!(after(&[(3, c)], no_degree) && after(&[(3, c)], zero_share), "place {c}");
        }
        assert!(after(&Vec::from_iter((0..128).map(|c| (3, 2 * c + 1))), repeat));
    }

    #[test]
    fn a_share_off_the_polynomial_or_another_key_does_not_add_up() {
        let (class, mut bodies, mut key) = dealt();
        assert!(adds_up(&class, &bodies, &key));
        for i in [0, 7, 9] {
            bodies[i].share[6][255] ^= 1;
            assert!(!adds_up(&class, &bodies, &key));
            bodies[i].share[6][255] ^= 1;
        }
        let kept = bodies.iter().map(|b| b.share[3]).collect::<Vec<_>>();
        bodies.iter_mut().for_each(|b| b.share[3] = key[3].map(prime::reduce_signed));
        assert!(!adds_up(&class, &bodies, &key));
        bodies.iter_mut().zip(kept).for_each(|(b, x)| b.share[3] = x);
        // The polynomial f less its value at the point of party 8 has a true degree and a zero share.
        let (at, mut moved) = (bodies[8].share[2], key.clone());
        let less = |x: u32, c: usize| prime::reduce_signed(x as i64 - at[c] as i64);
        moved[2] = core::array::from_fn(|c| key[2][c] - at[c] as i64);
        bodies.iter_mut().for_each(|b| b.share[2] = core::array::from_fn(|c| less(b.share[2][c], c)));
        assert!(!adds_up(&class, &bodies, &moved));
        bodies.iter_mut().for_each(|b| b.share[2] = b.share[2].map(|x| prime::reduce(x as u64 + 1)));
        key[2] = moved[2].map(|x| x + 1);
        assert!(adds_up(&class, &bodies, &key));
        key[0][0] += 1;
        assert!(!adds_up(&class, &bodies, &key));
    }
}

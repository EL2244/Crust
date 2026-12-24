//! Rests in integers, as the weighted sums of copies, and the digest Drawn.
use crate::Digest;
use crate::groups::class::BITS;
use crate::groups::class::GRID;
use crate::groups::copies::Seeds;
use crate::groups::copies::Source;
use crate::groups::draw::hx;
use crate::groups::sets;
use crate::test::Long;
use crate::wipe::Wiped;
use mldsa::SignedPoly;

/// The shift that gives D times a rest, and the one that gives 2^10 D times it.
pub(crate) const WHOLE: u32 = BITS + GRID;
pub(crate) const FINE: u32 = WHOLE - 10;

/// Adds weight times x, for a public weight.
fn add(sum: &mut [Long], weight: i64, x: &[SignedPoly]) {
    for l in 0..sum.len() {
        for c in 0..256 {
            sum[l][c] = sum[l][c].wrapping_add(weight.wrapping_mul(i64::from(x[l][c])));
        }
    }
}

impl Source {
    /// Adds the copy x of the small set z to the sum of each signer set, under the weight for its signers in z.
    fn spread(&self, z: u32, x: &[SignedPoly], signers: &[u32], sums: &mut [Long]) {
        let (polys, size) = (x.len(), z.count_ones() as usize);
        for a in 0..signers.len() {
            let w = self.class.weights(signers[a].count_ones() as usize);
            let inside = (z & signers[a]).count_ones() as usize;
            add(&mut sums[polys * a..polys * (a + 1)], w[size - 1][inside - 1], x);
        }
    }
    /// Adds the copies of all sets of this size, at most g_0, that hold i.
    fn add_small(&self, i: usize, seeds: &Seeds, size: usize, signers: &[u32], sums: &mut [Long]) -> bool {
        let more = sets::subsets(sets::all(self.class.n()) ^ (1 << i), size - 1);
        let (mut x, mut good) = (Wiped::new(vec![[0; 256]; self.class.polys()]), true);
        for a in 0..more.len() {
            let z = more[a] | (1 << i);
            good &= self.copy(i, seeds, z, z, &mut x.0);
            self.spread(z, &x.0, signers, sums);
        }
        good
    }
    /// Adds the copies of the large set z on its windows that hold i, for a set of T signers of which z holds i alone.
    fn add_windows(&self, i: usize, seeds: &Seeds, z: u32, sum: &mut [Long]) -> bool {
        let (list, mut good) = (sets::windows(z, self.class.h()), true);
        let weight = self.class.weights(self.class.t())[z.count_ones() as usize - 1][0];
        let mut x = Wiped::new(vec![[0; 256]; sum.len()]);
        for a in 0..list.len() {
            if (list[a] >> i) & 1 == 1 {
                good &= self.copy(i, seeds, z, list[a], &mut x.0);
                add(sum, weight, &x.0);
            }
        }
        good
    }
    /// Adds the copies of all large sets of i and idle parties.
    fn add_large(&self, i: usize, seeds: &Seeds, idle: u32, sum: &mut [Long]) -> bool {
        let (mut part, mut good) = (idle, true);
        while part != 0 {
            if part.count_ones() as usize >= self.class.small() {
                good &= self.add_windows(i, seeds, part | (1 << i), sum);
            }
            part = (part - 1) & idle;
        }
        good
    }
    /// The weighted sums of party i for signer sets of T or N parties that hold it, one after the other, in units of
    /// 1 / (2^29 D kappa-bar), or None if a draw fails.
    pub(crate) fn sums(&self, i: usize, seeds: &Seeds, signers: &[u32]) -> Option<Wiped<Vec<Long>>> {
        let (polys, all) = (self.class.polys(), sets::all(self.class.n()));
        let (mut out, mut good) = (Wiped::new(vec![[0; 256]; polys * signers.len()]), true);
        for size in 1..self.class.small() + 1 {
            good &= self.add_small(i, seeds, size, signers, &mut out.0);
        }
        for a in 0..signers.len() {
            good &= self.add_large(i, seeds, all ^ signers[a], &mut out.0[polys * a..polys * (a + 1)]);
        }
        if good { Some(out) } else { None }
    }
    /// Divides each sum by 2^shift kappa-bar, to the nearest integer with ties upward. The quotient by kappa-bar is a
    /// product, and the lift makes its argument positive and below 2^41.
    pub(crate) fn round(&self, sums: &mut [Long], shift: u32) {
        let bar = self.class.kappa_bar();
        let (inverse, lift) = ((1u128 << 64).div_ceil(bar as u128), bar << 36);
        for l in 0..sums.len() {
            for c in 0..256 {
                let up = (sums[l][c].wrapping_add(bar << (shift - 1)) >> shift).wrapping_add(lift) as u64;
                sums[l][c] = ((u128::from(up).wrapping_mul(inverse) >> 64) as i64).wrapping_sub(1 << 36);
            }
        }
    }
    /// All parties but a run of m - 1 among the others, from place from on in cyclic order.
    fn without(&self, others: &[usize], from: usize) -> u32 {
        let mut set = sets::all(self.class.n());
        for x in 0..self.class.m() - 1 {
            set ^= 1 << others[(from + x) % others.len()];
        }
        set
    }
    /// The signer sets that Drawn reads.
    fn probes(&self, i: usize) -> Vec<u32> {
        let (others, run) = (sets::members(sets::all(self.class.n()) ^ (1 << i)), self.class.m() - 1);
        let mut out = Vec::new();
        out.push(sets::all(self.class.n()));
        for r in 0..others.len().div_ceil(run) {
            out.push(self.without(&others, r * run));
        }
        out
    }
    /// Drawn, or None if a draw fails. It is as secret as the draws.
    pub(crate) fn drawn(&self, i: usize, seeds: &Seeds) -> Option<Wiped<Digest>> {
        let probes = self.probes(i);
        let mut all =
            Wiped::new(Vec::with_capacity(1024 * self.class.polys() * (self.class.n() + probes.len())));
        let good = self.put_sums(i, seeds, &mut all.0);
        let mut rests = self.sums(i, seeds, &probes)?;
        if !good {
            return None;
        }
        self.round(&mut rests.0, WHOLE);
        for p in 0..256 * rests.0.len() {
            all.0.extend_from_slice(&(rests.0[p / 256][p % 256] as u32).to_le_bytes());
        }
        let x = hx(b"drawn").part(&self.class.digest()).part(&self.salt);
        Some(x.part(&(i as u16).to_le_bytes()).part(&all.0).secret())
    }
}

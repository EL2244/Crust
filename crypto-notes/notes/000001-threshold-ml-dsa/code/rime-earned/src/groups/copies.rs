//! Roots, copies, parts and sums from the seeds that a party holds.
use crate::Digest;
use crate::Key;
use crate::groups::class::Class;
use crate::groups::class::GRID;
use crate::groups::draw::Draw;
use crate::groups::draw::hx;
use crate::groups::sets;
use crate::wipe::Wiped;
use gauss::Shape;
use mldsa::SignedPoly;

/// The seeds of a party: its own, and those of the groups of h that hold it, in the order of sets::holders.
pub(crate) struct Seeds {
    pub own: Wiped<Key>,
    pub shared: Wiped<Vec<Key>>,
}
impl Seeds {
    /// Seeds of zeros, to be written in place.
    pub(crate) fn blank(class: &Class) -> Self {
        Self { own: Wiped::new([0; 32]), shared: Wiped::new(vec![[0; 32]; class.seeds()]) }
    }
}

/// What names the draws of a key: the class, the name of the run or deal, and the salt.
pub(crate) struct Source {
    pub class: Class,
    pub sid: Digest,
    pub salt: Digest,
    /// The samplers of copies by the size of their set, then that of the noise of a part.
    shapes: Vec<Shape>,
    /// For tests: the set whose copies fail to draw.
    #[cfg(feature = "trial-rows")]
    pub fails: u32,
}

fn named(set: u32) -> [u8; 8] {
    u64::from(set).to_le_bytes()
}
/// A vector from the start of a stream, and whether the draw is good. The verdict is opened.
fn sample(shape: &Shape, l: usize, mut d: Draw, out: &mut [SignedPoly]) -> bool {
    let mut blocks = Wiped::new(vec![[0u8; 136]; shape.blocks()]);
    for b in 0..blocks.0.len() {
        d.fill(&mut blocks.0[b]);
    }
    let (mut one, mut two) = (Wiped::new(vec![[0; 256]; l]), Wiped::new(vec![[0; 256]; out.len() - l]));
    let good = shape.sample(&blocks.0, &mut one.0, &mut two.0);
    #[cfg(feature = "trial-rows")]
    let good = good & crate::hooks::passes();
    out[..l].copy_from_slice(&one.0);
    out[l..].copy_from_slice(&two.0);
    ct::open(good)
}
fn add(sum: &mut [SignedPoly], x: &[SignedPoly]) {
    for p in 0..256 * sum.len() {
        sum[p / 256][p % 256] = sum[p / 256][p % 256].wrapping_add(x[p / 256][p % 256]);
    }
}
fn put_words(x: &[SignedPoly], out: &mut Vec<u8>) {
    for p in 0..256 * x.len() {
        out.extend_from_slice(&(x[p / 256][p % 256] as u32).to_le_bytes());
    }
}

impl Source {
    pub(crate) fn new(class: &Class, sid: &Digest, salt: &Digest) -> Source {
        let mut shapes = Vec::with_capacity(class.m() + 1);
        for z in 1..class.m() + 1 {
            shapes.push(class.shape(class.steps(z)));
        }
        let noise = ((8 * class.m() * class.m()) as u64) << (2 * GRID);
        shapes.push(class.shape([noise, noise]));
        Source {
            class: class.clone(),
            sid: *sid,
            salt: *salt,
            shapes,
            #[cfg(feature = "trial-rows")]
            fails: crate::groups::deal::probe::failing(),
        }
    }
    fn draws(&self, _z: u32) -> bool {
        #[cfg(feature = "trial-rows")]
        if _z == self.fails {
            return false;
        }
        true
    }
    /// The seeds of all sets of h that hold a group of two or more parties with i, in order.
    fn common(&self, i: usize, seeds: &Seeds, group: u32) -> Wiped<Vec<u8>> {
        let others = sets::all(self.class.n()) ^ (1 << i);
        let more = sets::subsets(others & !group, self.class.h() - group.count_ones() as usize);
        let mut held = Wiped::new(Vec::with_capacity(32 * more.len()));
        for x in 0..more.len() {
            held.0.extend_from_slice(&seeds.shared.0[sets::rank(others, (group | more[x]) & others)]);
        }
        held
    }
    /// Root, for a group of 1 to h parties among the N that holds party i.
    pub(crate) fn root(&self, i: usize, seeds: &Seeds, group: u32) -> Wiped<Digest> {
        let x = hx(b"root").part(&self.sid).part(&named(group));
        if group == 1 << i {
            x.part(&seeds.own.0[..]).secret()
        } else {
            x.part(&self.common(i, seeds, group).0).secret()
        }
    }
    /// Copy: writes the copy of the set z on its window, which holds party i, and says whether the draw is good.
    pub(crate) fn copy(&self, i: usize, seeds: &Seeds, z: u32, window: u32, out: &mut [SignedPoly]) -> bool {
        let root = self.root(i, seeds, window);
        let d = hx(b"copy").part(&self.salt).part(&named(z)).part(&named(window)).part(&root.0[..]).stream();
        sample(&self.shapes[z.count_ones() as usize - 1], self.class.l(), d, out) && self.draws(z)
    }
    /// Part, from the own copy and a noise under a secret that serves this alone, or None if a draw fails.
    pub(crate) fn part(&self, i: usize, seeds: &Seeds, secret: &Digest) -> Option<Wiped<Vec<SignedPoly>>> {
        let polys = self.class.polys();
        let (mut own, mut noise) = (Wiped::new(vec![[0; 256]; polys]), Wiped::new(vec![[0; 256]; polys]));
        let d = hx(b"centre").part(&self.salt).part(&named(1 << i)).part(secret).stream();
        let good = sample(&self.shapes[self.class.m()], self.class.l(), d, &mut noise.0);
        if !self.copy(i, seeds, 1 << i, 1 << i, &mut own.0) || !good {
            return None;
        }
        // floor(x / (32 m) + 1/2) for |x| below 2^22, by a product: the lift makes the value positive and below 2^32.
        let unit = (self.class.m() as u64) << GRID;
        let (lift, inverse) = ((unit << 22) + unit / 2, (1u128 << 64).div_ceil(u128::from(unit)));
        for p in 0..256 * polys {
            let sum = own.0[p / 256][p % 256].wrapping_add(noise.0[p / 256][p % 256]);
            let x = i64::from(sum).wrapping_add(lift as i64) as u64;
            own.0[p / 256][p % 256] =
                ((u128::from(x).wrapping_mul(inverse) >> 64) as i32).wrapping_sub(1 << 22);
        }
        Some(own)
    }
    /// Adds the first copy of a set of z parties on a window with i and j, if there is one.
    fn add_first(&self, i: usize, seeds: &Seeds, j: usize, z: usize, sum: &mut [SignedPoly]) -> bool {
        match sets::first_with(self.class.n(), self.class.h(), z, i, j) {
            Some((set, window)) => {
                let mut x = Wiped::new(vec![[0; 256]; sum.len()]);
                let good = self.copy(i, seeds, set, window, &mut x.0);
                add(sum, &x.0);
                good
            }
            None => true,
        }
    }
    /// Sum(i, j), which both ends form alike, or None if a draw fails.
    pub(crate) fn sum(&self, i: usize, seeds: &Seeds, j: usize) -> Option<Wiped<Vec<SignedPoly>>> {
        let (mut out, mut good) = (Wiped::new(vec![[0; 256]; self.class.polys()]), true);
        if i == j {
            good = self.copy(i, seeds, 1 << i, 1 << i, &mut out.0);
        } else {
            for z in 2..self.class.m() + 1 {
                good &= self.add_first(i, seeds, j, z, &mut out.0);
            }
        }
        if good { Some(out) } else { None }
    }
    fn put_sum(&self, i: usize, seeds: &Seeds, j: usize, all: &mut Vec<u8>) -> bool {
        match self.sum(i, seeds, j) {
            Some(x) => {
                put_words(&x.0, all);
                true
            }
            None => false,
        }
    }
    /// Appends all sums of party i to a vector that has room for them, and says whether all draws are good.
    pub(crate) fn put_sums(&self, i: usize, seeds: &Seeds, all: &mut Vec<u8>) -> bool {
        let mut good = true;
        for j in 0..self.class.n() {
            good &= self.put_sum(i, seeds, j, all);
        }
        good
    }
}

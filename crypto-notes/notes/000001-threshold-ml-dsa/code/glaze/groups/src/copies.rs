//! Roots, copies, parts and sums from the seeds that a party holds.
use crate::class::Class;
use crate::class::GRID;
use crate::sets;
use gauss::Poly;
use glaze::draw::Draw;
use glaze::ring::Int;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The seeds of a party. They are wiped when they are dropped.
pub struct Seeds {
    /// The own seed.
    pub own: Box<[u8; 32]>,
    /// The seeds of the groups of h that hold the party, in the order of sets::holders.
    pub shared: Vec<[u8; 32]>,
}

impl Drop for Seeds {
    fn drop(&mut self) {
        self.own.zeroize();
        self.shared.zeroize();
    }
}

/// What names the draws of a key: the class, the name of the run or deal, and the salt.
pub struct Source {
    class: Class,
    sid: [u8; 64],
    salt: [u8; 64],
    shapes: Vec<gauss::Shape>,
}

fn named(set: u32) -> [u8; 8] {
    (set as u64).to_le_bytes()
}

/// A vector from the start of a stream, and whether the draw is good. The verdict is opened.
fn sample(shape: &gauss::Shape, l: usize, d: &mut Draw, out: &mut [Poly]) -> bool {
    let mut blocks = Zeroizing::new(vec![[0u8; 136]; shape.blocks()]);
    for b in 0..blocks.len() {
        d.fill(&mut blocks[b]);
    }
    let (one, two) = out.split_at_mut(l);
    ct::open(shape.sample(&blocks, one, two))
}

impl Source {
    /// For a class, a name and a salt.
    pub fn new(class: &Class, sid: &[u8; 64], salt: &[u8; 64]) -> Source {
        let mut shapes = Vec::with_capacity(class.m() + 1);
        for z in 1..class.m() + 1 {
            shapes.push(class.shape(class.steps(z)));
        }
        let noise = (8 * class.m() * class.m()) as u64 * (1 << (2 * GRID));
        shapes.push(class.shape([noise, noise]));
        Source { class: class.clone(), sid: *sid, salt: *salt, shapes }
    }

    /// The digest of class, name, salt and all seeds. It is opened.
    pub(crate) fn name(&self, seeds: &Seeds) -> [u8; 64] {
        ct::wiped!(1 << 12, {
            let (mut out, cd) = ([0u8; 64], self.class.digest());
            let parts: [&[u8]; 5] = [&cd, &self.sid, &self.salt, &seeds.own[..], seeds.shared.as_flattened()];
            Draw::new("glaze-groups/source", &parts).fill(&mut out);
            ct::open(out)
        })
    }

    /// The class.
    pub fn class(&self) -> &Class {
        &self.class
    }

    /// Writes the root of a group of 1 to h parties that holds party i, from the seeds of i. All calls of a source
    /// panic on a group that does not hold i or passes N or h, and on seeds of another count.
    pub fn root(&self, i: usize, seeds: &Seeds, group: u32, out: &mut [u8; 64]) {
        ct::wiped!(1 << 12, { self.hash(i, seeds, group, out) })
    }

    fn hash(&self, i: usize, seeds: &Seeds, group: u32, out: &mut [u8; 64]) {
        let (others, h) = (sets::all(self.class.n()) ^ 1 << i, self.class.h());
        let size = group.count_ones() as usize;
        assert!(group & !others == 1 << i && size <= h && seeds.shared.len() == self.class.seeds());
        let more = if size == 1 { vec![0] } else { sets::subsets(others & !group, h - size) };
        let mut held = Zeroizing::new(Vec::with_capacity(32 * more.len()));
        if group == 1 << i {
            held.extend_from_slice(&seeds.own[..]);
        } else {
            for x in 0..more.len() {
                held.extend_from_slice(&seeds.shared[sets::rank(others, (group | more[x]) & others)]);
            }
        }
        Draw::new("glaze-groups/root", &[&self.sid, &named(group), &held]).fill(out);
    }

    /// Writes the copy of the set z on its window, which holds party i, in steps of the grid. False if the draw fails.
    #[must_use]
    pub fn copy(&self, i: usize, seeds: &Seeds, z: u32, window: u32, out: &mut [Poly]) -> bool {
        ct::wiped!(1 << 13, {
            assert!(z >> self.class.n() == 0);
            assert!(
                z.count_ones() as usize <= self.class.m()
                    && sets::windows(z, self.class.h()).contains(&window)
            );
            self.draw(i, seeds, z, window, out)
        })
    }

    pub(crate) fn draw(&self, i: usize, seeds: &Seeds, z: u32, window: u32, out: &mut [Poly]) -> bool {
        let mut root = Zeroizing::new([0u8; 64]);
        self.hash(i, seeds, window, &mut root);
        let mut d = Draw::new("glaze-groups/copy", &[&self.salt, &named(z), &named(window), &root[..]]);
        sample(&self.shapes[z.count_ones() as usize - 1], self.class.l(), &mut d, out)
    }

    /// The part of party i, from its own copy and a noise under a secret that serves this alone. None if a draw fails.
    pub fn part(&self, i: usize, seeds: &Seeds, secret: &[u8; 64]) -> Option<Zeroizing<Vec<Int>>> {
        ct::wiped!(1 << 13, { self.round(i, seeds, secret) })
    }

    fn round(&self, i: usize, seeds: &Seeds, secret: &[u8; 64]) -> Option<Zeroizing<Vec<Int>>> {
        let polys = self.class.polys();
        let (mut own, mut noise) =
            (Zeroizing::new(vec![[0; 256]; polys]), Zeroizing::new(vec![[0; 256]; polys]));
        let mut d = Draw::new("glaze-groups/centre", &[&self.salt, &named(1 << i), secret]);
        let good = sample(&self.shapes[self.class.m()], self.class.l(), &mut d, &mut noise);
        if !self.draw(i, seeds, 1 << i, 1 << i, &mut own) || !good {
            return None;
        }
        // floor(x / (32 m) + 1/2) for |x| below 2^22, by a product: the lift makes the value positive and below 2^32.
        let unit = (self.class.m() as u64) << GRID;
        let (lift, inverse) = (unit << 22, (1u128 << 64).div_ceil(unit as u128));
        let mut out = Zeroizing::new(vec![[0i64; 256]; polys]);
        for j in 0..polys {
            for c in 0..256 {
                let x = (own[j][c] as i64)
                    .wrapping_add(noise[j][c] as i64)
                    .wrapping_add((lift + unit / 2) as i64);
                out[j][c] = (((x as u64 as u128).wrapping_mul(inverse) >> 64) as i64).wrapping_sub(1 << 22);
            }
        }
        Some(out)
    }

    /// Writes Sum(i, j): for each size the copy on the first window with both parties, added modulo 2^32, or the own
    /// copy if j is i. Both ends form the same value. False if a draw fails.
    #[must_use]
    pub fn sum(&self, i: usize, seeds: &Seeds, j: usize, out: &mut [Poly]) -> bool {
        ct::wiped!(1 << 13, {
            assert!(j < self.class.n());
            self.common(i, seeds, j, out)
        })
    }

    fn common(&self, i: usize, seeds: &Seeds, j: usize, out: &mut [Poly]) -> bool {
        if i == j {
            return self.draw(i, seeds, 1 << i, 1 << i, out);
        }
        let (mut x, mut good) = (Zeroizing::new(vec![[0; 256]; out.len()]), true);
        out.fill([0; 256]);
        for z in 2..self.class.m() + 1 {
            if let Some((set, window)) = sets::first_with(self.class.n(), self.class.h(), z, i, j) {
                good &= self.draw(i, seeds, set, window, &mut x);
                for p in 0..out.len() {
                    for c in 0..256 {
                        out[p][c] = out[p][c].wrapping_add(x[p][c]);
                    }
                }
            }
        }
        good
    }

    /// Appends all sums of party i. False if a draw fails.
    pub(crate) fn sums(&self, i: usize, seeds: &Seeds, all: &mut Vec<u8>) -> bool {
        let (polys, mut good) = (self.class.polys(), true);
        let mut x = Zeroizing::new(vec![[0; 256]; polys]);
        for j in 0..self.class.n() {
            good &= self.common(i, seeds, j, &mut x);
            for c in 0..256 * polys {
                all.extend_from_slice(&(x[c / 256][c % 256] as u32).to_le_bytes());
            }
        }
        good
    }

    /// The salt.
    pub(crate) fn salt(&self) -> &[u8; 64] {
        &self.salt
    }
}

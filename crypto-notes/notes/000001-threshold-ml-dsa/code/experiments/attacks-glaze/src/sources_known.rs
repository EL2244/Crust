//! What a reader computes who knows the bytes that a party's source gives and the party's own key (sections 6, 7 and 9
//! of specs/glaze.md). It reads messages, and no state of the party.
use crate::plain::{Pool, Scored, World, fp, head};
use crate::roots::{C, at_roots, from_roots, ints_at_roots};
use glaze::draw::Draw;
use glaze::latent::{self, Fixed, Latent};
use glaze::rotation::Rotation;
use glaze::session::{Group, group_digest, step};
use glaze_proof::Fp;
use glaze_proof::hash::sample_fps;
use glaze_proof::proof::Setup;
use glaze_proof::relation::{LEAF, NA};
use mldsa::keccak::Xof;
use mldsa::ring::{centre, multiply, reduce_signed};

type Int = [i64; 256];

/// The reader of one party in one pool.
pub struct Reader<'a> {
    w: &'a World,
    place: usize,
    own: [u8; 32],
    id: [u8; 32],
    toss: [u8; 64],
    fixed: Vec<Fixed>,
    seeds: Vec<[u8; 32]>,
}

/// What one proof shows.
pub struct Shown {
    /// kappa.
    pub kappa: Int,
    /// The share of E.
    pub e: Fp,
    shell: usize,
    /// The radius, with ten bits after the point.
    radius: i128,
}

/// The draws behind a nonce.
pub struct Drawn {
    /// The latent.
    pub latent: Latent,
    n0: Vec<Int>,
}

fn hedged(g: &Group, party: usize, own: &[u8; 32], step: u8, request: &[u8], bytes: &[u8; 32]) -> [u8; 32] {
    let party = (party as u16).to_le_bytes();
    Draw::new("glaze/hedge", &[own, &group_digest(g), &party, &[step], request, bytes]).key()
}

impl<'a> Reader<'a> {
    /// The draws of Pool1, on the own key that the reader believes and the numbered draw of the source.
    pub fn new(w: &'a World, place: usize, own: [u8; 32], pool: &Pool, draw: u64) -> Reader<'a> {
        let (party, count) = (w.set[place], pool.links.len() / 24);
        let seed = hedged(&w.group, party, &own, step::START, &pool.start, &w.bytes("pool", place, draw));
        let mut d = Draw::new("glaze/pool", &[&seed, &pool.id, &(party as u16).to_le_bytes()]);
        let fixed = (0..count).map(|_| latent::fix(&mut d)).collect();
        let seeds = (0..count / w.group.per_block()).map(|_| d.key()).collect();
        Reader {
            w,
            place,
            own,
            id: pool.id,
            toss: w.toss(&pool.id, &pool.first, &pool.secrets),
            fixed,
            seeds,
        }
    }

    /// Opens the reply to Prove in block b with the mask that the seed of the block gives. It is None unless the leaf
    /// holds digits.
    pub fn open(&self, b: usize, c: &Int, reply: &[u8]) -> Option<Shown> {
        let (p, party) = (&self.w.group.proof(), self.w.set[self.place] as u16);
        let mut coins = Xof::labelled(b"glaze-proof/block-coins");
        coins.absorb_string(&[&self.id[..], &party.to_le_bytes(), &(b as u16).to_le_bytes()].concat());
        coins.absorb_string(&self.seeds[b]);
        let (su, depth) = (Setup::new(p), glaze::tree::depth(self.seeds.len() + self.fixed.len()));
        let later = su.layout.post_places().len();
        let mask = sample_fps(&mut coins.finish(), LEAF + later);
        let leaf = Vec::from_iter((0..LEAF).map(|i| fp(&reply[96 + 6 * i..]) + mask[i]));
        if leaf[..4 * NA].iter().any(|x| x.centered().abs() > 4) {
            return None;
        }
        let mut proof =
            glaze_proof::pack::Reader::new(&reply[96 + 6 * LEAF + p.salt_bytes + 128 * depth + 68..]);
        proof.digest(p.hash_bytes);
        proof.fps(su.shape.test_len());
        let sent = proof.fps(later);
        // After the digits come J, J' and their product, then kappa c, its pad and the radius.
        let at = |i: usize| (sent[su.layout.digits + i] + mask[LEAF + su.layout.digits + i]).centered();
        let one = |from: usize| (0..32).find(|&i| at(from + i) == 1);
        let shell = if one(0)? < 31 { one(0)? } else { 31 + one(32)? };
        let over = crate::algebra::inverse(&c.map(reduce_signed))?;
        let kappa =
            multiply(&std::array::from_fn(|t| reduce_signed(at(96 + t))), &over).map(|x| centre(x) as i64);
        Some(Shown { kappa, e: leaf[4 * NA + 2], shell, radius: at(96 + 257).into() })
    }

    /// The draws of Commit for attempt k, beside a response z that holds its nonce. Those of the first attempt follow
    /// the pad seed. Before a later one stand k radii, k integer draws and tries of 24 bytes, of which 2,816 k were
    /// kept, each with chance exp(-7/16). The reader tries each likely count, and tests it on the radius and on z.
    pub fn drawn(&self, block: &Scored, k: usize, draw: u64, shown: &Shown, z: &[Int]) -> Option<Drawn> {
        let (g, party, b) = (&self.w.group, self.w.set[self.place], block.b);
        let bytes = self.w.bytes("commit", self.place, draw);
        let seed = hedged(g, party, &self.own, step::COMMIT, &head(&self.id, b), &bytes);
        let numbers = [party, b].map(|x| (x as u16).to_le_bytes());
        let [one, two] = glaze::key::draw_variances(g.derived()).map(|v| (v.0 as u64, v.1 as u64));
        let shape = gauss::Shape::new(one, two, 5, 6);
        let (size, kept, chance) = (136 * shape.blocks(), 2816.0 * k as f64, (-7.0f64 / 16.0).exp());
        let (mean, spread) = (kept / chance, 6.0 * (kept * (1.0 - chance)).sqrt() / chance);
        let at = |tries: f64| 32 + k * (16 + size) + 24 * tries as usize;
        let mut stream = vec![0; at(mean + spread) + 16 + size];
        Draw::new("glaze/commit", &[&seed, &self.id, &numbers[0], &numbers[1]]).fill(&mut stream);
        (at(mean - spread)..=at(mean + spread)).step_by(24).find_map(|at| {
            let word =
                |i: usize| u128::from(u64::from_le_bytes(stream[at + i..at + i + 8].try_into().unwrap()));
            let rho = glaze::normal::radius_at(shown.shell, word(0) << 64 | word(8));
            if (rho + (1 << 53)) >> 54 != shown.radius {
                return None;
            }
            let mut n0 = vec![[0; 256]; 11];
            let (first, second) = n0.split_at_mut(5);
            shape.sample(stream[at + 16..at + 16 + size].as_chunks().0, first, second).then_some(())?;
            let n0 = Vec::from_iter(n0.iter().map(|p| p.map(i64::from)));
            let dot =
                |x: &[Int]| x.as_flattened().iter().zip(n0.as_flattened()).map(|(a, b)| a * b).sum::<i64>();
            (2 * dot(z) > dot(&n0[..5])).then_some(())?;
            let number = b * g.per_block() + k;
            let turned = Rotation::expand(&self.toss, party, number).apply(&self.fixed[number].direction);
            let g = turned.iter().map(|&x| glaze::fixed::mul(rho, x)).collect();
            Some(Drawn { latent: Latent { shell: shown.shell, rho, g }, n0 })
        })
    }
}

/// Least squares at each root. A response less the integer draws n0 is, for each party, its rest x times
/// g / kappa + c, less x times a form in the eleven polynomials of n0, plus the rounding of deviation 16. So a party
/// brings twelve unknowns for each polynomial of the response, and the first is x.
pub struct Fit {
    size: usize,
    /// For each root, the normal equations with five right sides.
    sums: Vec<Vec<Vec<C>>>,
    /// The releases so far.
    pub releases: usize,
}

impl Fit {
    /// For so many parties at N = T, where a rest is the share.
    pub fn new(parties: usize) -> Fit {
        let size = 12 * parties;
        Fit { size, sums: vec![vec![vec![C::default(); size + 5]; size]; 128], releases: 0 }
    }

    /// Adds a response with no masks, centred.
    pub fn add(&mut self, g: &Group, c: &Int, z: &[Int], parties: &[(Shown, Drawn)]) {
        let (scale, c, mut row) = (g.derived().scale as f64 / 2f64.powi(64), ints_at_roots(c), Vec::new());
        let deviations = glaze::key::draw_variances(g.derived()).map(|v| (v.0 as f64 / v.1 as f64).sqrt());
        let mut left = z.to_vec();
        for (shown, drawn) in parties {
            let g0 = at_roots(&std::array::from_fn(|t| drawn.latent.g[t] as f64 / 2f64.powi(80)));
            let kappa = ints_at_roots(&shown.kappa);
            row.push(std::array::from_fn(|r| (g0[r].scale(scale) / kappa[r] + c[r]).scale(1.0 / 64.0)));
            let over = |l: usize| 1.0 / deviations[usize::from(l >= 5)];
            row.extend((0..11).map(|l| ints_at_roots(&drawn.n0[l]).map(|x| x.scale(over(l)))));
            left.as_flattened_mut().iter_mut().zip(drawn.n0.as_flattened()).for_each(|(x, n)| *x -= n);
        }
        row.extend(left.iter().map(ints_at_roots));
        for (r, sums) in self.sums.iter_mut().enumerate() {
            for i in 0..self.size {
                (0..self.size + 5).for_each(|j| sums[i][j] = sums[i][j] + row[i][r].conj() * row[j][r]);
            }
        }
        self.releases += 1;
    }

    /// The sum of the first parts of the rests, each rounded, once the releases are as many as the unknowns.
    pub fn solve(&self) -> Option<Vec<Int>> {
        (self.releases >= self.size).then_some(())?;
        let solved = Vec::from_iter(self.sums.iter().map(|m| eliminate(m.clone())));
        let mut sum = vec![[0; 256]; 5];
        for party in 0..self.size / 12 {
            for j in 0..5 {
                let x = from_roots(&std::array::from_fn(|r| {
                    solved[r][12 * party][self.size + j].scale(1.0 / 64.0)
                }));
                (0..256).for_each(|t| sum[j][t] += x[t].round() as i64);
            }
        }
        Some(sum)
    }
}

/// Gauss and Jordan on a positive matrix with its right sides.
fn eliminate(mut m: Vec<Vec<C>>) -> Vec<Vec<C>> {
    for i in 0..m.len() {
        let top = Vec::from_iter(m[i].iter().map(|&x| x / m[i][i]));
        for row in m.iter_mut() {
            let by = row[i];
            (i..top.len()).for_each(|j| row[j] = row[j] - by * top[j]);
        }
        m[i] = top;
    }
    m
}

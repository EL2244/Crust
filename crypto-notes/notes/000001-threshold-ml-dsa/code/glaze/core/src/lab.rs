//! A dealer and an honest run in one process, for tests and measurements: the dealer draws one Gaussian
//! piece for each party (T of T, so each share is its own rest), and the joint test is ideal, on a dealt exponential in
//! the clear. The protocol's messages, the pool, the proofs and the engine are not here. It is not constant in time,
//! and it stands behind the feature lab.
use crate::comb;
use crate::dealer::Dealing;
use crate::draw::Draw;
use crate::fips;
use crate::fips::Public;
use crate::fixed;
use crate::key;
use crate::key::Rest;
use crate::key::Tested;
use crate::latent;
use crate::latent::Fixed;
use crate::latent::Latent;
use crate::latent::Toss;
use crate::nonce;
use crate::nonce::Samplers;
use crate::params;
use crate::params::Derived;
use crate::params::Row;
use crate::ring;
use crate::ring::Int;
use crate::ring::N;
use crate::rotation::DIM;
use crate::rotation::Rotation;
use crate::score;
use crate::steer;
use glaze_proof::Fp;

/// A key dealt to T parties, with what each derives from its rest.
pub struct Lab {
    /// The row.
    pub row: Row,
    /// Its numbers.
    pub derived: Derived,
    /// The public key.
    pub public: Public,
    /// Each party's share (l + k polynomials) and tested rest.
    pub parties: Vec<(Vec<Int>, Box<Tested>)>,
    /// The samplers of the nonce.
    pub samplers: Samplers,
    /// The tables of steering.
    pub steering: steer::Table,
}

/// Counts of one signature.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    /// Attempts made.
    pub attempts: u64,
    /// Attempts with no admissible challenge.
    pub void: u64,
    /// Attempts that passed the joint test.
    pub passed: u64,
    /// Passed attempts whose signature failed its format.
    pub format: u64,
    /// The largest gap between party 0's sent score and the score that the relation proves, in units.
    pub gap: i64,
}

impl Lab {
    /// Deals a key of ML-DSA-65 among T = N parties from a seed.
    pub fn deal(t: usize, n: usize, seed: &[u8; 32]) -> Result<Lab, Dealing> {
        if t != n {
            return Err(Dealing::Unsupported);
        }
        let row = params::row(t, n).ok_or(Dealing::Unsupported)?;
        Lab::deal_for(row, seed)
    }

    /// Deals a key for a row with T = T' = N from a seed: one Gaussian piece of the row's widths for each party.
    pub fn deal_for(row: Row, seed: &[u8; 32]) -> Result<Lab, Dealing> {
        let t = row.t;
        if t != row.n || row.signers != t {
            return Err(Dealing::Unsupported);
        }
        let derived = params::derive(&row);
        let (l, k) = (row.format.l(), row.format.k());
        let mut d = Draw::new("glaze/lab-deal", &[seed]);
        let pieces = Samplers::with_variances(crate::dealer::piece_variances(&row), l, k);
        let mut shares = Vec::with_capacity(t);
        let mut sum = vec![[0i64; N]; l + k];
        for _ in 0..t {
            let p = pieces.draw(&mut d);
            for j in 0..l + k {
                for i in 0..N {
                    sum[j][i] += p[j][i];
                }
            }
            shares.push(p);
        }
        let mut rho = [0u8; 32];
        d.fill(&mut rho);
        let public = Public::of_key(row.format, rho, &sum);
        let mut parties = Vec::with_capacity(t);
        for s in shares {
            let tested =
                key::test(&row, &derived, Rest { x: s.clone(), scale: 1 }).map_err(Dealing::Check)?;
            parties.push((s, tested));
        }
        let samplers = Samplers::new(&derived);
        let steering = steer::Table::new(&public, row.dev2, derived.cell);
        Ok(Lab { row, derived, public, parties, samplers, steering })
    }

    /// Signs a message with all parties honest and the ideal joint test; gives the signature and the counts.
    pub fn sign(&self, seed: &[u8; 32], message: &[u8]) -> (Option<Vec<u8>>, Stats) {
        let mu = fips::mu(&self.public, message);
        let mut st = Stats::default();
        let t = self.parties.len();
        let d = &self.derived;
        let mut dealer = Draw::new("glaze/lab-exponential", &[seed]);
        for attempt in 0u64..100_000 {
            st.attempts += 1;
            let mut fixed = Vec::with_capacity(t);
            let mut lats = Vec::with_capacity(t);
            let mut nonces = Vec::with_capacity(t);
            let mut rots = Vec::with_capacity(t);
            for (i, (_, tested)) in self.parties.iter().enumerate() {
                let id = [attempt.to_le_bytes(), (i as u64).to_le_bytes()].concat();
                let mut dp = Draw::new("glaze/lab-party", &[seed, &id]);
                let fx = latent::fix(&mut dp);
                let mut dt = Draw::new("glaze/lab-toss", &[seed, &id]);
                let rot = Rotation::expand(&dt.key(), i, attempt as usize);
                let toss = Toss { shift: dt.below(32) as usize, shift2: dt.below(32) as usize };
                let lat = latent::draw(&mut dp, &fx, &toss, &rot);
                let nonce = nonce::build(&mut dp, &self.samplers, &self.public, tested, &lat.g[..N]);
                fixed.push(fx);
                lats.push(lat);
                nonces.push(nonce);
                rots.push(rot);
            }
            let k_rows = self.row.format.k();
            let cells_mod = 1u16 << self.row.cell_bits;
            let mut cells = vec![[0u16; 256]; k_rows];
            for nc in nonces.iter() {
                for r in 0..k_rows {
                    for i in 0..256 {
                        cells[r][i] = (cells[r][i] + nc.cells[r][i]) % cells_mod;
                    }
                }
            }
            let pick = match steer::steer(&self.steering, &mu, &cells, t) {
                Some(p) => p,
                None => {
                    st.void += 1;
                    continue;
                }
            };
            let e = comb::exponential(&mut dealer, self.row.chain, comb::far(d.level, d.window));
            let mut v = e;
            for (i, (_, tested)) in self.parties.iter().enumerate() {
                let (kc, _) = score::pad(&tested.kappa, &pick.c, d.b).expect("admissible challenge");
                let theta = score::padded(d, &kc, d.b, &lats[i]);
                let mut dp =
                    Draw::new("glaze/lab-dither", &[seed, &attempt.to_le_bytes(), &(i as u64).to_le_bytes()]);
                let units = score::dithered(&mut dp, theta);
                v = comb::add(v, Fp::from_i64(units).to_u64());
                if i == 0 {
                    let rounded = rots[i].rounded();
                    if let Some(x) = proved(d, &fixed[i], tested, &pick.c, &lats[i], &rounded) {
                        st.gap = st.gap.max((units - x).abs());
                    }
                }
            }
            if v < d.level as u64 || v >= (d.level + d.window) as u64 {
                continue;
            }
            st.passed += 1;
            let mut z = steer::offset(self.row.format, &pick);
            for (i, (share, _)) in self.parties.iter().enumerate() {
                for j in 0..self.row.format.l() {
                    let cs = ring::mul_sparse(&pick.c, &share[j]);
                    for x in 0..N {
                        z[j][x] += nonces[i].y[j][x] + cs[x] as i64;
                    }
                }
            }
            match self.public.finish(&pick.c_tilde, &z, &pick.w1) {
                Some(sig) => return (Some(sig), st),
                None => st.format += 1,
            }
        }
        (None, st)
    }
}

/// The score that the relation proves, in units: -B^2/2 - m0 rho n1, with f = O~ a, <k, f> = 9^6 n1 + n0 for the
/// nearest n1, and the radius rho on the grid of 2^-10.
fn proved(d: &Derived, fx: &Fixed, t: &Tested, c: &Int, lat: &Latent, rounded: &[i16]) -> Option<i64> {
    let (kc, varsigma) = score::pad(&t.kappa, c, d.b)?;
    let mut ip = 0i64;
    for i in 0..DIM {
        let f: i64 = (0..DIM).map(|j| rounded[i * DIM + j] as i64 * fx.a[j]).sum();
        ip += if i < N { kc[i] } else { varsigma } * f;
    }
    let n1 = (ip + params::CUT / 2).div_euclid(params::CUT);
    let down = fixed::FRAC - params::RADIUS_BITS;
    let rho = ((lat.rho + (1 << (down - 1))) >> down) as i64;
    Some(-d.half_b2_units - d.m0 * rho * n1)
}

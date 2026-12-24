//! Glaze with a centred row at 8 of 8: sessions in which each party has a group of its own, and the line of a rest.
//!
//! Keys and coins are dealt, and the matrix is that of the true file of the specification. Where a play looks for
//! the line of a rest, party 0 is honest and the other seven pool what they hold.
use crate::honest::{self, Listed};
use crate::plain::{self, Pool, Scored, World};
use crate::roots::{C, ints_at_roots};
use glaze::draw::Draw;
use glaze::latent::Latent;
use glaze::params::{P, Q};
use glaze::session::{self, Abort, Group, Key, Signer};
use glaze::steer::{self, Pick};
use glaze::{comb, nonce, quick, ring, score};
use harness::seed::Seeds;
use std::sync::Arc;

/// A polynomial with integer coefficients.
pub type Int = [i64; 256];

/// The message that all parties approve.
pub const APPROVED: &[u8] = b"approved";

/// Prints the outcome of a play that runs through tools/variants.py alone, which compares it.
pub fn say(play: &str, outcome: &str) {
    println!("play: {play}: {outcome}");
}

/// A key that lists the centred row 17 and the plain row 112.
pub fn deal() -> Listed {
    (0..8).find_map(|s| Listed::deal(&[17, 112], s, 2).ok()).expect("a key").under_reduced()
}

/// The group of a row. On row 17 it holds the true file under a kept pass.
pub fn group(key: &Listed, row: u8) -> Group {
    let file = (row == 17).then_some((honest::REDUCED, key.assumed(row, honest::REDUCED)));
    key.group(row, file).expect("a group")
}

/// A ready pool with its processes.
pub struct Session {
    /// The coordinator's group, and the stores.
    pub world: World,
    /// The processes.
    pub signers: Vec<Signer>,
    /// The messages of the pool.
    pub pool: Pool,
}

/// A called attempt.
pub struct Called {
    /// The place of the attempt in its block.
    pub k: usize,
    /// The coordinator's pick.
    pub pick: Pick,
    /// What each party gave at Answer.
    pub answers: Vec<Result<Vec<u8>, Abort>>,
}

impl Session {
    /// A pool in which each party runs on its own group and key. The coordinator takes the last group, and sends each
    /// party coins that name the file of this party, since (B5) refuses others.
    pub fn start(
        groups: &[Arc<Group>],
        keys: impl Fn() -> Vec<Key>,
        number: u64,
        blocks: usize,
    ) -> Result<Session, Abort> {
        let (group, seeds) = (groups[7].clone(), Seeds::Fixed("attacks-glaze/centred"));
        let world = World { group, stores: keys(), set: (0..8).collect(), seeds };
        let (id, mut coins) = world.coins(number, blocks);
        let mut signers: Vec<Signer> =
            keys().into_iter().zip(groups).map(|(k, g)| Signer::new(g.clone(), k)).collect();
        for (place, s) in signers.iter_mut().enumerate() {
            coins.name = groups[place].name();
            s.take_coins(coins.coins(id, &world.set, place));
        }
        let pool = world.pool(&mut signers, &id, blocks, |_| number)?;
        Ok(Session { world, signers, pool })
    }

    /// Commit, Reveal and Score on a block.
    pub fn scored(&mut self, b: usize) -> Result<Scored, Abort> {
        let draw = u64::from_le_bytes(self.pool.id[..8].try_into().expect("8 bytes")) ^ b as u64;
        self.world.scored(&mut self.signers, &self.pool.id, b, APPROVED, |_| draw, |_| draw)
    }

    /// Prove and Answer on a request of Prove.
    pub fn call(&mut self, k: usize, pick: Pick, request: &[u8]) -> Result<Called, Abort> {
        let proofs = plain::each(&mut self.signers, |_, x| x.prove(request))?;
        let answer = |i, x: &mut Signer| Ok(x.answer(&plain::answer(&request[..34], &proofs, i)));
        Ok(Called { k, pick, answers: plain::each(&mut self.signers, answer)? })
    }

    /// The next block with an attempt in the window, called as an honest coordinator calls it.
    pub fn next(&mut self, b: &mut usize) -> Result<(Scored, Called), Abort> {
        loop {
            let block = self.scored(*b)?;
            *b += 1;
            if let Some((k, pick, request)) = self.world.first_call(&block) {
                return Ok((block, self.call(k, pick, &request)?));
            }
            plain::each(&mut self.signers, |_, x| x.retire(block.b))?;
        }
    }

    /// Whether the answers give a signature that the stock verifiers accept.
    pub fn signed(&self, called: &Called) -> bool {
        let all: Result<Vec<Vec<u8>>, Abort> = called.answers.iter().cloned().collect();
        let sig = all.ok().and_then(|all| plain::combine(&self.world.group, &called.pick, &all));
        sig.is_some_and(|sig| harness::stock::verifies(&self.world.group.public().pk, b"", APPROVED, &sig))
    }

    /// What the seven read of party 0 from the messages of a called block, with their pair keys.
    pub fn release(&self, block: &Scored, called: &Called) -> Option<Release> {
        let (w, id) = (&self.world, &self.pool.id);
        let numbers: Vec<[u8; 2]> = (0..8u16).map(u16::to_le_bytes).collect();
        let name = w.group.name();
        let mut parts: Vec<&[u8]> = vec![&w.group.public().tr];
        parts.extend(name.as_ref().map(|n| &n[..]));
        parts.push(id);
        for (i, first) in self.pool.first.iter().enumerate() {
            parts.extend([&numbers[i][..], &first[..64], &first[64..128], &self.pool.secrets[i][..]]);
        }
        let (toss, mu) = (plain::digest("glaze/toss", &parts), glaze::fips::mu(w.group.public(), APPROVED));
        let b = (block.b as u16).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![id, &toss, &b];
        parts.extend(numbers.iter().map(|n| &n[..]));
        parts.push(&mu);
        parts.extend(block.commits.iter().map(|c| &c[..64]));
        parts.push(&block.sums);
        let masks =
            w.masks(0, &plain::digest("glaze/content", &parts), block.b * w.group.per_block() + called.k);
        let sent = plain::unpack(called.answers[0].as_ref().ok()?);
        let bare = |j: usize| {
            std::array::from_fn(|i| mldsa::ring::sub(sent[256 * j + i], masks[256 * j + i]) as i64)
        };
        let pad = block.pads[0][..].try_into().expect("32 bytes");
        let cells = session::open_sums(&w.group, id, &[0], block.b, &block.commits[0][64..], &[pad])?;
        Some(Release { c: called.pick.c, cells: cells[called.k].clone(), z: (0..5).map(bare).collect() })
    }
}

/// The verdicts at Answer, in words.
pub fn verdicts(called: &Called) -> String {
    let word = |a: &Result<Vec<u8>, Abort>| match a {
        Ok(_) => "answers".to_string(),
        Err(Abort::Party(j)) => format!("names {j}"),
        Err(Abort::Nobody) => "names nobody".to_string(),
        Err(other) => format!("{other:?}"),
    };
    let all: Vec<String> = called.answers.iter().map(word).collect();
    if all.iter().all(|x| *x == all[0]) {
        return format!("each party {}", all[0]);
    }
    all.iter().enumerate().map(|(i, x)| format!("{i} {x}")).collect::<Vec<_>>().join(", ")
}

/// Of so many calls on one pool, those that give a signature, in words.
pub fn signatures(groups: &[Arc<Group>], keys: impl Fn() -> Vec<Key>, calls: usize) -> String {
    let mut s = match Session::start(groups, keys, 0, 8 * calls) {
        Ok(s) => s,
        Err(why) => return format!("the pool ends, {why:?}"),
    };
    let (mut b, mut signed) = (0, 0);
    for _ in 0..calls {
        match s.next(&mut b) {
            Ok((_, called)) if called.answers.iter().all(Result::is_ok) => {
                signed += s.signed(&called) as usize
            }
            Ok((_, called)) => return verdicts(&called),
            Err(why) => return format!("the block ends, {why:?}"),
        }
    }
    format!("{signed} of {calls} calls sign")
}

/// The challenge, the cells and the response of one party on a released attempt.
pub struct Release {
    c: Int,
    cells: Vec<[u16; 256]>,
    z: Vec<Int>,
}

/// A release from the crate's score and nonce, with no messages: the latent is a standard normal vector, the challenge
/// a random admissible one, and the seven other scores are drawn from their law. Exponential and window are the row's.
pub fn bare_release(g: &Group, key: &Key, d: &mut Draw) -> Release {
    let (numbers, set) = (&g.derived(), g.row().format.set());
    let far = comb::far(numbers.level, numbers.window);
    let half = numbers.half_b2_units as f64;
    let deviation = (14.0 * half * glaze::params::units_of_nats(1 << 64) as f64).sqrt();
    loop {
        let mut hash = [0u8; 48];
        d.fill(&mut hash);
        let c = mldsa::sample::challenge(set, &hash).map(|v| mldsa::ring::centre(v) as i64);
        if !steer::admissible(g.row().format, &c) {
            continue;
        }
        let Some((kc, _)) = score::pad(&key.tested.kappa, &c, numbers.b) else { continue };
        let normal: Vec<i128> = (0..129).flat_map(|_| <[i128; 2]>::from(quick::pair(d))).collect();
        let latent = Latent { shell: 0, rho: 0, g: normal[..257].iter().map(|v| v << 32).collect() };
        let own = score::dithered(d, score::padded(numbers, &kc, numbers.b, &latent));
        let others = (deviation * normal[257] as f64 / 2f64.powi(48) - 7.0 * half) as i64;
        let total = (comb::exponential(d, g.row().chain, far) as i64 + own + others).rem_euclid(P as i64);
        if numbers.level <= total && total < numbers.level + numbers.window {
            let drawn = nonce::build(d, g.samplers(), g.public(), &key.tested, &latent.g[..256]);
            let respond = |j: usize| {
                let shift = ring::mul_sparse(&c, &key.share[j]);
                std::array::from_fn(|i| (drawn.y[j][i] + shift[i]).rem_euclid(Q))
            };
            return Release { c, cells: drawn.cells.clone(), z: (0..5).map(respond).collect() };
        }
    }
}

/// The second moments, at each root, of what the seven see of party 0.
pub struct Moments {
    image: Vec<Int>,
    sums: Vec<[[C; 11]; 11]>,
}

/// The deviation of each polynomial of one response, by the row.
fn deviations(g: &Group) -> [f64; 11] {
    let zero = if g.row().centred() { g.row().dev0 } else { g.row().dev2 };
    std::array::from_fn(|j| {
        [g.row().dev1, zero, g.row().dev2][(j >= 5) as usize + (j > 5) as usize] as f64 / 8f64.sqrt()
    })
}

impl Moments {
    /// From the public key and the shares of the seven: t less their images is the image of the share of party 0.
    pub fn new(g: &Group, corrupt: &[Key]) -> Moments {
        let t =
            |r: usize| std::array::from_fn(|i| ((g.public().t1[r][i] as i64) << 13) + g.public().t0[r][i]);
        let mut image: Vec<Int> = (0..6).map(t).collect();
        for own in corrupt.iter().map(|k| g.public().image(&k.share)) {
            image.as_flattened_mut().iter_mut().zip(own.as_flattened()).for_each(|(x, &y)| *x -= y as i64);
        }
        Moments { image, sums: vec![[[C::default(); 11]; 11]; 128] }
    }

    /// Nonce plus c times share on all polynomials, the second part up to the width of a cell.
    fn seen(&self, g: &Group, r: &Release) -> Vec<Int> {
        let centre = |v: i64| mldsa::ring::centre(mldsa::ring::reduce_signed(v)) as i64;
        let mut z: Vec<Int> = r.z.iter().map(|p| p.map(centre)).chain([[0; 256]; 6]).collect();
        let (az, cell) = (g.public().image(&z), g.derived().cell);
        for row in 0..6 {
            let ct = ring::mul_sparse(&r.c, &self.image[row]);
            z[5 + row] = std::array::from_fn(|i| {
                centre(r.cells[row][i] as i64 * cell + cell / 2 + ct[i] - az[row][i] as i64)
            });
        }
        z
    }

    /// Whether response, cells and challenge fit: the second part is then short.
    pub fn fits(&self, g: &Group, r: &Release) -> bool {
        self.seen(g, r).as_flattened().iter().all(|x| x.abs() < 1 << 18)
    }

    /// Adds a release.
    pub fn add(&mut self, g: &Group, r: &Release) {
        let z = self.seen(g, r);
        let (at, dev): (Vec<[C; 128]>, _) = (z.iter().map(ints_at_roots).collect(), deviations(g));
        for (k, sum) in self.sums.iter_mut().enumerate() {
            for i in 0..11 {
                for j in 0..11 {
                    sum[i][j] = sum[i][j] + (at[i][k] * at[j][k].conj()).scale(1.0 / (dev[i] * dev[j]));
                }
            }
        }
    }

    /// Adds bare releases, by their numbers, on eight threads.
    pub fn add_bare(&mut self, g: &Group, key: &Key, numbers: std::ops::Range<usize>) {
        let part = |first: usize| -> Vec<Release> {
            let one = |n: usize| bare_release(g, key, &mut Draw::new("attack/centred", &[&n.to_le_bytes()]));
            numbers.clone().skip(first).step_by(8).map(one).collect()
        };
        let parts: Vec<Vec<Release>> = std::thread::scope(|s| {
            let runs: Vec<_> = (0..8).map(|first| s.spawn(move || part(first))).collect();
            runs.into_iter().map(|run| run.join().expect("a part ends")).collect()
        });
        parts.iter().flatten().for_each(|r| self.add(g, r));
    }

    /// The estimate of the line at each root from the column of polynomial l, with zero at its own place.
    pub fn column(&self) -> Vec<[C; 11]> {
        let line = |m: &[[C; 11]; 11]| std::array::from_fn(|j| if j == 5 { C::default() } else { m[j][5] });
        self.sums.iter().map(line).collect()
    }

    /// The estimate from the least eigenvector, by powers of a fifth of the trace less the matrix.
    pub fn least(&self) -> Vec<[C; 11]> {
        let line = |m: &[[C; 11]; 11]| {
            let (top, mut v) = ((0..11).map(|j| m[j][j].0).sum::<f64>() / 5.0, [C(1.0, 0.0); 11]);
            for _ in 0..4000 {
                let next: [C; 11] =
                    std::array::from_fn(|i| (0..11).fold(v[i].scale(top), |s, j| s - m[i][j] * v[j]));
                let norm = next.iter().map(|x| x.norm2()).sum::<f64>().sqrt();
                v = next.map(|x| x.scale(1.0 / norm));
            }
            v
        };
        self.sums.iter().map(line).collect()
    }
}

/// The judge: the share of the rest that lies off the estimated lines, in the norm of the row's deviations. A
/// polynomial on which all estimates are zero is left out.
pub fn off(g: &Group, lines: &[[C; 11]], rest: &[Int]) -> f64 {
    let (at, dev): (Vec<[C; 128]>, _) = (rest.iter().map(ints_at_roots).collect(), deviations(g));
    let read: Vec<usize> = (0..11).filter(|&j| lines.iter().any(|v| v[j] != C::default())).collect();
    let (mut on, mut all) = (0.0, 0.0);
    for (k, v) in lines.iter().enumerate() {
        let dot = read.iter().fold(C::default(), |s, &j| s + v[j].conj() * at[j][k].scale(1.0 / dev[j]));
        on += dot.norm2() / v.iter().map(|x| x.norm2()).sum::<f64>();
        all += read.iter().map(|&j| at[j][k].norm2() / dev[j].powi(2)).sum::<f64>();
    }
    (1.0 - on / all).sqrt()
}

//! Copied processes of plain Glaze: the copies, the requests that a coordinator makes up, and the judge's view.
use crate::copies_proofs::Witness;
use crate::honest::Dealt;
use crate::plain::{Pool, Scored, World, digest, each, fp, head, lambda, start, sum_links, unpack};
use glaze::draw::Draw;
use glaze::latent::{self, Fixed, Latent, Toss};
use glaze::link::{self, F3};
use glaze::rotation::Rotation;
use glaze::session::{Abort, Group, Signer, hedge, step};
use glaze::steer::Pick;
use glaze::{nonce, score};
use glaze_proof::Fp;
use mldsa::Poly;
use mldsa::ring::{add, mul, reduce_signed, sub};

/// The approved message.
pub const APPROVED: &[u8] = b"approved";

/// A ready pool: the record of its run, and what the host needs to copy a process. All parties took draw 0.
pub struct Ready<'a> {
    /// The key.
    pub w: &'a World,
    /// The coins. A play reads those of corrupt parties, and its judge reads all.
    pub coins: Dealt,
    /// The requests and replies.
    pub pool: Pool,
    /// The seed of the toss.
    pub toss: [u8; 64],
    /// The count of blocks.
    pub blocks: usize,
}

impl Ready<'_> {
    /// An honest pool on these coins, with its processes.
    pub fn new(w: &World, id: [u8; 32], coins: Dealt) -> (Ready<'_>, Vec<Signer>) {
        let blocks = coins.values.len() / w.group.per_block();
        let mut s = w.processes(&id, &coins);
        let pool = w.pool(&mut s, &id, blocks, |_| 0).expect("an honest pool is ready");
        let toss = w.toss(&id, &pool.first, &pool.secrets);
        (Ready { w, coins, pool, toss, blocks }, s)
    }

    /// A copy of the process at a place, made when the pool was ready.
    pub fn copy(&self, place: usize) -> Signer {
        let mut x = self.w.process(place, &self.pool.id, &self.coins);
        self.w.replay(&mut x, place, &self.pool, 0).expect("a copy repeats the steps");
        x
    }

    /// A copy made after Commit on these blocks, where the process took draw 0.
    pub fn copy_committed(&self, place: usize, blocks: impl Iterator<Item = usize>) -> Signer {
        let mut x = self.copy(place);
        for b in blocks {
            x.commit(&head(&self.pool.id, b), &self.w.bytes("commit", place, 0)).expect("a fresh block");
        }
        x
    }

    /// A copy made after Score on this block, where the process took draw 0.
    pub fn copy_scored(&self, place: usize, block: &Scored) -> Signer {
        let mut x = self.copy_committed(place, block.b..block.b + 1);
        x.reveal(&block.reveal, &block.message).expect("approved");
        x.score(&block.request, &self.w.bytes("score", place, 0)).expect("bound");
        x
    }

    /// For the judge, and for a corrupt party on its own store: the values that a place fixed at Pool1, and the seeds
    /// of its blocks.
    pub fn fixed(&self, place: usize) -> (Vec<Fixed>, Vec<[u8; 32]>) {
        let seed = self.seed(place, step::START, &self.pool.start, "pool", 0);
        let mut d = Draw::new("glaze/pool", &[&seed, &self.pool.id, &self.name(place)]);
        let fixed = (0..self.coins.values.len()).map(|_| latent::fix(&mut d)).collect();
        (fixed, (0..self.blocks).map(|_| d.key()).collect())
    }

    /// In the same way: the latents of block b after this draw at Commit.
    pub fn latents(&self, place: usize, b: usize, draw: u64) -> Vec<Latent> {
        let (g, party, head) = (&self.w.group, self.w.set[place], head(&self.pool.id, b));
        let seed = self.seed(place, step::COMMIT, &head, "commit", draw);
        let mut d = Draw::new("glaze/commit", &[&seed, &head[..32], &self.name(place), &head[32..]]);
        let (fixed, _pad_seed) = (self.fixed(place).0, d.key());
        let one = |number: usize| {
            let names = [(party as u64).to_le_bytes(), (number as u64).to_le_bytes()];
            let mut out = Draw::new("glaze/toss-out", &[&self.toss, &names[0], &names[1]]);
            let shifts = Toss { shift: out.below(32) as usize, shift2: out.below(32) as usize };
            let rotation = Rotation::expand(&self.toss, party, number);
            let drawn = latent::draw(&mut d, &fixed[number], &shifts, &rotation);
            nonce::build(&mut d, g.samplers(), g.public(), &self.w.stores[place].tested, &drawn.g[..256]);
            drawn
        };
        (b * g.per_block()..(b + 1) * g.per_block()).map(one).collect()
    }

    /// In the same way: the witness of attempt k of block b, from its latent.
    pub fn witness(&self, place: usize, b: usize, k: usize, latent: &Latent) -> Witness {
        let number = b * self.w.group.per_block() + k;
        Witness {
            kappa: self.w.stores[place].tested.kappa[..128].to_vec(),
            a: self.fixed(place).0[number].a.clone(),
            e: self.coins.shares[place][number].e,
            radius: ((latent.rho + (1 << 53)) >> 54) as i64,
        }
    }

    /// In the same way: the scores in units, with their dithers, in a block where the place took draw 0 throughout.
    pub fn scores(&self, place: usize, block: &Scored) -> Vec<i64> {
        let (g, latents) = (&self.w.group, self.latents(place, block.b, 0));
        let seed = self.seed(place, step::SCORE, &block.request, "score", 0);
        let mut d = Draw::new("glaze/score", &[&seed, &block.id, &self.name(place), &block.request[32..34]]);
        let one = |k: usize| {
            let c = self.w.pick(block, k).expect("a pick").c;
            let kc = score::pad(&self.w.stores[place].tested.kappa, &c, g.derived().b).expect("a fit").0;
            score::dithered(&mut d, score::padded(g.derived(), &kc, g.derived().b, &latents[k]))
        };
        (0..g.per_block()).map(one).collect()
    }

    fn seed(&self, place: usize, step: u8, request: &[u8], name: &str, draw: u64) -> [u8; 32] {
        hedge(&self.w.stores[place], step, request, &self.w.bytes(name, place, draw)).key()
    }

    fn name(&self, place: usize) -> [u8; 2] {
        (self.w.set[place] as u16).to_le_bytes()
    }
}

/// The coordinator shows a process a list whose other entries it has made up. From the shares of the links under
/// this toss and the recorded ones it forms the share of each E.
pub fn second_toss(ready: &Ready, x: &mut Signer, place: usize, first: &[u8]) -> Result<Vec<Fp>, Abort> {
    let id = &ready.pool.id;
    let mut secrets: Vec<Vec<u8>> = (0..8).map(|l| vec![l; 32]).collect();
    let entry = |l| [[0; 64], commitment("glaze/toss-commit", id, l, &[&secrets[l]]), [0; 64]].concat();
    let mut list: Vec<Vec<u8>> = (0..8).map(entry).collect();
    list[place] = first.to_vec();
    secrets[place] = x.pool_echo(&list.concat())?;
    let again = x.pool_toss(&secrets.concat())?;
    let over = (lambda(&ready.toss)[0] - lambda(&ready.w.toss(id, &list, &secrets))[0]).inverse();
    Ok(ready.pool.shares[place]
        .chunks(24)
        .zip(again.chunks(24))
        .map(|(a, b)| (fp(a) - fp(b)) * over)
        .collect())
}

/// What a try at a pool shows.
pub struct Try {
    /// The first coefficient of the check.
    pub rho: F3,
    /// The check shares and salts.
    pub openings: Vec<Vec<u8>>,
    /// The sum of the check shares.
    pub sum: F3,
    /// The verdict of place 0.
    pub verdict: Result<(), Abort>,
}

fn three(b: &[u8]) -> F3 {
    std::array::from_fn(|y| fp(&b[6 * y..]))
}

/// A try at a pool of two blocks at 8 of 8. Place 0 is honest and takes these draws at Pool1 and Pool5, and the
/// adversary runs the other places on draw 9. It adds shift to the first opened value. After an earlier try, place 7
/// commits to its share there less the sum there. Its own process is shown this change at place 6.
pub fn try_pool(
    w: &World,
    s: &mut [Signer],
    id: &[u8; 32],
    draws: [u64; 2],
    shift: Fp,
    old: Option<&Try>,
) -> Try {
    let draw = |i, n: usize| if i == 0 { draws[n] } else { 9 };
    let first =
        each(s, |i, x| x.pool_start(&start(id, &w.set, 2), &w.bytes("pool", i, draw(i, 0)))).expect("served");
    let secrets = each(s, |_, x| x.pool_echo(&first.concat())).expect("served");
    let mut links = sum_links(&each(s, |_, x| x.pool_toss(&secrets.concat())).expect("served"));
    let moved = bytes(&[fp(&links) + shift]);
    links[..6].copy_from_slice(&moved);
    let checks = each(s, |_, x| x.pool_link(&links)).expect("served");
    let commits =
        each(s, |i, x| x.pool_check(&checks.concat(), &w.bytes("check", i, draw(i, 1)))).expect("served");
    let fitted = |list: &[Vec<u8>], to: usize, opens: bool| {
        let (mut list, l) = (list.to_vec(), if to == 7 { 6 } else { 7 });
        if let Some(old) = old {
            let share = bytes(&link::add(three(&old.openings[l]), link::scale(old.sum, -Fp::ONE)));
            let commit = commitment("glaze/check-commit", id, l, &[&share, &[0; 32]]);
            list[l] = if opens { [share, vec![0; 32]].concat() } else { commit.to_vec() };
        }
        list.concat()
    };
    let openings = each(s, |i, x| x.pool_settle(&fitted(&commits, i, false))).expect("served");
    let verdict = each(s, |i, x| Ok(x.pool_ready(&fitted(&openings, i, true)))).expect("served")[0];
    let names: Vec<[u8; 2]> = (0..8u16).map(u16::to_le_bytes).collect();
    let members = (0..8).flat_map(|i| [&names[i][..], &first[i][128..], &checks[i]]);
    let toss = w.toss(id, &first, &secrets);
    let seed = digest("glaze/check", &[&id[..], &toss].into_iter().chain(members).collect::<Vec<_>>());
    let sum = openings.iter().fold([Fp::ZERO; 3], |x, o| link::add(x, three(o)));
    Try { rho: link::coefficients(&seed, 1)[0], openings, sum, verdict }
}

/// The requests of Reveal and Score once the coordinator has moved cell n of attempt k in the padded sums by 512. The
/// commitments and seeds of the pads are the recorded ones. The scores are left to fill.
pub fn moved(g: &Group, block: &Scored, k: usize, n: usize) -> Scored {
    let (mut sums, mut reveal) = (block.sums.clone(), block.reveal.clone());
    let bit = 8 * k * g.cells_bytes() + 10 * n + 9;
    sums[bit / 8] ^= 1 << (bit % 8);
    let at = reveal.len() - sums.len();
    reveal[at..].copy_from_slice(&sums);
    Scored {
        id: block.id,
        b: block.b,
        message: block.message.clone(),
        commits: block.commits.clone(),
        reveal,
        sums,
        pads: block.pads.clone(),
        request: block.request.clone(),
        scores: vec![],
    }
}

/// A list of scores with this one at its place, which the coordinator fills so that the sum is the middle of the window.
pub fn listed(g: &Group, place: usize, own: Fp) -> Vec<Fp> {
    let mut list = vec![Fp::ZERO; g.row().signers];
    list[place] = own;
    list[(place + 1) % g.row().signers] = Fp::from_i64(g.derived().level + g.derived().window / 2) - own;
    list
}

/// The sent scores of attempt k.
pub fn sent(block: &Scored, k: usize) -> Vec<Fp> {
    block.scores.iter().map(|r| fp(&r[6 * k..])).collect()
}

/// A commitment of the pool or of a block at a place.
pub fn commitment(label: &str, id: &[u8; 32], party: usize, parts: &[&[u8]]) -> [u8; 64] {
    digest(label, &[&[&id[..], &(party as u16).to_le_bytes()], parts].concat())
}

/// The bytes of field elements.
pub fn bytes(values: &[Fp]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_u64().to_le_bytes()[..6].to_vec()).collect()
}

/// Units of score in so many nats.
pub fn nats(x: f64) -> Fp {
    Fp::from_i64((x / std::f64::consts::LN_2 * glaze::params::UNITS_PER_LN2 as f64) as i64)
}

/// The masks of the response of place 0 toward these places, from the pair keys in their stores.
pub fn masks(w: &World, places: std::ops::Range<usize>, content: &[u8], number: usize) -> Vec<u32> {
    let mut sum = vec![0; 1280];
    for l in places {
        let pair = &w.stores[l].pairs[w.set[0]];
        let mut d = Draw::new("glaze/mask", &[pair, content, &(number as u64).to_le_bytes()]);
        for x in sum.iter_mut() {
            let mut y = [0; 16];
            d.fill(&mut y[..10]);
            *x = add(*x, (u128::from_le_bytes(y) % mldsa::Q as u128) as u32);
        }
    }
    sum
}

/// The sum of responses less masks.
pub fn bare(responses: &[Vec<u8>], masks: Option<&[u32]>) -> Vec<u32> {
    let mut sum = vec![0; 1280];
    for r in responses {
        sum.iter_mut().zip(unpack(r)).for_each(|(s, z)| *s = add(*s, z));
    }
    sum.iter_mut().zip(masks.unwrap_or(&[])).for_each(|(s, &m)| *s = sub(*s, m));
    sum
}

/// The short s with scale (z - z') = (c - c') s, if there is one.
pub fn quotient(scale: i64, z: &[u32], pick: &Pick, z2: &[u32], pick2: &Pick) -> Option<Vec<[i64; 256]>> {
    let polys = |z: &[u32]| -> [Poly; 5] {
        std::array::from_fn(|j| std::array::from_fn(|i| mul(z[256 * j + i], scale as u32)))
    };
    let (c, c2) = (pick.c.map(reduce_signed), pick2.c.map(reduce_signed));
    let s = crate::algebra::from_responses(&polys(z), &c, &polys(z2), &c2)?;
    Some(s.iter().map(|p| p.map(|x| mldsa::ring::centre(x) as i64)).collect())
}

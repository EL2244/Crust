//! Plain Glaze request by request, as a coordinator sees it: the bytes of Table 2 of the specification, and the public
//! values that follow from them. Keys and coins are dealt. Places number the members of the signer set.
use crate::honest;
use crate::honest::Dealt;
use glaze::draw::Draw;
use glaze::key;
use glaze::params::{P, Row};
use glaze::session::{self, Abort, Group, Key, Signer};
use glaze::steer::{self, Pick};
use glaze_proof::Fp;
use harness::seed::Seeds;
use std::sync::Arc;

/// A dealt key with the stores of one signer set, and the source of all bytes of a play.
pub struct World {
    /// The public part.
    pub group: Arc<Group>,
    /// The stores, by place. A play reads those of corrupt parties, and its judge reads all.
    pub stores: Vec<Key>,
    /// The signer set.
    pub set: Vec<usize>,
    /// The source of seeds.
    pub seeds: Seeds,
}

/// A copy of a stored key, as a party loads it.
pub fn load(g: &Group, k: &Key) -> Key {
    let rest = key::Rest { x: k.tested.rest.x.clone(), scale: k.tested.rest.scale };
    let half = std::array::from_fn(|t| k.tested.kappa[t]);
    let tested = key::from_dealer(
        g.row(),
        g.derived(),
        rest,
        &half,
        k.tested.variances,
        k.tested.bound,
        glaze::list::VERSION,
    );
    Key {
        id: k.id,
        share: k.share.clone(),
        scale: k.scale,
        tested: tested.expect("a stored key loads"),
        pairs: k.pairs.clone(),
        set: k.set.clone(),
        group: k.group,
        list: None,
    }
}

impl World {
    /// A key at T of T on the row of Table 1.
    pub fn dealt(t: usize, seeds: Seeds) -> World {
        World::on_row(glaze::params::row(t, t).expect("a row"), seeds)
    }

    /// A key on a row with T = N.
    pub fn on_row(row: Row, seeds: Seeds) -> World {
        let deal =
            |s| glaze::dealer::any::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s));
        let (group, stores) = (0..8).find_map(|s| deal(s).ok()).expect("a key passes its check");
        World { group, stores, set: (0..row.t).collect(), seeds }
    }

    /// A key at T of N from the big deal, for the set of the first T parties, with secret pair keys and own keys.
    pub fn big(t: usize, n: usize, seeds: Seeds) -> World {
        let row = glaze::params::row(t, n).expect("a row");
        let first: [u8; 1] = seeds.get("deal", 0, 0);
        let deal = |s: u8| honest::big_key(row, first[0].wrapping_add(s), 4);
        let (group, mut stores) = (0..8).find_map(|s| deal(s).ok()).expect("a key passes its check");
        for k in stores.iter_mut() {
            let i = k.id;
            k.pairs = (0..n).map(|j| seeds.get("pair", i.min(j), i.max(j) as u64)).collect();
        }
        World { group, stores, set: (0..t).collect(), seeds }
    }

    /// The id and the dealt coins of a numbered pool.
    pub fn coins(&self, pool: u64, blocks: usize) -> ([u8; 32], Dealt) {
        let count = blocks * self.group.per_block();
        (
            self.seeds.get("id", 0, pool),
            honest::deal_coins(&self.seeds.get("coins", 0, pool), &self.group, count),
        )
    }

    /// A new process of the member at a place, on its store and these coins.
    pub fn process(&self, place: usize, id: &[u8; 32], coins: &Dealt) -> Signer {
        let mut s = Signer::new(self.group.clone(), load(&self.group, &self.stores[place]));
        s.take_coins(coins.coins(*id, &self.set, place));
        s
    }

    /// New processes of all members.
    pub fn processes(&self, id: &[u8; 32], coins: &Dealt) -> Vec<Signer> {
        (0..self.set.len()).map(|place| self.process(place, id, coins)).collect()
    }

    /// The bytes that the source of a place gives to a step at a numbered draw.
    pub fn bytes(&self, step: &str, place: usize, draw: u64) -> [u8; 32] {
        self.seeds.get(step, place, draw)
    }

    /// The sum of the first parts of the shares at these places, on the scale of the shares.
    pub fn first_parts(&self, places: impl Iterator<Item = usize>) -> Vec<[i64; 256]> {
        let mut sum = vec![[0; 256]; self.group.row().format.l()];
        for place in places {
            for (s, x) in sum.as_flattened_mut().iter_mut().zip(self.stores[place].share.as_flattened()) {
                *s += x;
            }
        }
        sum
    }

    /// An honest pool, with the numbered draw that each place takes at Pool1 and Pool5.
    pub fn pool(
        &self,
        s: &mut [Signer],
        id: &[u8; 32],
        blocks: usize,
        draw: impl Fn(usize) -> u64 + Sync,
    ) -> Result<Pool, Abort> {
        let start = start(id, &self.set, blocks);
        let first = each(s, |i, x| x.pool_start(&start, &self.bytes("pool", i, draw(i))))?;
        let secrets = each(s, |_, x| x.pool_echo(&first.concat()))?;
        let shares = each(s, |_, x| x.pool_toss(&secrets.concat()))?;
        let links = sum_links(&shares);
        let checks = each(s, |_, x| x.pool_link(&links))?;
        let commits = each(s, |i, x| x.pool_check(&checks.concat(), &self.bytes("check", i, draw(i))))?;
        let openings = each(s, |_, x| x.pool_settle(&commits.concat()))?;
        each(s, |_, x| x.pool_ready(&openings.concat()))?;
        Ok(Pool { id: *id, start, first, secrets, shares, links, checks, commits, openings })
    }

    /// One process on the recorded requests of a pool, up to the state ready.
    pub fn replay(&self, x: &mut Signer, place: usize, pool: &Pool, draw: u64) -> Result<(), Abort> {
        x.pool_start(&pool.start, &self.bytes("pool", place, draw))?;
        x.pool_echo(&pool.first.concat())?;
        x.pool_toss(&pool.secrets.concat())?;
        x.pool_link(&pool.links)?;
        x.pool_check(&pool.checks.concat(), &self.bytes("check", place, draw))?;
        x.pool_settle(&pool.commits.concat())?;
        x.pool_ready(&pool.openings.concat())
    }

    /// Commit, Reveal and Score on a block and an approved message, with the numbered draws of Commit and of Score.
    pub fn scored(
        &self,
        s: &mut [Signer],
        id: &[u8; 32],
        b: usize,
        message: &[u8],
        commit: impl Fn(usize) -> u64 + Sync,
        score: impl Fn(usize) -> u64 + Sync,
    ) -> Result<Scored, Abort> {
        let commits = each(s, |i, x| x.commit(&head(id, b), &self.bytes("commit", i, commit(i))))?;
        let (reveal, sums) = reveal(&self.group, id, b, message, &commits);
        let pads = each(s, |_, x| x.reveal(&reveal, message))?;
        let request = [head(id, b), pads.concat()].concat();
        let scores = each(s, |i, x| x.score(&request, &self.bytes("score", i, score(i))))?;
        let (id, message) = (*id, message.to_vec());
        Ok(Scored { id, b, message, commits, reveal, sums, pads, request, scores })
    }

    /// The picks of the attempts of a scored block, as the coordinator steers them.
    pub fn pick(&self, block: &Scored, k: usize) -> Option<Pick> {
        let pads: Vec<[u8; 32]> = block.pads.iter().map(|p| p[..].try_into().expect("32 bytes")).collect();
        let opened = session::open_sums(&self.group, &block.id, &self.set, block.b, &block.sums, &pads)?;
        let mu = glaze::fips::mu(self.group.public(), &block.message);
        steer::steer(self.group.steering(), &mu, &opened[k], self.set.len()).map(|p| *p)
    }

    /// The pick of attempt k and the request of Prove, if its scores sum into the window.
    pub fn call(&self, block: &Scored, k: usize) -> Option<(Pick, Vec<u8>)> {
        let sent: Vec<Fp> = block.scores.iter().map(|r| fp(&r[6 * k..])).collect();
        if !session::in_window(&self.group, &sent) {
            return None;
        }
        Some((self.pick(block, k)?, prove(&block.id, block.b, k, &sent)))
    }

    /// The first attempt that can be called.
    pub fn first_call(&self, block: &Scored) -> Option<(usize, Pick, Vec<u8>)> {
        (0..self.group.per_block())
            .find_map(|k| self.call(block, k).map(|(pick, request)| (k, pick, request)))
    }

    /// The seed of the toss, from the replies to Pool1 and the secrets.
    pub fn toss(&self, id: &[u8; 32], first: &[Vec<u8>], secrets: &[Vec<u8>]) -> [u8; 64] {
        let numbers: Vec<[u8; 2]> = self.set.iter().map(|&p| (p as u16).to_le_bytes()).collect();
        let mut parts: Vec<&[u8]> = vec![&self.group.public().tr, id];
        for i in 0..self.set.len() {
            parts.extend([&numbers[i][..], &first[i][..64], &first[i][64..128], &secrets[i][..]]);
        }
        digest("glaze/toss", &parts)
    }

    /// The masks of the response of a place toward the others, on a content and the number of an attempt in its pool,
    /// from the pair keys in their stores.
    pub fn masks(&self, place: usize, content: &[u8], number: usize) -> Vec<u32> {
        let (q, me) = (mldsa::Q as u128, self.set[place]);
        let mut sum = vec![0u32; 256 * self.group.row().format.l()];
        for other in (0..self.set.len()).filter(|&l| l != place) {
            let pair = &self.stores[other].pairs[me];
            let mut d = Draw::new("glaze/mask", &[pair, content, &(number as u64).to_le_bytes()]);
            for x in sum.iter_mut() {
                let mut y = [0u8; 16];
                d.fill(&mut y[..10]);
                let r = (u128::from_le_bytes(y) % q) as u32;
                *x = if other > place { mldsa::ring::add(*x, r) } else { mldsa::ring::sub(*x, r) };
            }
        }
        sum
    }
}

/// The requests and replies of a pool, by place.
pub struct Pool {
    /// The pool id.
    pub id: [u8; 32],
    /// The request of Pool1.
    pub start: Vec<u8>,
    /// Root, toss commit and check commit.
    pub first: Vec<Vec<u8>>,
    /// The secrets of the toss.
    pub secrets: Vec<Vec<u8>>,
    /// The shares of the links.
    pub shares: Vec<Vec<u8>>,
    /// The opened links.
    pub links: Vec<u8>,
    /// The secrets of the check.
    pub checks: Vec<Vec<u8>>,
    /// The commitments to the check shares.
    pub commits: Vec<Vec<u8>>,
    /// Check shares and salts.
    pub openings: Vec<Vec<u8>>,
}

/// The requests and replies of a block up to its scores.
pub struct Scored {
    /// The pool id.
    pub id: [u8; 32],
    /// The block.
    pub b: usize,
    /// The message.
    pub message: Vec<u8>,
    /// The replies to Commit.
    pub commits: Vec<Vec<u8>>,
    /// The request of Reveal.
    pub reveal: Vec<u8>,
    /// The padded sums in it.
    pub sums: Vec<u8>,
    /// The seeds of the pads.
    pub pads: Vec<Vec<u8>>,
    /// The request of Score.
    pub request: Vec<u8>,
    /// The sent scores.
    pub scores: Vec<Vec<u8>>,
}

/// One step at each process, side by side. It gives all replies or the first refusal.
pub fn each<R: Send>(
    s: &mut [Signer],
    step: impl Fn(usize, &mut Signer) -> Result<R, Abort> + Sync,
) -> Result<Vec<R>, Abort> {
    let step = &step;
    std::thread::scope(|scope| {
        let runs: Vec<_> = s.iter_mut().enumerate().map(|(i, x)| scope.spawn(move || step(i, x))).collect();
        runs.into_iter().map(|run| run.join().expect("a step ends")).collect()
    })
}

/// Prove and Answer at all processes: the replies to both.
#[allow(clippy::type_complexity)]
pub fn release(s: &mut [Signer], request: &[u8]) -> Result<(Vec<Vec<u8>>, Vec<Vec<u8>>), Abort> {
    let proofs = each(s, |_, x| x.prove(request))?;
    let responses = each(s, |i, x| x.answer(&answer(&request[..34], &proofs, i)))?;
    Ok((proofs, responses))
}

/// The signature from the responses, if the format passes.
pub fn combine(g: &Group, pick: &Pick, responses: &[Vec<u8>]) -> Option<Vec<u8>> {
    session::combine(g, pick, &responses.iter().map(|r| &r[..]).collect::<Vec<_>>())
}

/// The request of Pool1.
pub fn start(id: &[u8; 32], set: &[usize], blocks: usize) -> Vec<u8> {
    let numbers = [set.len()].into_iter().chain(set.iter().copied()).chain([blocks]);
    id.iter().copied().chain(numbers.flat_map(|x| (x as u16).to_le_bytes())).collect()
}

/// The opened links, from the shares.
pub fn sum_links(shares: &[Vec<u8>]) -> Vec<u8> {
    let parts: Vec<&[u8]> = shares.iter().map(|r| &r[..]).collect();
    session::sum_links(shares[0].len() / 24, &parts).expect("shares of links")
}

/// Pool id and block, which are the request of Commit and the start of each later request.
pub fn head(id: &[u8; 32], b: usize) -> Vec<u8> {
    [&id[..], &(b as u16).to_le_bytes()].concat()
}

/// The request of Reveal and the padded sums in it, from the replies to Commit.
pub fn reveal(g: &Group, id: &[u8; 32], b: usize, message: &[u8], commits: &[Vec<u8>]) -> (Vec<u8>, Vec<u8>) {
    let padded: Vec<&[u8]> = commits.iter().map(|r| &r[64..]).collect();
    let sums = session::sum_cells(g, &padded).expect("padded cells");
    let mut request = [&head(id, b)[..], &(message.len() as u32).to_le_bytes(), message].concat();
    commits.iter().for_each(|r| request.extend(&r[..64]));
    request.extend(&sums);
    (request, sums)
}

/// The request of Prove.
pub fn prove(id: &[u8; 32], b: usize, k: usize, scores: &[Fp]) -> Vec<u8> {
    let mut request = [&head(id, b)[..], &(k as u16).to_le_bytes()].concat();
    scores.iter().for_each(|x| request.extend(&x.to_u64().to_le_bytes()[..6]));
    request
}

/// The request of Answer to a place.
pub fn answer(head: &[u8], proofs: &[Vec<u8>], place: usize) -> Vec<u8> {
    let mut request = head.to_vec();
    for (_, p) in proofs.iter().enumerate().filter(|(l, _)| *l != place) {
        request.extend((p.len() as u32).to_le_bytes());
        request.extend(p);
    }
    request
}

/// lambda' of the links, from the seed of the toss.
pub fn lambda(toss: &[u8; 64]) -> [Fp; 4] {
    let mut d = Draw::new("glaze/link", &[toss]);
    std::array::from_fn(|_| Fp::new(d.below(P)))
}

/// A digest of the specification.
pub fn digest(label: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut out = [0; 64];
    Draw::new(label, parts).fill(&mut out);
    out
}

/// The field element in the first six bytes.
pub fn fp(bytes: &[u8]) -> Fp {
    let mut a = [0u8; 8];
    a[..6].copy_from_slice(&bytes[..6]);
    Fp::new(u64::from_le_bytes(a))
}

/// The values of a response, below q.
pub fn unpack(response: &[u8]) -> Vec<u32> {
    let bit = |i: usize| u32::from(response[i / 8] >> (i % 8) & 1);
    (0..response.len() * 8 / 23).map(|x| (0..23).map(|j| bit(23 * x + j) << j).sum()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_honest_run_signs_and_the_public_values_are_those_of_the_crate() {
        let w = World::dealt(8, Seeds::Fixed("attacks-glaze/plain"));
        let (id, mut coins) = w.coins(0, 1);
        honest::into_window(&mut coins);
        let mut s = w.processes(&id, &coins);
        let pool = w.pool(&mut s, &id, 1, |_| 0).unwrap();
        let l = lambda(&w.toss(&id, &pool.first, &pool.secrets));
        assert!(fp(&pool.shares[3]) == coins.shares[3][0].mu[0] + l[0] * coins.shares[3][0].e);
        let block = w.scored(&mut s, &id, 0, b"approved", |_| 0, |_| 0).unwrap();
        let (k, pick, request) = w.first_call(&block).unwrap();
        let (proofs, responses) = release(&mut s, &request).unwrap();
        let sig = combine(&w.group, &pick, &responses).unwrap();
        assert!(harness::stock::verifies(&w.group.public().pk, b"", b"approved", &sig));
        let (z, m) = (unpack(&responses[3]), w.masks(3, &proofs[3][..64], k));
        let bare = z.iter().zip(&m).map(|(&z, &m)| mldsa::ring::centre(mldsa::ring::sub(z, m)).abs());
        assert!(bare.max().unwrap() < 1 << 18);
        assert!(crate::forges(&w.group.public().pk, &w.first_parts(0..8)));
        assert!(!crate::forges(&w.group.public().pk, &w.first_parts(1..8)));
    }
}

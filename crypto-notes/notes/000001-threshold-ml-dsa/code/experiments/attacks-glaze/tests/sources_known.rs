//! A known source beside a known own key, with no repeat and no copy, at 8 of 8 (security/randomness-joint-test.md and
//! sections 7 and 11 of specs/glaze.md). The key is dealt, blocks have their full size and coins are those of the
//! engine. The engine is the one in the clear, whose shown values no move reads. Each call gets other bytes.
use attacks_glaze::plain::{Pool, World, answer, digest, each, fp, load, unpack};
use attacks_glaze::sources::{Desk, read, values};
use attacks_glaze::sources_known::{Fit, Reader};
use attacks_glaze::sources_uses::{APPROVED, judged, yes};
use attacks_glaze::{forges, report};
use glaze::session::{Coin, Key, Signer, group_digest};
use glaze_proof::Fp;
use harness::seed::Seeds;
use mldsa::ring::{add, centre, sub};
use moulin_mpc::engine::Plain;

const HIT: usize = 2;

fn world() -> World {
    World::dealt(8, Seeds::Fixed("attacks-glaze/known"))
}

/// An own key that is formed from public bytes.
fn public(w: &World, place: usize) -> [u8; 32] {
    digest("own", &[&w.group.public().pk, &[place as u8]])[..32].try_into().unwrap()
}

/// A hash of all pair keys, in the form of key generation, from the stores of the other parties.
fn from_pairs(w: &World, place: usize) -> [u8; 32] {
    let pairs = Vec::from_iter((0..8).filter(|&j| j != place).flat_map(|j| w.stores[j].pairs[place]));
    digest("own", &[&w.group.public().pk, &[place as u8], &pairs])[..32].try_into().unwrap()
}

struct Run {
    desk: Desk,
    bytes: Vec<[u8; 64]>,
    signers: Vec<Signer>,
    pool: Pool,
    /// For the judge.
    shares: Vec<Vec<Coin>>,
}

/// The engine and a pool of so many blocks.
fn run(w: &World, blocks: usize, number: u64) -> Run {
    let (desk, bytes) =
        (Desk::new(w, blocks), Vec::from_iter((0..8).map(|i| w.seeds.get("engine", i, number))));
    let mut session = desk.session::<Plain>(&Vec::from_iter(&w.stores), &bytes).unwrap();
    let shares = session.coins.iter_mut().map(read).collect();
    let mut signers =
        Vec::from_iter(w.stores.iter().map(|k| Signer::new(w.group.clone(), load(&w.group, k))));
    signers.iter_mut().zip(session.coins).for_each(|(s, coins)| s.take_coins(coins));
    let pool = w.pool(&mut signers, &session.id, blocks, |_| number).unwrap();
    Run { desk, bytes, signers, pool, shares }
}

/// The session again, on the known bytes and on keys that the reader makes from a deal of its own and these own keys.
/// It gives each E.
fn shadow(w: &World, r: &Run, own: impl Fn(usize) -> [u8; 32]) -> Vec<Fp> {
    let mut keys: Vec<Key> = World::dealt(8, Seeds::Fixed("attacks-glaze/shadow")).stores;
    keys.iter_mut().for_each(|k| (k.group, k.pairs[k.id]) = (group_digest(&w.group), own(k.id)));
    let mut session = r.desk.session::<Plain>(&Vec::from_iter(&keys), &r.bytes).unwrap();
    let shares = Vec::from_iter(session.coins.iter_mut().map(read));
    values(&shares).iter().map(|x| x.0).collect()
}

/// Seven cheaters and the honest party hit. With first, the coordinator computes each E and calls first attempts alone.
fn seven_cheaters(w: &World, own: [u8; 32], first: bool, blocks: usize, pools: u64) -> String {
    let (g, mut fit, mut later) = (&w.group, Fit::new(1), 0);
    for number in 0..pools {
        let mut r = run(w, blocks, number);
        let (reader, id) = (Reader::new(w, HIT, own, &r.pool, number), r.pool.id);
        let e = shadow(w, &r, |i| if i == HIT { own } else { w.stores[i].pairs[i] });
        let inside = |x: Fp| {
            (g.derived().level..g.derived().level + g.derived().window).contains(&(x.to_u64() as i64))
        };
        for b in (0..blocks).filter(|&b| !first || inside(e[b * g.per_block()])) {
            let draw = |_| 1_000 * number + b as u64;
            let block = w.scored(&mut r.signers, &id, b, APPROVED, draw, draw).unwrap();
            let Some((k, pick, request)) = w.first_call(&block).filter(|x| !first || x.0 == 0) else {
                continue;
            };
            let proofs = each(&mut r.signers, |_, x| x.prove(&request)).unwrap();
            let sent = unpack(&r.signers[HIT].answer(&answer(&request[..34], &proofs, HIT)).unwrap());
            let masks = w.masks(HIT, &proofs[HIT][..64], b * g.per_block() + k);
            let bare = |j: usize, i: usize| centre(sub(sent[256 * j + i], masks[256 * j + i])) as i64;
            let z = Vec::from_iter((0..5).map(|j| std::array::from_fn(|i| bare(j, i))));
            let Some(shown) = reader.open(b, &pick.c, &proofs[HIT]) else {
                return "the proof stays shut".into();
            };
            let Some(drawn) = reader.drawn(&block, k, draw(HIT), &shown, &z) else { continue };
            later += usize::from(k > 0);
            fit.add(g, &pick.c, &z, &[(shown, drawn)]);
            if let Some(end) = fit.solve().map(|x| judged(w, HIT, &x)).filter(|end| end.ends_with("yes")) {
                return format!("releases {}, on later attempts {later}, {end}", fit.releases);
            }
        }
    }
    format!("releases {}, no forgery", fit.releases)
}

/// The reader of the proof holds no store. The second line of each case also takes the own keys of seven cheaters.
#[test]
fn one_proof_and_the_engine() {
    let w = world();
    let mut r = run(&w, 3, 0);
    let (g, id) = (&w.group, r.pool.id);
    let mut blocks =
        (0..3).map(|b| w.scored(&mut r.signers, &id, b, APPROVED, |_| b as u64, |_| b as u64).unwrap());
    let (block, (k, pick, request)) = blocks.find_map(|x| w.first_call(&x).map(|call| (x, call))).unwrap();
    let (proofs, responses) = attacks_glaze::plain::release(&mut r.signers, &request).unwrap();
    let z = summed(&responses);
    let opens = "kappa yes, share of E yes, the latent gives the score yes";
    let read = ("read", w.stores[HIT].pairs[HIT], opens, "E of 36 of 36 attempts");
    let secret = ("secret", public(&w, HIT), "the proof stays shut", "E of 0 of 36 attempts");
    for (name, own, proof, engine) in [read, secret] {
        let reader = Reader::new(&w, HIT, own, &r.pool, 0);
        let outcome =
            reader.open(block.b, &pick.c, &proofs[HIT]).map_or("the proof stays shut".into(), |shown| {
                let latent = reader.drawn(&block, k, block.b as u64, &shown, &z).unwrap().latent;
                let kc = glaze::score::pad(&shown.kappa, &pick.c, g.derived().b).unwrap().0;
                let score =
                    glaze::score::in_units(glaze::score::padded(g.derived(), &kc, g.derived().b, &latent), 0)
                        >> 56;
                // The sent value less the share of E is the score, up to a dither of deviation 2^-14 nat.
                let gap = (fp(&block.scores[HIT][6 * k..]) - shown.e).centered() - score as i64;
                let near = gap.abs() < glaze::params::units_of_nats(glaze::fixed::ONE >> 11);
                let e = shown.e == r.shares[HIT][block.b * g.per_block() + k].e;
                let kappa = shown.kappa == w.stores[HIT].tested.kappa;
                format!(
                    "kappa {}, share of E {}, the latent gives the score {}",
                    yes(kappa),
                    yes(e),
                    yes(near)
                )
            });
        report(&format!("one proof and its release, own key {name}"), &outcome, proof);
        let e = shadow(&w, &r, |i| if i == HIT { own } else { w.stores[i].pairs[i] });
        let right = e.iter().zip(values(&r.shares)).filter(|(a, b)| **a == b.0).count();
        let outcome = format!("E of {right} of 36 attempts");
        report(&format!("the engine again, seven own keys and the last one {name}"), &outcome, engine);
    }
}

#[test]
fn an_own_key_from_pair_keys_at_eight_of_eight() {
    let mut w = world();
    let own = from_pairs(&w, HIT);
    report("dealt own key, any attempt", &seven_cheaters(&w, own, false, 3, 1), "the proof stays shut");
    w.stores[HIT].pairs[HIT] = own;
    report(
        "own key from pair keys, any attempt",
        &seven_cheaters(&w, own, false, 12, 4),
        "releases 12, on later attempts 11, share yes, forgery yes",
    );
}

#[test]
#[ignore = "under a minute on eight cores"]
fn an_own_key_from_public_bytes() {
    let mut w = world();
    let own = public(&w, HIT);
    w.stores[HIT].pairs[HIT] = own;
    report(
        "own key from public bytes, first attempts",
        &seven_cheaters(&w, own, true, 64, 5),
        "releases 12, on later attempts 0, share yes, forgery yes",
    );
}

/// The sum of the responses, in which the masks cancel.
fn summed(responses: &[Vec<u8>]) -> Vec<[i64; 256]> {
    let sum =
        responses.iter().map(|r| unpack(r)).reduce(|a, b| a.iter().zip(b).map(|(&a, b)| add(a, b)).collect());
    sum.unwrap().as_chunks().0.iter().map(|p: &[u32; 256]| p.map(|x| centre(x) as i64)).collect()
}

/// Nobody is corrupt, and the group signs under an honest coordinator. The reader sees the messages, and knows the
/// bytes and the own keys of all eight. Under a secret own key a proof stays shut, as above.
#[test]
#[ignore = "about two minutes on eight cores"]
fn all_sources_and_own_keys_known() {
    let mut w = world();
    (0..8).for_each(|i| w.stores[i].pairs[i] = public(&w, i));
    let (g, mut fit) = (&w.group, Fit::new(8));
    for number in 0..8 {
        let mut r = run(&w, 32, number);
        let (readers, id) =
            (Vec::from_iter((0..8).map(|i| Reader::new(&w, i, public(&w, i), &r.pool, number))), r.pool.id);
        for b in 0..32 {
            let draw = |_| 1_000 * number + b as u64;
            let block = w.scored(&mut r.signers, &id, b, APPROVED, draw, draw).unwrap();
            let Some((k, pick, request)) = w.first_call(&block) else { continue };
            let (proofs, responses) = attacks_glaze::plain::release(&mut r.signers, &request).unwrap();
            let z = summed(&responses);
            let one = |i: usize| {
                let shown = readers[i].open(b, &pick.c, &proofs[i])?;
                readers[i].drawn(&block, k, draw(i), &shown, &z).map(|drawn| (shown, drawn))
            };
            let Some(all) = (0..8).map(one).collect::<Option<Vec<_>>>() else { continue };
            fit.add(g, &pick.c, &z, &all);
            if let Some(key) = fit.solve().filter(|key| forges(&g.public().pk, key)) {
                let outcome = format!("releases {}, key {}", fit.releases, yes(key == w.first_parts(0..8)));
                return report("all eight known, forgery by a reader", &outcome, "releases 97, key yes");
            }
        }
    }
    report("all eight known, forgery by a reader", "none", "releases 97, key yes");
}

//! A share that arrives or loads changed, at 8 of 12 (specs/glaze.md, section 11, limit 4). The key comes from the big
//! deal with all 495 sets listed and checked. Parties 0 to 6 and the coordinator are corrupt and follow the steps.
//! Sessions are those of the crate, with its block size and proofs, on dealt coins. The coalition solves for all pieces
//! but the hidden one from its own shares, reads the messages of released attempts, and signs a message that nobody
//! approved.
use attacks_glaze::loads::*;
use attacks_glaze::plain::{World, load};
use glaze::draw::Draw;
use glaze::list;
use glaze::session::{self, Signer};
use harness::seed::Seeds;
use std::sync::OnceLock;

const CORRUPT: u32 = 0b111_1111;
const SEEDS: Seeds = Seeds::Fixed("attacks-glaze/loads-shares");

fn key() -> &'static (Deal, Pieces) {
    static KEY: OnceLock<(Deal, Pieces)> = OnceLock::new();
    KEY.get_or_init(|| {
        let deal = Deal::new([4, 104], SEEDS);
        let pieces = Pieces::solve(deal.row, CORRUPT, &|i, set| deal.share(i, set).clone());
        (deal, pieces)
    })
}

/// The set of k honest parties, 11 among them, and the first 8 - k corrupt ones.
fn with_honest(k: usize) -> u32 {
    ((1 << (8 - k)) - 1) | (((1 << k) - 1) << (12 - k))
}

/// The signers of a set, after a change of the stored shares. With a list each loads its entry by list::load, which
/// tests the digest. With none it forms its key by key::from_dealer, which reads rest and kappa alone, and at N > T
/// Pool1 tests only the size of the share.
fn signers(
    set: u32,
    listed: bool,
    change: &dyn Fn(usize, &mut Ints),
) -> Result<(World, Vec<Signer>), String> {
    let deal = &key().0;
    let (group, keys) = if listed {
        let (group, entries) = deal.listed(set);
        let load = |mut e: list::Entry| {
            change(e.id, &mut e.share);
            list::load(&session::group_digest(&group), &deal.list, e)
                .map_err(|e| format!("load refuses, {e:?}"))
        };
        let keys = entries.into_iter().map(load).collect::<Result<Vec<_>, _>>()?;
        (group, keys)
    } else {
        let (group, mut keys) = deal.plain(set);
        keys.iter_mut().for_each(|k| change(k.id, &mut k.share));
        let keys = keys.iter().map(|k| load(&group, k)).collect();
        (group, keys)
    };
    let s = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    Ok((World { group, stores: Vec::new(), set: members(set), seeds: SEEDS }, s))
}

/// The pair keys in the stores of the coalition.
fn own_pairs(honest: usize, other: usize) -> Option<[u8; 32]> {
    (CORRUPT >> other & 1 == 1).then(|| key().0.pairs[other][honest])
}

fn honest_places(w: &World) -> Vec<usize> {
    (0..8).filter(|&p| CORRUPT >> w.set[p] & 1 == 0).collect()
}

/// From the second part of the hidden piece modulo 3, 4 and 5 to the first part of the key.
fn key_from(residues: &[Ints]) -> Ints {
    let (public, known) = (key().0.public(), key().1.sum());
    let second = modulo_sixty(&residues[0][5..], &residues[1][5..], &residues[2][5..]);
    plus(&first_part(&public, &image_left(&public, &known), &second), 1, &known)
}

/// The outcome of three releases.
fn outcome(s1: &[[i64; 256]], signed: usize) -> String {
    format!("3 releases, {signed} signatures, {}", verdict(&key().0.public().pk, s1))
}

/// The judge's hidden piece.
fn hidden() -> Ints {
    let set = with_honest(1);
    plus(key().0.share(11, set), -1, &key().1.part(11, set)).iter().map(|p| p.map(|x| x / 60)).collect()
}

/// With k honest signers the sum of their responses holds (k - 1) / k of the hidden piece once the share of party 11
/// is zero.
fn zero_share(listed: bool, zero: bool) -> Result<String, String> {
    let (mut pool, mut residues, mut signed) = (100 * (2 * listed as u64 + zero as u64), Vec::new(), 0);
    for k in [3, 4, 5] {
        let set = with_honest(k);
        let (w, mut s) = signers(set, listed, &|i, share| {
            if i == 11 && zero {
                share.fill([0; 256]);
            }
        })?;
        let shown = release(&w, &mut s, &mut pool).map_err(|e| format!("{e:?}"))?;
        let honest = honest_places(&w);
        let others = honest.iter().map(|&p| w.set[p]).filter(|&i| i != 11 || !zero);
        let known = others.fold(vec![[0; 256]; 11], |sum, i| plus(&sum, 1, &key().1.part(i, set)));
        let z = shown.less(&shown.bare(&w.set, &honest, &own_pairs), &known, 60);
        let (public, part) = (&w.group.public(), (k as i64 - 1, k as i64));
        let t = image_left(public, &key().1.sum());
        residues.push(shown.residues(public, &z, &shown.images(&w.group, &honest), part, &t));
        signed += shown.signed as usize;
    }
    Ok(outcome(&key_from(&residues), signed))
}

#[test]
fn changed_a_share_that_loads_as_zero() {
    let words = |r: Result<String, String>| r.unwrap_or_else(|e| e);
    stored("zero share, no list", &words(zero_share(false, true)));
    stored("zero share, listed entry", &words(zero_share(true, true)));
    stored("true share, same reading", &words(zero_share(false, false)));
}

/// A carrier flips bits j to j + 2 of each value in the first part of a share, in two's complement as the digest of
/// an entry reads it. Beside seven cheaters the share is 60 s + a known part, and the change is 2^j times an odd number
/// of size under 8 whose signs are the old bits. 15 z shows a quarter of the change modulo 15. With no flip it shows
/// zero, which no candidate fits.
fn flipped_bits(listed: bool, flip: bool) -> Result<String, String> {
    let (mut pool, mut signed) = (1000 + 100 * (2 * listed as u64 + flip as u64), 0);
    let mut left: Vec<Vec<i64>> = vec![(-256..256).collect(); 1280];
    for (party, j) in [(9, 2), (10, 5), (11, 8)] {
        let set = CORRUPT | 1 << party;
        let (w, mut s) = signers(set, listed, &|i, share| {
            if i == party && flip {
                share[..5].as_flattened_mut().iter_mut().for_each(|x| *x ^= 7 << j);
            }
        })?;
        let shown = release(&w, &mut s, &mut pool).map_err(|e| format!("{e:?}"))?;
        let known = key().1.part(party, set);
        let z = shown.less(&shown.bare(&w.set, &[7], &own_pairs), &known, 60);
        let by = inverse_mod(&shown.c.map(|x| x << (j - 2)), 15);
        let lift = |p: &mldsa::Poly| p.map(|x| mldsa::ring::centre(mldsa::ring::mul(x, 15)) as i64);
        let change: Ints = z.iter().map(|p| times_mod(&lift(p), &by, 15)).collect();
        for (x, left) in left.iter_mut().enumerate() {
            let old = |s: i64| (60 * s + known[x / 256][x % 256]) >> j & 7;
            left.retain(|&s| (7 - 2 * old(s) - change[x / 256][x % 256]) % 15 == 0);
        }
        signed += shown.signed as usize;
    }
    let first = (0..5).map(|j| std::array::from_fn(|i| left[256 * j + i].first().copied().unwrap_or(0)));
    let first: Ints = first.collect();
    let single = left.iter().filter(|l| l.len() == 1).count();
    Ok(format!(
        "one candidate at {single} of 1280 values, {}",
        outcome(&plus(&first, 1, &key().1.sum()), signed)
    ))
}

#[test]
fn changed_a_share_with_flipped_bits() {
    let words = |r: Result<String, String>| r.unwrap_or_else(|e| e);
    stored("flipped bits, no list", &words(flipped_bits(false, true)));
    stored("flipped bits, listed entry", &words(flipped_bits(true, true)));
    stored("no flip, same reading", &words(flipped_bits(false, false)));
}

/// One release of party 11 beside seven cheaters, read as a response that holds 1 / k of the hidden piece. The known
/// part is that of the share for the set from.
fn alone(w: &World, s: &mut [Signer], pool: &mut u64, from: u32, k: i64) -> Result<(Ints, bool), String> {
    let shown = release(w, s, pool).map_err(|e| format!("the pool ends, {e:?}"))?;
    let z = shown.less(&shown.bare(&w.set, &[7], &own_pairs), &key().1.part(11, from), 60);
    let t = image_left(w.group.public(), &key().1.sum());
    Ok((shown.residues(w.group.public(), &z, &shown.images(&w.group, &[7]), (1, k), &t), shown.signed))
}

/// How party 11 comes to answer in the set of the cheaters with its share for a set of k honest parties.
#[derive(Clone, Copy, PartialEq)]
enum Mixed {
    /// The store holds that share under the name of this set, for a key with no list or with one.
    Share(bool),
    /// The signer holds the whole key of that set.
    Key,
    /// It does not.
    Not,
}

fn other_set(how: Mixed, k: usize, pool: &mut u64) -> Result<(Ints, bool), String> {
    let (set, from) = (with_honest(1), with_honest(k));
    let (w, mut s) = signers(set, how == Mixed::Share(true), &|i, share| {
        if i == 11 && matches!(how, Mixed::Share(_)) {
            share.clone_from(key().0.share(11, from));
        }
    })?;
    if how == Mixed::Key {
        s[7] = Signer::new(w.group.clone(), key().0.plain(from).1.pop().expect("the key of party 11"));
    }
    alone(&w, &mut s, pool, if how == Mixed::Not { set } else { from }, k as i64)
}

fn other_sets(how: Mixed, mut pool: u64) -> String {
    let run = |pool: &mut u64| -> Result<String, String> {
        let bits = agree(&other_set(how, 2, pool)?.0[..5], &hidden()[..5], 2);
        let read = [3, 4, 5].map(|k| other_set(how, k, pool)).into_iter().collect::<Result<Vec<_>, _>>()?;
        let (residues, signed): (Vec<_>, Vec<_>) = read.into_iter().unzip();
        let signed = signed.iter().filter(|&&x| x).count();
        Ok(format!("{bits} of 1280 bits modulo 2 from 1 release; {}", outcome(&key_from(&residues), signed)))
    };
    run(&mut pool).unwrap_or_else(|e| e)
}

#[test]
fn changed_a_share_for_another_set() {
    stored("share of another set, no list", &other_sets(Mixed::Share(false), 2000));
    stored("share of another set, listed entry", &other_sets(Mixed::Share(true), 2100));
    stored("share of this set, same reading", &other_sets(Mixed::Not, 2200));
}

#[test]
fn set_a_key_of_another_set_in_the_pool() {
    stored("key of another set", &other_sets(Mixed::Key, 2300));
}

/// Pair keys from a stream on public bytes, as the tests of glaze form them, pass all tests. The own keys stay secret.
/// The response of party 11 in a set of k honest parties then shows, and it holds 1 / k of the hidden piece.
fn public_pairs(public_keys: bool) -> String {
    let recipe = |i: usize, j: usize| {
        let (a, b) = (i.min(j) as u64, i.max(j) as u64);
        Draw::new("glaze/test-pairs", &[&[7], &a.to_le_bytes(), &b.to_le_bytes()]).key()
    };
    let (mut pool, mut residues, mut signed) = (3000 + 100 * public_keys as u64, Vec::new(), 0);
    for k in [3, 4, 5] {
        let set = with_honest(k);
        let (group, mut keys) = key().0.plain(set);
        for x in keys.iter_mut().filter(|_| public_keys) {
            let i = x.id;
            (0..12).filter(|&j| j != i).for_each(|j| x.pairs[j] = recipe(i, j));
        }
        let mut s: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
        let w = World { group, stores: Vec::new(), set: members(set), seeds: SEEDS };
        let shown = release(&w, &mut s, &mut pool).expect("all steps pass");
        let guess =
            |i, j| if public_keys { Some(recipe(i, j)) } else { own_pairs(i, j).or(Some(recipe(i, j))) };
        let z = shown.less(&shown.bare(&w.set, &[7], &guess), &key().1.part(11, set), 60);
        let t = image_left(w.group.public(), &key().1.sum());
        residues.push(shown.residues(w.group.public(), &z, &shown.images(&w.group, &[7]), (1, k as i64), &t));
        signed += shown.signed as usize;
    }
    outcome(&key_from(&residues), signed)
}

#[test]
fn pairs_from_public_bytes() {
    stored("pair keys from public bytes, 8 of 12", &public_pairs(true));
    stored("secret pair keys, 8 of 12, same reading", &public_pairs(false));
}

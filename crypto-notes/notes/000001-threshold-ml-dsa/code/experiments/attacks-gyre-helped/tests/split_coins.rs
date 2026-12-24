//! Split coins in key generation's batch of products (specification, sections 6 and 8). Setting B at 2 of 2 with one
//! corrupt helper, number 0, beside the coordinator. This batch runs after rho and t have opened, and the right
//! vector of its check holds Sigma = (8 s1, 16 A s1) alone. The coordinator gives each helper lists of its own for a
//! coin, through this helper's true points. If no echo stops it, each helper folds at coins of its own, and opens g
//! at a point of its own under one random chunk. With the corrupt point, each honest list gives 16 equations in s1
//! and the 16 values of the chunk. A split of the last coin alone gives at most 256 equations, since the last fold
//! has 16 entries. Key generation then fails and no holder reports the key, but rho and t have opened, so the key
//! counts in the game of the proof file. All steps are real, and the counts are those of elimination alone.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::algebra::from_transform;
use attacks_gyre_helped::judge::{key, report};
use gyre_helped::check::{lagrange_at, schedule};
use gyre_helped::engine::{Helper, Step as BatchStep};
use gyre_helped::ext::kem_key;
use gyre_helped::extension::{Ext, F11, F16};
use gyre_helped::field::{Q, add, inverse, mul, sub};
use gyre_helped::hash::{Digest, bytes_of, digest, short, stream, uniforms};
use gyre_helped::key::{N1, Public, poly_of, sigma};
use gyre_helped::keycircuit::KeyCircuit;
use gyre_helped::keygen::{Committee, Party, Step, first_message, relay};
use gyre_helped::links::Linking;
use gyre_helped::pack::{Geometry, point, weights};
use harness::seed::fixed;
use support::*;

const HOLDERS: usize = 2;
/// Each of the 256 products in the field of the locks takes 11 shows of 11 pairs.
const PAIRS: usize = HOLDERS * 256 * 121;

/// The coin whose lists the coordinator splits.
#[derive(Clone, Copy, PartialEq)]
enum Split {
    None,
    First,
    Last,
}

/// A helper's links and first batch, formed again from its seeds and the messages that it took. The crate's party
/// hides its points, so this gives the adversary those of the corrupt helper, and the judge those of a second one.
struct Shadow {
    me: usize,
    seed: [u8; 32],
    linking: Linking,
    keys: Vec<[u8; 32]>,
    circuit: Option<Helper<KeyCircuit>>,
}

impl Shadow {
    fn follow(&mut self, geo: &Geometry, run: &Digest, step: Step, incoming: &[u8]) {
        let task = short(b"gyre-helped/keygen-batch", &[run, b"circuit"]);
        match step {
            Step::Start => drop(self.linking.first().unwrap()),
            Step::Keys => drop(self.linking.second(incoming).unwrap()),
            Step::Ciphers => self.keys = self.linking.third(incoming).unwrap().run[..geo.m].to_vec(),
            Step::Deals => {
                let nonce = short(b"gyre-helped/nonce-seed", &[&self.seed, &task]);
                let keys = self.keys.clone();
                let mut helper = Helper::new(geo, self.me, keys, *run, task, &nonce, KeyCircuit::new());
                helper.round(geo, &task).unwrap();
                self.circuit = Some(helper);
            }
            Step::Circuit => drop(self.circuit.as_mut().unwrap().round(geo, incoming).unwrap()),
            _ => {}
        }
    }

    /// The helper's points of s1.
    fn s1(&self) -> Vec<u32> {
        let helper = self.circuit.as_ref().unwrap();
        assert!(helper.step() == BatchStep::Passed);
        helper.program().unwrap().s()[..N1].to_vec()
    }
}

/// What the adversary holds when the lists of the last opening arrive, with helper 0's points of s1.
struct Seen {
    public: Public,
    coins: Vec<Vec<F16>>,
    g: Vec<F16>,
    own: Vec<u32>,
}

/// Key generation up to this opening. It also gives helper 1's points of s1, for the judge.
fn run(m: usize, split: Split) -> Result<(Seen, Vec<u32>), String> {
    let c = Committee::setting_b(HOLDERS, 2, m, 1, 1, 1).unwrap();
    let (geo, n, task) = (c.geometry().unwrap(), c.parties(), [3u8; 32]);
    let own: Vec<[u8; 64]> = (0..n).map(|p| fixed("lasting", p as u64)).collect();
    let keys: Vec<Vec<u8>> = own.iter().map(kem_key).collect();
    let seed = |p: usize| -> [u8; 32] { fixed("fresh", p as u64) };
    let party = |p: usize| Party::new(&c, p, &task, keys.clone(), &own[p], &seed(p)).unwrap();
    let mut parties: Vec<Party> = (0..n).map(party).collect();
    let shape: Vec<u8> = c.shape().iter().flat_map(|x| (*x as u32).to_le_bytes()).chain([0]).collect();
    let listed = digest(b"gyre-helped/parties", &[&keys.concat()]);
    let name = digest(b"gyre-helped/keygen", &[&task, &shape, &listed]);
    let mut shadows = [0, 1].map(|me| {
        let linking = Linking::new(me, &name, keys.clone(), &own[me], &seed(me), &[0; 32]).unwrap();
        Shadow { me, seed: seed(me), linking, keys: Vec::new(), circuit: None }
    });
    let (folds, mut to) = (schedule(PAIRS).len(), first_message(&c, &task));
    let (mut opened, mut digests, mut coins) = (Vec::new(), vec![[0; 64]; m], vec![Vec::new(); m]);
    loop {
        let step = parties[0].step();
        shadows.iter_mut().for_each(|s| s.follow(&geo, &name, step, to[s.me].as_ref().unwrap()));
        let take = |p: usize, party: &mut Party| to[p].as_ref().map_or(Ok(Vec::new()), |x| party.round(x));
        let replies: Result<Vec<_>, _> = each(&mut parties, take).into_iter().collect();
        let when = format!("after {} of the {} coins of the batch of products", coins[0].len(), folds + 1);
        let replies = replies.map_err(|e| format!("refused {when} ({e:?})"))?;
        let (tag, products) = (replies[0][0], parties[0].step() == Step::Products);
        let lists = || Vec::from_iter(replies[..m].iter().map(|r| lanes_of(&r[1..])));
        let value = |lists: &[Vec<u32>], c: usize| geo.lanes(&Vec::from_iter(lists.iter().map(|l| l[c])))[0];
        if tag == 20 {
            // Lists under seals: the echo on a coin, then rho, then t.
            let lists = lists();
            opened.push(Vec::from_iter((0..lists[0].len()).map(|c| value(&lists, c))));
        }
        if products && tag == 4 && coins[0].len() == folds + 1 {
            let rho: Vec<u8> = opened[1].iter().map(|&b| b as u8).collect();
            let public = Public::new(&rho.try_into().unwrap(), &opened[2], &[0; 64], c.shape()).unwrap();
            let g = lists().iter().map(|list| F16::at(list, 16)).collect();
            return Ok((Seen { public, coins, g, own: shadows[0].s1() }, shadows[1].s1()));
        }
        to = relay(&c, &replies).unwrap();
        if !products {
            continue;
        }
        // The coordinator follows the digest of each helper, and so knows its coins.
        let index = coins[0].len();
        for j in 0..m {
            let sent = to[j].as_mut().unwrap();
            if tag == 1 {
                let task = short(b"gyre-helped/keygen-batch", &[&name, b"products"]);
                digests[j] = digest(b"gyre-helped/batch", &[&name, &task, sent]);
            }
            if tag == 4 && [(0, Split::First), (folds, Split::Last)].contains(&(index, split)) {
                let mut lists = lists_of(sent);
                (0..m).for_each(|a| lists[a][0] = add(lists[a][0], sub(point(a), point(j))));
                *sent = opening(&lists);
            }
            if tag == 3 || tag == 4 {
                digests[j] = digest(b"gyre-helped/common", &[&digests[j], sent]);
            }
            if tag == 4 {
                let lists = lists_of(sent);
                let lanes = bytes_of(&Vec::from_iter((0..16).map(|c| value(&lists, c))));
                let parts: [&[u8]; 3] = [&digests[j], &(index as u32).to_le_bytes(), &lanes];
                coins[j].push(F16::at(&uniforms(&mut stream(b"gyre-helped/coin", &parts), 16), 0));
            }
        }
    }
}

/// For the coins of one helper: the weight of the random chunk in g, and that of each value of Sigma.
fn weights_of(coins: &[F16]) -> (F16, Vec<[F16; 11]>) {
    let plan = schedule(PAIRS);
    let last = plan.len() - 1;
    let mut w = lagrange_at(&Vec::from_iter(0..=plan[last] as u32), coins[1 + last]);
    let chunk = w.remove(0);
    for f in (0..last).rev() {
        let at = lagrange_at(&Vec::from_iter(1..=16), coins[1 + f]);
        w = w.iter().flat_map(|above| at.iter().map(|x| above.times(*x))).collect();
    }
    // Pair i of show c of a product reads value c - i of the slot of Sigma, times 2 where the index wraps.
    let mut out = vec![[F16::ZERO; 11]; 256];
    for at in 0..PAIRS {
        let (p, c, i) = (at / 121 % 256, at / 11 % 11, at % 11);
        let j = (c + 11 - i) % 11;
        out[p][j] = out[p][j].plus(w[at].scale(if i > c { 2 } else { 1 }));
    }
    (chunk, out)
}

/// Rows in the 16 values of the chunk and the transform of s1, from the coordinator's view and helper 0's points.
fn equations(seen: &Seen) -> Vec<Vec<u32>> {
    let (a, own) = (&seen.public.stock().a, sigma(&seen.public, &seen.own));
    let known = |w: &[[F16; 11]], v: &[F11]| {
        (0..256 * 11).fold(F16::ZERO, |s, at| s.plus(w[at / 11][at % 11].scale(v[at / 11].0[at % 11])))
    };
    let mut all: Vec<usize> = (0..seen.g.len()).collect();
    let weighed = each(&mut all, |j, _| weights_of(&seen.coins[j]));
    // Helper 0 opened chunk_0 r_0 plus known terms, where r_0 is its point of the chunk.
    let (chunk0, part0) = (weighed[0].0, seen.g[0].minus(known(&weighed[0].1, &own)));
    let mut rows = Vec::new();
    for j in 1..seen.g.len() {
        // A point at helper j is u times the lane plus v times the point of helper 0. The row is scaled by chunk_0.
        let (uv, (chunk, w)) = (&weights(&[0, point(0)], &[point(j)])[0], &weighed[j]);
        let right =
            chunk0.times(seen.g[j].minus(known(w, &own).scale(uv[1]))).minus(chunk.times(part0).scale(uv[1]));
        let unit = |k: usize| Ext(std::array::from_fn(|i| (i == k) as u32));
        let mut columns: Vec<F16> = (0..16).map(|k| chunk.times(unit(k))).collect();
        for i in 0..5 {
            let rest = |p: usize| (0..6).fold(F16::ZERO, |s, r| s.plus(w[p][5 + r].scale(a.rows[r][i][p])));
            columns.extend((0..256).map(|p| w[p][i].scale(8).plus(rest(p).scale(16))));
        }
        let columns: Vec<F16> = columns.iter().map(|x| chunk0.times(*x).scale(uv[0])).collect();
        rows.extend((0..16).map(|k| columns.iter().map(|x| x.0[k]).chain([right.0[k]]).collect()));
    }
    rows
}

/// Elimination, column by column. It gives the rows whose pivots lie past the columns of the chunk, cut to s1.
fn on_s1(mut rows: Vec<Vec<u32>>) -> Vec<Vec<u32>> {
    let (mut rank, mut first) = (0, 0);
    for c in 0..16 + N1 {
        first = if c == 16 { rank } else { first };
        let Some(p) = (rank..rows.len()).find(|&r| rows[r][c] != 0) else { continue };
        rows.swap(rank, p);
        let by = inverse(rows[rank][c]);
        let pivot: Vec<u32> = rows[rank][c..].iter().map(|&v| mul(v, by)).collect();
        each(&mut rows, |_, row| {
            let f = u64::from(Q - row[c]);
            let less =
                |(v, p): (&mut u32, &u32)| *v = ((u64::from(*v) + f * u64::from(*p)) % u64::from(Q)) as u32;
            row[c..].iter_mut().zip(&pivot).for_each(less);
        });
        rows[rank][c..].copy_from_slice(&pivot);
        rank += 1;
    }
    rows[first..rank].iter().map(|row| row[16..].to_vec()).collect()
}

fn play(m: usize, split: Split) -> String {
    let (seen, second) = match run(m, split) {
        Ok(both) => both,
        Err(refusal) => return refusal,
    };
    let rows = on_s1(equations(&seen));
    if rows.len() == N1 {
        let hat: Vec<u32> = rows.iter().map(|row| row[N1]).collect();
        return key(seen.public.pk(), &from_transform(&hat)).into();
    }
    // The judge forms s1 from two points, and tests each equation on it.
    let value = |c: usize| through(&[point(0), point(1)], &[seen.own[c], second[c]], &[0])[0];
    let (s1, mut hat) = (Vec::from_iter((0..N1).map(value)), Vec::new());
    for i in 0..5 {
        let mut p = poly_of(&s1, i);
        mldsa::ring::ntt(&mut p);
        hat.extend(p);
    }
    let holds = |row: &&Vec<u32>| (0..N1).fold(0, |s, c| add(s, mul(row[c], hat[c]))) == row[N1];
    format!("{} independent equations on s1, of which {} hold", rows.len(), rows.iter().filter(holds).count())
}

const NONE: &str = "0 independent equations on s1, of which 0 hold";
const AT_FIRST: &str = "refused after 1 of the 5 coins of the batch of products (Echo)";
const AT_LAST: &str = "refused after 5 of the 5 coins of the batch of products (Echo)";

#[test]
fn seven_helpers() {
    report("7 helpers, common coins", &play(7, Split::None), NONE);
    report("7 helpers, the last coin split", &play(7, Split::Last), AT_LAST);
    report("7 helpers, the first coin split", &play(7, Split::First), AT_FIRST);
}

#[test]
#[ignore = "a longer play, which tools/variants.py runs"]
fn many_helpers() {
    report("82 helpers, common coins", &play(82, Split::None), NONE);
    report("82 helpers, the last coin split", &play(82, Split::Last), AT_LAST);
    report("81 helpers, the first coin split", &play(81, Split::First), AT_FIRST);
    report("82 helpers, the first coin split", &play(82, Split::First), AT_FIRST);
}

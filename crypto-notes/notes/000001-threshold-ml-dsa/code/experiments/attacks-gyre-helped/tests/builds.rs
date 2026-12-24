//! Builds that expand A or order the slots otherwise (specification, section 12), in setting B with h = 1. A key
//! reaches such a build by a load or by key generation, and both test the image. The files load-image.toml and
//! keygen-image.toml in variants drop these tests, and the plays then go on. Two plays are on builds with the same
//! image, which read stored or handed lists otherwise. They pass the test that they meet and give the key as built.
//! Holder 1 and the coordinator are corrupt, and in one play a helper too. Each lock of holder 1 gives 11 equations,
//! so elimination alone fixes 1,280 unknowns after 117 attempts on one approved message. For s1, which is short, this
//! count is no floor. Key generation, loads, hand-off and signing are real, and batches are dealt. The crate has one
//! build. Public data on another matrix stand for another expansion, and lists in another order for another reading
//! of them. support/loads.rs and the function joined say how the two images meet. Each play has a control in which
//! the builds are equal.
#[path = "support/loads.rs"]
mod loads;
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::algebra::{add_slot, empty_rows, from_transform, lock_rows, mix, solve};
use attacks_gyre_helped::dealer::Batch;
use attacks_gyre_helped::judge::{KEY, key, report};
use attacks_gyre_helped::lock::{Read, less, read, read_with};
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::extension::F11;
use gyre_helped::field::{Q, add, centre, inverse, mul, neg, of_signed, sub};
use gyre_helped::hand_off::pack_digits;
use gyre_helped::hash::digest;
use gyre_helped::key::{HelperKey, HolderKey, N1, N2, Public, V_E, inner, poly_of, sigma, vector};
use gyre_helped::keygen::{Committee, Step};
use gyre_helped::pack::{lane, point, weights};
use gyre_helped::sign::weight_of;
use gyre_helped::wire::{Reader, Writer};
use loads::{Build, REFUSED, load, on_other_matrix};
use mldsa::Poly;
use mldsa::ring::intt;
use support::{drive, first, fresh, handed, keys_of, lasting, links, list, name, same, seal, shape, start};
use support::{test_signature, test_signature_on};

const NOTHING: &str = "all equations read 0 = 0";

/// T of N holders, and m helpers of which one may be corrupt, on k lanes.
fn generate(t: usize, n: usize, m: usize, k: usize) -> Keys {
    Keys::generate(&Committee::setting_b(n, t, m, 1, k, k).unwrap(), "builds")
}

/// What holder 1 reads in lane 0 of each group of a batch, with the first T holders as signers. Signer j runs on the
/// public data data(j).
fn reads<'a>(keys: &Keys, mut batch: Batch, data: impl Fn(usize) -> &'a Public) -> Vec<Read> {
    let (public, count) = (&keys.public, batch.shown.len());
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let s: Vec<u32> = (0..public.threshold() as u32).collect();
    let mut out = Vec::new();
    for g in 0..count {
        let request = request(&mut signers, g as u32, &s, 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        out.push(read_with(public, &handed, (0, 0), &mut signers, &keys.holders[1], &data).unwrap());
    }
    out
}

/// The unknowns at the given columns, with zeros at all others, or the reason why there are none.
fn unknowns(rows: Vec<Vec<u32>>, columns: &[usize]) -> Result<Vec<u32>, String> {
    if rows.iter().flatten().all(|&v| v == 0) {
        return Err(NOTHING.into());
    }
    let cut = rows.iter().map(|r| columns.iter().chain([&N1]).map(|&c| r[c]).collect()).collect();
    let values = solve(cut, columns.len()).ok_or("the equations do not fix the unknowns")?;
    let mut out = vec![0; N1];
    columns.iter().zip(values).for_each(|(&c, v)| out[c] = v[0]);
    Ok(out)
}

/// The verdict on rows in all 1,280 values of the transform of s1.
fn verdict(keys: &Keys, rows: Vec<Vec<u32>>) -> Result<String, String> {
    Ok(key(keys.public.pk(), &from_transform(&unknowns(rows, &Vec::from_iter(0..N1))?)).into())
}

/// The outcome of a play, or the reason why it ends early.
fn told(play: Result<String, String>) -> String {
    play.unwrap_or_else(|why| why)
}

/// The named signers run on A', which differs from A in its first columns. A signer reads the matrix in round 2, where
/// it sends its share of x + 16 c A s1, so the excess is -<K, (0, 0, 16 c (A' - A) times the sum of their weighted
/// shares)>. It gives the first polynomials of this sum, as holder 1 finds them.
fn on_another_matrix(keys: &Keys, named: &[usize], columns: usize, batch: Batch) -> Result<Vec<u32>, String> {
    let other = on_other_matrix(&keys.public, columns);
    let (a, mut delta) = (&keys.public.stock().a, other.stock().a.clone());
    for (r, i, p) in (0..6).flat_map(|r| (0..5).flat_map(move |i| (0..256).map(move |p| (r, i, p)))) {
        delta.rows[r][i][p] = sub(delta.rows[r][i][p], a.rows[r][i][p]);
    }
    let mut rows = Vec::new();
    for got in reads(keys, batch, |j| if named.contains(&j) { &other } else { &keys.public }) {
        let mut eleven = empty_rows(got.excess);
        for p in 0..256 {
            add_slot(&mut eleven, keys.holders[1].k()[V_E + p].scale(neg(got.c_hat[p])), 0, &delta, p);
        }
        rows.extend(eleven);
    }
    let hat = unknowns(rows, &Vec::from_iter(0..256 * columns))?;
    Ok(from_transform(&hat)[..256 * columns].to_vec())
}

/// Keys at T of N, of which holder 0 loads its own under A'.
fn loaded_on_another_matrix(t: usize, n: usize, columns: usize) -> Result<Keys, String> {
    let mut keys = generate(t, n, 3, 1);
    let other = Build::of(&on_other_matrix(&keys.public, columns));
    load(&mut keys, &[0], &[], &other)?;
    Ok(keys)
}

#[test]
fn one_signer_on_another_matrix_and_its_share() {
    let play = |columns: usize, count: usize| {
        let (keys, weight) = (loaded_on_another_matrix(3, 5, columns)?, weight_of(&[0, 1, 2], 0));
        let found = on_another_matrix(&keys, &[0], columns, keys.dealt_batch("builds", count))?;
        let right = found.iter().zip(keys.holders[0].s1()).filter(|x| *x.0 == mul(weight, *x.1)).count();
        Ok(format!("{right} values of the share"))
    };
    report("3 of 5, all of A differs, 117 attempts", &told(play(5, 117)), REFUSED);
    report("3 of 5, one column differs, 24 attempts", &told(play(1, 24)), REFUSED);
    // Past the load, fewer equations than unknowns leave a share open, since it is uniform.
    report("3 of 5, one column differs, 23 attempts", &told(play(1, 23)), REFUSED);
    report("3 of 5, one matrix", &told(play(0, 2)), NOTHING);
}

/// At 2 of 3 the share of holder 0 and that of holder 1 make s1.
fn with_holder_1(keys: &Keys, columns: usize, count: usize) -> Result<String, String> {
    let part = on_another_matrix(keys, &[0], columns, keys.dealt_batch("builds", count))?;
    let own = |c: usize| mul(weight_of(&[0, 1], 1), keys.holders[1].s1()[c]);
    Ok(key(keys.public.pk(), &Vec::from_iter((0..N1).map(|c| add(part[c], own(c))))).into())
}

#[test]
fn one_signer_on_another_matrix_beside_corrupt_signers() {
    let play = |columns, count| with_holder_1(&loaded_on_another_matrix(2, 3, columns)?, columns, count);
    report("2 of 3, all of A differs, 117 attempts", &told(play(5, 117)), REFUSED);
    report("2 of 3, one matrix", &told(play(0, 2)), NOTHING);
}

/// All signers run the other build, and so do the helpers of the batch. The keys stem from the first build.
#[test]
fn an_upgrade_to_another_matrix() {
    let play = |columns: usize, count: usize| {
        let mut keys = generate(3, 5, 3, 1);
        let other = on_other_matrix(&keys.public, columns);
        load(&mut keys, &[0, 2], &[0, 1, 2], &Build::of(&other))?;
        let helpers = Keys { public: other, holders: Vec::new(), helpers: Vec::new() };
        let s1 = on_another_matrix(&keys, &[0, 1, 2], columns, helpers.dealt_batch("builds", count))?;
        Ok(key(keys.public.pk(), &s1).into())
    };
    report("3 of 5, all parties on another matrix, 117 attempts", &told(play(5, 117)), REFUSED);
    report("3 of 5, an upgrade to the same matrix", &told(play(0, 2)), NOTHING);
}

/// An order of the slots: the slot that stands at place p. Each order here is its own inverse, so a build that reads
/// a stored list in this order acts as the crate does on the list in this order. The other build keeps A as it is.
type Order = fn(usize) -> usize;
const SAME: Order = |p| p;
const REVERSE: Order = |p| 255 - p;
const BIT_REVERSAL: Order = |p| usize::from((p as u8).reverse_bits());

/// A list in the other order, after the given count of places that stand for no slot.
fn reorder(list: &[F11], head: usize, order: Order) -> Vec<F11> {
    list[..head].iter().copied().chain((0..256).map(|p| list[head + order(p)])).collect()
}

/// The named holders read their shares of each sigma_i in the first order, and their lock keys in the second.
fn holders_reorder(keys: &mut Keys, named: &[usize], (order, own): (Order, Order)) {
    for &j in named {
        let old = &keys.holders[j];
        let shares = old.sigma().iter().map(|s| reorder(s, 0, order)).collect();
        let (s1, k) = (old.s1().to_vec(), reorder(old.k(), V_E, own));
        let (holders, helpers) = (old.holders().to_vec(), old.helpers().to_vec());
        keys.holders[j] = HolderKey::from_parts(&keys.public, j, s1, shares, k, holders, helpers).unwrap();
    }
}

/// The adversary beside honest signers that all read in the other order: their shares of sigma_1 sum to K * Sigma less
/// the weighted share of holder 1.
fn beside_reordered_signers(keys: &Keys, order: Order, count: usize) -> Result<String, String> {
    let s = Vec::from_iter(0..keys.public.threshold() as u32);
    let (own, weight, mut rows) = (&keys.holders[1], weight_of(&s, 1), Vec::new());
    for got in reads(keys, keys.dealt_batch("builds", count), |_| &keys.public) {
        let moved: Poly = std::array::from_fn(|p| sub(got.c_hat[order(p)], got.c_hat[p]));
        let known = (0..256).fold(F11::ZERO, |s, p| s.plus(own.sigma()[1][p].scale(mul(weight, moved[p]))));
        rows.extend(lock_rows(&keys.public, own.k(), &moved, got.excess.plus(known)));
    }
    verdict(keys, rows)
}

#[test]
fn honest_signers_on_another_order() {
    let play = |t: usize, n: usize, order: Order, count: usize| {
        let mut keys = generate(t, n, 3, 1);
        let other = Build::in_order(&keys.public, order);
        holders_reorder(&mut keys, &[0, 2], (order, order));
        load(&mut keys, &[0, 2], &[], &other)?;
        beside_reordered_signers(&keys, order, count)
    };
    report("2 of 3, one signer reverses, 117 attempts", &told(play(2, 3, REVERSE, 117)), REFUSED);
    report("3 of 5, two signers reverse, 117 attempts", &told(play(3, 5, REVERSE, 117)), REFUSED);
    report("3 of 5, signers on one order", &told(play(3, 5, SAME, 2)), NOTHING);
}

/// The other build has the transforms of this one, and so its image, but reads the slots of a stored list from the
/// last to the first. The duty of such a build is to take another version byte.
#[test]
fn a_build_that_reads_the_stored_lists_from_their_end() {
    let play = |version: u8, order: Order, count: usize| {
        let mut keys = generate(2, 3, 3, 1);
        let other = Build { version, ..Build::of(&keys.public) };
        holders_reorder(&mut keys, &[0], (order, order));
        load(&mut keys, &[0], &[], &other)?;
        beside_reordered_signers(&keys, order, count)
    };
    report("2 of 3, stored lists reversed, 117 attempts", &told(play(1, REVERSE, 117)), KEY);
    report("2 of 3, stored lists reversed, another version byte", &told(play(2, REVERSE, 117)), REFUSED);
    report("2 of 3, stored lists in one order", &told(play(1, SAME, 2)), NOTHING);
}

/// A key generation at 2 of 3 in which holder 0, which is party 3, runs the other build. The last MACs to it are those
/// of helpers whose image differs from its own: a MAC that covers the image is formed on the other one, and one that
/// covers none stays. This is set-up, which reads the seeds of holder 0, and no move of the coordinator.
fn joined(other: impl Fn(&Public) -> Build) -> Result<Keys, String> {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let (listed, mut taken) = (list(&first(6)), Vec::<Vec<u8>>::new());
    let name = name(&c, &listed);
    let mut message = |p: usize, step: Step, bytes: Vec<u8>| {
        if p != 3 || step != Step::Final {
            taken.extend((p == 3).then(|| bytes.clone()));
            return bytes;
        }
        let pairs = links(3, &name, &listed, (&lasting(3), &fresh(3)), [&taken[1], &taken[2]]).unwrap();
        let (mut r, mut w) = (Reader::new(&bytes), Writer::new());
        let (rho, t, dg) = (r.short().unwrap(), r.values(N2).unwrap(), r.digest().unwrap());
        let public = Public::new(&rho, &t, &[0; 64], c.shape()).unwrap();
        let kid = digest(b"gyre-helped/kid", &[&name, &dg, &shape(&c), public.pk()]);
        w.bytes(&rho);
        w.values(&t);
        w.bytes(&dg);
        for a in 0..3 {
            let (points, masks) = (r.values(c.handed()).unwrap(), r.list(1 << 20).unwrap());
            let on = |build: Build| {
                let body = handed(&build.image, (&rho, &t), &points, &masks);
                seal(&pairs.lasting[a], &name, (a, 3), 3, &kid, &body)
            };
            let sent = r.short().unwrap();
            w.values(&points);
            w.values(&masks);
            w.bytes(&if sent == on(Build::of(&public)) { on(other(&public)) } else { sent });
        }
        w.finish()
    };
    let mut parties = start(&c, &first(6)).unwrap();
    drive(&c, &mut parties, &mut message, &mut same)?;
    Ok(keys_of(&mut parties))
}

/// A key of such a run fails its test signature, so each move also needs a user who skips the tests of section 12. The
/// last build has the image of this one and reads the handed shares of each sigma_i from their end. Its duty is to take
/// other labels.
#[test]
fn a_holder_on_another_build_joins_key_generation() {
    let matrix = |columns: usize, count: usize| {
        let keys = joined(|p| Build::of(&on_other_matrix(p, columns)))?;
        let other = on_other_matrix(&keys.public, columns);
        let test = test_signature_on(&keys, &[0, 1], |j| if j == 0 { &other } else { &keys.public });
        Ok(format!("{}; a test signature {test}", told(with_holder_1(&keys, columns, count))))
    };
    let order = |handed: Order, slots: Order, count: usize| {
        let mut keys = joined(|p| Build::in_order(p, slots))?;
        holders_reorder(&mut keys, &[0], (handed, slots));
        let test = test_signature(&keys, &[0, 1]);
        Ok(format!("{}; a test signature {test}", told(beside_reordered_signers(&keys, handed, count))))
    };
    let (refused, signs) =
        ("parties [3] refuse at Final (Echo)", format!("{NOTHING}; a test signature signs"));
    report("key generation, holder 0 on another matrix, 117 attempts", &told(matrix(5, 117)), refused);
    report("key generation, holder 0 on the same matrix", &told(matrix(0, 2)), &signs);
    report("key generation, holder 0 reverses, 117 attempts", &told(order(REVERSE, REVERSE, 117)), refused);
    report("key generation, holder 0 on the same order", &told(order(SAME, SAME, 2)), &signs);
    let fails = format!("{KEY}; a test signature fails");
    report("key generation, handed lists reversed, 117 attempts", &told(order(REVERSE, SAME, 117)), &fails);
}

/// The named helpers load their keys, and read their points of each K_i in the other order as they form the tags.
fn helpers_reorder(keys: &mut Keys, named: &[usize], order: Order) -> Result<(), String> {
    for &a in named {
        let old = &keys.helpers[a];
        let points = old.k().iter().map(|k| reorder(k, V_E, order)).collect();
        let (holders, peers) = (old.holders().to_vec(), old.peers().to_vec());
        keys.helpers[a] = HelperKey::from_parts(&keys.public, a, points, holders, peers).unwrap();
    }
    let other = Build::in_order(&keys.public, order);
    load(keys, &[], named, &other)
}

fn all_senders_reorder(order: Order, count: usize) -> Result<String, String> {
    let mut keys = generate(3, 5, 3, 1);
    helpers_reorder(&mut keys, &[0, 1, 2], order)?;
    // The adversary: the tag reads K in the other order, so the excess is <gap, seen - c * Sigma>.
    let gap = less(&reorder(keys.holders[1].k(), V_E, order), keys.holders[1].k());
    let mut rows = Vec::new();
    for got in reads(&keys, keys.dealt_batch("builds", count), |_| &keys.public) {
        rows.extend(lock_rows(&keys.public, &gap, &got.c_hat, inner(&gap, &got.seen).minus(got.excess)));
    }
    verdict(&keys, rows)
}

#[test]
fn all_senders_on_another_order() {
    report("3 of 5, all senders reverse, 117 attempts", &told(all_senders_reorder(REVERSE, 117)), REFUSED);
    report("3 of 5, senders on one order", &told(all_senders_reorder(SAME, 2)), NOTHING);
}

/// Honest helper 0 alone reads in the other order, and helper 1 is corrupt. The locks of all lanes are read. They give
/// the same equations, or the solver would refuse the spare rows.
fn one_sender_reorders(m: usize, k: usize, order: Order, groups: usize) -> Result<String, String> {
    let mut keys = generate(3, 5, m, k);
    helpers_reorder(&mut keys, &[0], order)?;
    let (public, mut batch) = (&keys.public, keys.dealt_batch("builds", groups));
    let (holder, helper) = (&keys.holders[1], &keys.helpers[1]);
    let own: Vec<_> = batch.groups[1].iter().map(|g| vector(&pack_digits(&g.e), &g.xi, &g.x)).collect();
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    // The adversary: k lanes and the point of helper 1 fix a polynomial of degree k, such as the level of K_1 and V0.
    let nodes: Vec<u32> = (0..k).map(lane).chain([point(1)]).collect();
    let to_0 = &weights(&nodes, &[point(0)])[0];
    let k_at_0 = mix(to_0, &[vec![holder.k().to_vec(); k], vec![helper.k()[1].clone()]].concat());
    let gap = less(&reorder(&k_at_0, V_E, order), &k_at_0);
    let named: Vec<u32> = (0..m as u32).collect();
    let to_lanes = weights(&Vec::from_iter((0..m).map(point)), &nodes[..k]);
    let mut rows = Vec::new();
    for g in 0..groups {
        let request = request(&mut signers, g as u32, &[0, 1, 2], k, &named);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let got: Vec<Read> =
            (0..k).map(|s| read(public, &handed, (0, s), &mut signers, holder).unwrap()).collect();
        let seen: Vec<_> = got.iter().map(|r| r.seen.clone()).chain([own[g].clone()]).collect();
        let c_hat = std::array::from_fn(|p| (0..k).fold(0, |x, s| add(x, mul(to_0[s], got[s].c_hat[p]))));
        for s in 0..k {
            // The excess of lane s is its weight of helper 0 times <gap, V0 at helper 0>.
            let y = inner(&gap, &mix(to_0, &seen)).minus(got[s].excess.scale(inverse(to_lanes[s][0])));
            rows.extend(lock_rows(public, &gap, &c_hat, y));
        }
    }
    verdict(&keys, rows)
}

#[test]
fn one_sender_on_another_order_beside_a_corrupt_helper() {
    report("3 helpers, one lane, 117 groups", &told(one_sender_reorders(3, 1, REVERSE, 117)), REFUSED);
    report("5 helpers, two lanes, 117 groups", &told(one_sender_reorders(5, 2, REVERSE, 117)), REFUSED);
    report("5 helpers, two lanes, one order", &told(one_sender_reorders(5, 2, SAME, 2)), NOTHING);
}

/// Reduces a basis by the algorithm of Lenstra, Lenstra and Lovasz.
fn reduce(b: &mut [Vec<i64>]) {
    let n = b.len();
    let dot = |x: &[f64], y: &[f64]| x.iter().zip(y).map(|(a, b)| a * b).sum::<f64>();
    let (mut star, mut mu, mut k) = (vec![Vec::new(); n], vec![vec![0.0; n]; n], 0);
    while k < n {
        let mut moved = true;
        while moved {
            let mut v: Vec<f64> = b[k].iter().map(|&x| x as f64).collect();
            for j in 0..k {
                mu[k][j] = dot(&v, &star[j]) / dot(&star[j], &star[j]);
                v.iter_mut().zip(&star[j]).for_each(|(x, y)| *x -= mu[k][j] * y);
            }
            (star[k], moved) = (v, false);
            for j in (0..k).rev() {
                let r = mu[k][j].round();
                if mu[k][j].abs() > 0.51 {
                    (0..b[k].len()).for_each(|c| b[k][c] -= r as i64 * b[j][c]);
                    (0..j).for_each(|l| mu[k][l] -= r * mu[j][l]);
                    moved = true;
                }
            }
        }
        let last = k.saturating_sub(1);
        if k > 0 && dot(&star[k], &star[k]) < (0.99 - mu[k][last].powi(2)) * dot(&star[last], &star[last]) {
            b.swap(k, last);
            k = last;
        } else {
            k += 1;
        }
    }
}

/// The short polynomial with a known transform at all slots but n kept ones. Its first n coefficients fix the kept
/// slots, and so the next 12, which gives a lattice of dimension n + 13 with one very short vector.
fn short_with(mut hat: Poly, kept: &[usize]) -> Poly {
    let n = kept.len();
    let back = |mut p: Poly| {
        intt(&mut p);
        p
    };
    let known = back(hat);
    let units: Vec<Poly> = kept.iter().map(|&u| back(std::array::from_fn(|p| u32::from(p == u)))).collect();
    let row = |j: usize| units.iter().map(|u| u[j]).chain((0..n).map(|i| u32::from(i == j))).collect();
    let to_slots = solve((0..n).map(row).collect(), n).unwrap();
    let through = |i: usize, j: usize| (0..n).fold(0, |x, u| add(x, mul(units[u][j], to_slots[u][i])));
    let mut basis = vec![vec![0; n + 13]; n + 13];
    for j in n..n + 12 {
        (0..n).for_each(|i| basis[i][j] = centre(through(i, j)));
        basis[j][j] = Q.into();
        basis[n + 12][j] = centre((0..n).fold(known[j], |x, i| sub(x, mul(through(i, j), known[i]))));
    }
    (0..n).for_each(|i| basis[i][i] = 1);
    basis[n + 12][n + 12] = 3;
    reduce(&mut basis);
    let sign = basis[0][n + 12] / 3;
    for u in 0..n {
        let term = |i: usize| mul(to_slots[u][i], sub(of_signed(sign * basis[0][i]), known[i]));
        hat[kept[u]] = (0..n).fold(0, |x, i| add(x, term(i)));
    }
    back(hat)
}

/// All parties run the crate on keys that a build with the other order has stored, so sigma_i pairs place p of K_i
/// with the slot of Sigma that stands there. One shift of all shares makes them so. With search off, the adversary
/// leaves zeros at the slots that the order keeps.
fn upgrade(order: Order, count: usize, search: bool) -> Result<String, String> {
    let mut keys = generate(3, 5, 3, 1);
    let big = sigma(&keys.public, &keys.secret());
    let stored = |key: &HolderKey| {
        let moved = |i: usize, p: usize| keys.holders[i].k()[V_E + p].times(big[order(p)].minus(big[p]));
        let share = |i: usize| (0..256).map(|p| key.sigma()[i][p].plus(moved(i, p))).collect();
        let (s1, k, shares) = (key.s1().to_vec(), key.k().to_vec(), (0..5).map(share).collect());
        let (holders, helpers) = (key.holders().to_vec(), key.helpers().to_vec());
        HolderKey::from_parts(&keys.public, key.me(), s1, shares, k, holders, helpers).unwrap()
    };
    keys.holders = keys.holders.iter().map(stored).collect();
    let other = Build::in_order(&keys.public, order);
    load(&mut keys, &[0, 2], &[0, 1, 2], &other)?;
    // The adversary: the excess is the sum of c_p K_p (Sigma at the slot that stood at p, less Sigma_p).
    let (k, a) = (keys.holders[1].k(), &keys.public.stock().a);
    let mut rows = Vec::new();
    for got in reads(&keys, keys.dealt_batch("builds", count), |_| &keys.public) {
        let mut eleven = empty_rows(got.excess);
        for p in 0..256 {
            add_slot(&mut eleven, k[V_E + p].scale(got.c_hat[p]), 8, a, order(p));
            add_slot(&mut eleven, k[V_E + p].scale(neg(got.c_hat[p])), 8, a, p);
        }
        rows.extend(eleven);
    }
    let kept: Vec<usize> = (0..256).filter(|&p| search && order(p) == p).collect();
    let hat = unknowns(rows, &Vec::from_iter((0..N1).filter(|c| order(c % 256) != c % 256)))?;
    let s1: Vec<u32> = (0..5).flat_map(|i| short_with(poly_of(&hat, i), &kept)).collect();
    Ok(key(keys.public.pk(), &s1).into())
}

#[test]
fn an_upgrade_to_bit_reversal_and_a_small_lattice() {
    assert_eq!((0..256).filter(|&p| BIT_REVERSAL(p) == p).count(), 16);
    let play = |order, count, search| told(upgrade(order, count, search));
    report("3 of 5, bit reversal, 110 attempts and the lattice", &play(BIT_REVERSAL, 110, true), REFUSED);
    report("3 of 5, bit reversal, 110 attempts and no lattice", &play(BIT_REVERSAL, 110, false), REFUSED);
    report("3 of 5, an upgrade to the same order", &play(SAME, 2, true), NOTHING);
}

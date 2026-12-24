//! Shared parts of the plays on keys on small groups: deals, what a coalition holds, the step from responses that show
//! a small fraction of c s_1 to the key, and a linear estimate of the key from ideal offsets. As in the tests of the
//! crates, each key takes the seed of the matrix that fits the stored file of the steering, and the play writes the pass
//! of that file itself.
use crate::joined::honest::keys::REDUCED;
use crate::joined::{Int, P, Q, Release, centred, desk, forges, power, release, times, unmask};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze_groups::class::Class;
use glaze_groups::copies::{Seeds, Source};
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Table};
use glaze_groups::sets;
use glaze_groups::shamir;
use glaze_groups::store::{Drawn, Store};
use glaze_joined::install;
use glaze_joined::keys::{Group, Key, List};
use std::sync::Arc;

/// The work on each item, side by side.
pub fn each<T: Sync, U: Send>(items: &[T], work: impl Fn(&T) -> U + Sync) -> Vec<U> {
    std::thread::scope(|scope| {
        let start = |x| {
            let (work, thread) = (&work, std::thread::Builder::new().stack_size(1 << 22));
            thread.spawn_scoped(scope, move || work(x)).expect("a thread")
        };
        let running: Vec<_> = items.iter().map(start).collect();
        running.into_iter().map(|t| t.join().expect("a thread ends")).collect()
    })
}

/// What a read of one store shows.
pub struct Held {
    /// The party.
    pub id: usize,
    /// Its pair keys.
    pub pairs: Vec<[u8; 32]>,
    /// Its seeds.
    pub seeds: Seeds,
    /// Its share.
    pub share: Vec<Int>,
}

/// A dealt key on one row for all sets, under the matrix that fits the stored file.
pub struct World {
    /// The row.
    pub row: u8,
    /// The stores.
    pub stores: Vec<Store>,
    /// The group, on blocks of one attempt and with no run of the test of the file.
    pub group: Arc<Group>,
}

impl World {
    /// The deal for this name of a committee on these bytes. If whole is set, the dealer checks all rests. Else only
    /// Keys checks those that it forms.
    pub fn deal(row: u8, name: u8, bytes: u8, whole: bool) -> Option<World> {
        let class = Class::of(&List::new(&[row], &[]).expect("a list")).expect("a class");
        let (did, fresh, parties) = ([name; 64], [bytes; 64], Vec::from_iter(0..class.n()));
        let deal = Deal::under(&class, &did, &fresh, [1; 32])?;
        let check = |&i: &usize| -> Option<Vec<rests::Pass>> {
            let table = deal.table(i).ok()?;
            rests::jobs(&class, i, 1).into_iter().map(|job| table.check(job).ok()).collect()
        };
        let stores = if whole {
            let passes: Option<Vec<_>> = each(&parties, check).into_iter().collect();
            deal.finish(&passes?.concat())?
        } else {
            deal.unchecked()?
        };
        let (record, listed) = (stores[0].record(), class.list().row(row).expect("a row"));
        let bd = install::kept_digest(&listed, &glaze::centred::digest(&[1; 32], REDUCED));
        let kept = glaze::centred::Passed { row, bd, pd: [0; 64] };
        let mut group = record.group(row, REDUCED, Some(kept)).expect("a group").0;
        group.row.core.per_block = 1;
        Some(World { row, stores, group: Arc::new(group) })
    }

    /// The class of the key.
    pub fn class(&self) -> &Class {
        self.stores[0].record().class()
    }

    /// sid and the salt.
    fn names(&self) -> [[u8; 64]; 2] {
        let bytes = self.stores[0].record().bytes();
        let at = bytes.len() - 736 * 8 - 160;
        [at, at + 64].map(|from| bytes[from..from + 64].try_into().expect("64 bytes"))
    }

    /// The public names of the draws.
    pub fn source(&self) -> Source {
        let [sid, salt] = self.names();
        Source::new(self.class(), &sid, &salt)
    }

    /// A copy of store i, through its bytes and the tests of a load.
    pub fn load(&self, i: usize) -> Store {
        Store::read(self.stores[i].record(), i, &self.stores[i].write()).expect("a store loads")
    }

    /// Reads of these stores.
    pub fn read(&self, parties: &[usize]) -> Vec<Held> {
        let one = |&id: &usize| {
            let mut store = self.load(id);
            let b = store.body();
            let seeds = Seeds { own: b.seeds.own.clone(), shared: b.seeds.shared.clone() };
            let share = b.share.iter().map(|x| x.map(i64::from)).collect();
            Held { id, pairs: b.pairs.clone(), seeds, share }
        };
        parties.iter().map(one).collect()
    }

    /// The tables of all parties, after the test on Drawn.
    pub fn tables(&self) -> Vec<Drawn<'_>> {
        each(&Vec::from_iter(&self.stores), |s| s.drawn().expect("a table"))
    }

    /// The keys of a set.
    pub fn keys(&self, tables: &[Drawn], set: &[usize]) -> Vec<Key> {
        each(set, |&i| tables[i].key(self.row, set).expect("a key"))
    }

    /// Releases of these keys, one for each block, on dealt coins that pass.
    pub fn releases(&self, keys: Vec<Key>, count: usize, label: &str) -> Vec<Release> {
        let mut d = desk(&self.group, keys, count, label, true);
        (0..count).filter_map(|b| release(&mut d, b, b"m")).collect()
    }

    /// s_1 from T shares, for judges and for the ideal offsets.
    pub fn truth(&self) -> Vec<Int> {
        at_zero(&self.read(&Vec::from_iter(0..self.class().t())))
    }

    /// "a forgery" if this vector signs for the stock verifiers.
    pub fn judged(&self, s1: Option<Vec<Int>>) -> &'static str {
        if s1.is_some_and(|s| forges(&self.group.public.pk, &s)) { "a forgery" } else { "no forgery" }
    }
}

/// The value at zero of the polynomial through these shares, centred.
pub fn at_zero(held: &[Held]) -> Vec<Int> {
    let set: Vec<usize> = held.iter().map(|h| h.id).collect();
    let weights: Vec<i64> = set.iter().map(|&i| i64::from(shamir::weight(&set, i, 0))).collect();
    let sum = |j: usize, c: usize| held.iter().zip(&weights).map(|(h, w)| h.share[j][c] * w).sum::<i64>();
    (0..7).map(|j| std::array::from_fn(|c| centred(sum(j, c), P))).collect()
}

/// The shares of T - 1 parties fix f up to s_1: f(x) = K(x) + L(x) s_1, where L is 1 at zero and vanishes on their
/// points. This gives K and L at the point of party j, modulo p'.
pub fn known(held: &[Held], j: usize) -> (Vec<Int>, i64) {
    let (x, points) = (j as i64 + 1, Vec::from_iter(held.iter().map(|h| h.id as i64 + 1)));
    let over = |a: i64, b: i64| a.rem_euclid(P) * power(b, P - 2, P) % P;
    let weight =
        |at: i64| points.iter().chain([&0]).filter(|&&y| y != at).fold(1, |w, y| over(w * (x - y), at - y));
    let weights: Vec<i64> = points.iter().map(|&at| weight(at)).collect();
    let sum = |p: usize, c: usize| held.iter().zip(&weights).map(|(h, w)| h.share[p][c] * w).sum::<i64>() % P;
    ((0..7).map(|p| std::array::from_fn(|c| sum(p, c))).collect(), weight(0))
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// The inverse of x modulo a small b.
fn unit(x: i64, b: i64) -> i64 {
    (1..b).find(|y| (x * y).rem_euclid(b) == 1).expect("a unit")
}

/// The weight of party j in a set times L at its point, in lowest terms. Cheaters inside the set cancel.
pub fn fraction(set: &[usize], cheaters: &[usize], j: usize) -> (i64, i64) {
    let (x, mut a, mut b) = (j as i64 + 1, 1, 1);
    for y in set.iter().filter(|k| **k != j && !cheaters.contains(k)).map(|&k| k as i64 + 1) {
        (a, b) = (a * y, b * (y - x));
    }
    for y in cheaters.iter().filter(|k| !set.contains(k)).map(|&k| k as i64 + 1) {
        (a, b) = (a * (y - x), b * y);
    }
    let d = gcd(a, b) * b.signum();
    (a / d, b / d)
}

/// The response of party j with the masks under these keys taken off.
pub fn bare(r: &Release, set: &[usize], j: usize, keys: &[(usize, [u8; 32])]) -> Vec<Int> {
    let mut z = r.responses[set.iter().position(|&i| i == j).expect("a member")].clone();
    keys.iter()
        .filter(|k| set.contains(&k.0))
        .for_each(|(other, key)| unmask(&mut z, &r.label, key, j, *other));
    z
}

/// The keys that the cheaters share with party j.
pub fn keys_with(held: &[Held], j: usize) -> Vec<(usize, [u8; 32])> {
    held.iter().map(|h| (h.id, h.pairs[j])).collect()
}

/// z less factor times c x, modulo p'.
pub fn less(z: &mut [Int], c: &Int, factor: i64, x: &[Int]) {
    for j in 0..z.len() {
        let cx = times(c, &x[j], P);
        (0..256).for_each(|i| z[j][i] = (z[j][i] - factor.rem_euclid(P) * cx[i]).rem_euclid(P));
    }
}

/// One release, as values z = noise + (a / b) c s modulo p', each with its a, for b a small power of an odd prime.
pub struct Look {
    /// The challenge.
    pub c: Int,
    /// The denominator.
    pub b: i64,
    /// The numerators and values.
    pub seen: Vec<(i64, Vec<Int>)>,
}

/// Polynomial j of s modulo b from the looks at this b, and the changes that the second guess of an equation makes,
/// each with the margin of the first guess. Since b z = b noise + a c s + k p', where k is -a c s / p' modulo b, the
/// nearest multiple of p' names c s modulo b. Of several releases the surest 256 independent equations serve.
fn modulo(looks: &[&Look], j: usize) -> Option<(Int, Vec<(f64, Int)>)> {
    let (b, mut rows) = (looks[0].b, Vec::new());
    let back = unit(P, b);
    for (look, i) in looks.iter().flat_map(|l| (0..256).map(move |i| (l, i))) {
        let miss = |a: i64, z: i64, r: i64| {
            centred(b * z + (a * r * back).rem_euclid(b) * P, b * P) as f64 / P as f64
        };
        let cost = |r: i64| look.seen.iter().map(|(a, z)| miss(*a, z[j][i], r).powi(2)).sum::<f64>();
        let mut costs: Vec<(f64, i64)> = (0..b).map(|r| (cost(r), r)).collect();
        costs.sort_by(|x, y| x.0.total_cmp(&y.0));
        let c = &look.c;
        let row: Vec<i64> =
            (0..256).map(|x| if i >= x { c[i - x] } else { -c[256 + i - x] }.rem_euclid(b)).collect();
        rows.push(((costs[1].0 - costs[0].0) / (b * b) as f64, costs[0].1, costs[1].1, row));
    }
    rows.sort_by(|x, y| y.0.total_cmp(&x.0));
    // Each kept row carries its combination of the chosen equations, so the end is the inverse of their matrix.
    let (mut kept, mut chosen) = (Vec::<(usize, Vec<i64>)>::new(), Vec::new());
    let take = |row: &mut Vec<i64>, at: usize, by: &[i64]| {
        let f = b - row[at];
        if f != b {
            row.iter_mut().zip(by).for_each(|(x, y)| *x = (*x + f * y) % b);
        }
    };
    for (margin, first, second, mut row) in rows {
        row.extend((0..256).map(|x| i64::from(x == kept.len())));
        kept.iter().for_each(|(at, by)| take(&mut row, *at, by));
        if let Some(at) = row[..256].iter().position(|&x| gcd(x, b) == 1) {
            let by = unit(row[at], b);
            row.iter_mut().for_each(|x| *x = *x * by % b);
            kept.iter_mut().for_each(|(_, other)| take(other, at, &row));
            kept.push((at, row));
            chosen.push((margin, first, second));
        }
    }
    if kept.len() < 256 {
        return None;
    }
    let solve = |value: &dyn Fn(usize, &[i64]) -> i64| {
        let mut out = [0; 256];
        kept.iter().for_each(|(at, row)| out[*at] = value(*at, &row[256..]).rem_euclid(b));
        out
    };
    let first = solve(&|_, row| row.iter().zip(&chosen).map(|(x, e)| x * e.1).sum());
    let change = |e: usize| (chosen[e].0, solve(&|_, row| row[e] * (chosen[e].2 - chosen[e].1)));
    Some((first, (0..256).map(change).collect()))
}

/// The first sum of x and at most depth of the changes that passes the test.
fn search<T: Clone>(
    x: &T,
    changes: &[T],
    depth: usize,
    add: &impl Fn(&T, &T) -> T,
    ok: &impl Fn(&T) -> bool,
) -> Option<T> {
    if depth == 0 {
        return ok(x).then(|| x.clone());
    }
    (0..changes.len()).find_map(|e| search(&add(x, &changes[e]), &changes[e + 1..], depth - 1, add, ok))
}

/// s_1 from looks. The residues join modulo the product m of the different denominators, which are coprime. Up to four
/// of the 30 least sure equations may be false, or any one beside two of the 12 least sure: a false one leaves a vector
/// that is not short. Then up to three of the 16 largest entries may lie beyond m / 2, which the public key decides.
pub fn key(looks: &[Look], public: &Public) -> Option<Vec<Int>> {
    let mut moduli: Vec<i64> = looks.iter().map(|l| l.b).collect();
    moduli.sort();
    moduli.dedup();
    let m: i64 = moduli.iter().product();
    let poly = |&j: &usize| {
        let (mut x, mut changes) = ([0; 256], Vec::new());
        for &b in &moduli {
            let unit = m / b * unit(m / b, b);
            let (first, more) = modulo(&Vec::from_iter(looks.iter().filter(|l| l.b == b)), j)?;
            (0..256).for_each(|i| x[i] = (x[i] + first[i] * unit) % m);
            changes.extend(more.into_iter().map(|(margin, d)| (margin, d.map(|y| y * unit % m))));
        }
        changes.sort_by(|x, y| x.0.total_cmp(&y.0));
        let changes: Vec<Int> = changes.iter().map(|x| x.1).collect();
        let add = |x: &Int, y: &Int| std::array::from_fn(|i| (x[i] + y[i]) % m);
        let short = |x: &Int| x.iter().map(|&y| centred(y, m).pow(2)).sum::<i64>() < 256 * m * m / 24;
        let among = |x: &Int, count: usize, most: usize| {
            (0..=most).find_map(|depth| search(x, &changes[..count], depth, &add, &short))
        };
        let found = among(&x, 30, 4).or_else(|| changes[12..].iter().find_map(|e| among(&add(&x, e), 12, 2)));
        found.map(|x| x.map(|y| centred(y, m)))
    };
    let s: Vec<Int> = each(&[0, 1, 2, 3, 4, 5, 6], poly).into_iter().collect::<Option<_>>()?;
    let image = |s: &[Int]| {
        let whole: Vec<Int> = s.iter().copied().chain([[0; 256]; 8]).collect();
        public.image(&whole).as_flattened().iter().map(|&x| i64::from(x)).collect::<Vec<i64>>()
    };
    let t = |x: usize| (i64::from(public.t1[x / 256][x % 256]) << 13) + public.t0[x / 256][x % 256];
    let mut places = Vec::from_iter(0..7 * 256);
    places.sort_by_key(|&x| -s[x / 256][x % 256].abs());
    // A state is s_1 followed by t less its image.
    let state = |s: &[Int], t: &dyn Fn(usize) -> i64| {
        let rest = image(s).into_iter().enumerate().map(|(x, y)| t(x) - y);
        s.as_flattened().iter().copied().chain(rest).collect::<Vec<i64>>()
    };
    let turn = |&x: &usize| {
        let mut d = vec![[0; 256]; 7];
        d[x / 256][x % 256] = -m * s[x / 256][x % 256].signum();
        state(&d, &|_| 0)
    };
    let turns: Vec<Vec<i64>> = places[..16].iter().map(turn).collect();
    let add = |x: &Vec<i64>, y: &Vec<i64>| x.iter().zip(y).map(|(a, b)| a + b).collect();
    let fits = |x: &Vec<i64>| x[1792..].iter().all(|&y| centred(y, Q).abs() < 1000);
    let found = (0..4).find_map(|depth| search(&state(&s, &t), &turns, depth, &add, &fits))?;
    Some(found[..1792].chunks(256).map(|x| x.try_into().expect("a polynomial")).collect())
}

/// The set of the honest parties named and all cheaters but those left out, rising.
pub fn set_of(honest: &[usize], cheaters: &[usize], out: &[usize]) -> Vec<usize> {
    let mut set: Vec<usize> =
        honest.iter().chain(cheaters.iter().filter(|c| !out.contains(c))).copied().collect();
    set.sort();
    set
}

/// The look at the two honest signers of a release, with the masks under these keys taken off.
pub fn both(
    r: &Release,
    set: &[usize],
    held: &[Held],
    pair: [usize; 2],
    keys: [&[(usize, [u8; 32])]; 2],
) -> Look {
    let cheaters: Vec<usize> = held.iter().map(|h| h.id).collect();
    let look = |e: usize| {
        let (j, a) = (pair[e], fraction(set, &cheaters, pair[e]).0);
        let mut z = bare(r, set, j, keys[e]);
        less(&mut z, &r.c, i64::from(shamir::weight(set, j, 0)), &known(held, j).0);
        (a, z)
    };
    Look { c: r.c, b: fraction(set, &cheaters, pair[0]).1, seen: vec![look(0), look(1)] }
}

/// The solution of a x = y for a positive definite matrix.
fn solved(mut a: Vec<Vec<f64>>, mut y: Vec<f64>) -> Vec<f64> {
    for k in 0..y.len() {
        let (top, at) = (a[k].clone(), y[k]);
        for r in (0..y.len()).filter(|&r| r != k) {
            let f = a[r][k] / top[k];
            a[r].iter_mut().zip(&top).for_each(|(x, t)| *x -= f * t);
            y[r] -= f * at;
        }
    }
    (0..y.len()).map(|k| y[k] / a[k][k]).collect()
}

/// What a coalition holds beside its stores.
pub enum Leak {
    /// Nothing.
    Nothing,
    /// The root of a group.
    Root(u32, [u8; 64]),
    /// The rest of a party in a set.
    Rest(usize, u32, Vec<Int>),
}

impl World {
    /// The root of a set of h parties, from its seed alone.
    pub fn root_of(&self, group: u32, seed: &[u8; 32]) -> Leak {
        let (class, i, mut root) = (self.class(), group.trailing_zeros() as usize, [0; 64]);
        let seeds = Seeds { own: Box::new([0; 32]), shared: vec![*seed; class.seeds()] };
        self.source().root(i, &seeds, group, &mut root);
        Leak::Root(group, root)
    }

    /// Ideal: D s less the rests of its members, for each set of T. The mean of many releases of a set tends to this.
    pub fn offsets(&self) -> Vec<(u32, Vec<Int>)> {
        let (class, source, s) = (self.class(), self.source(), self.truth());
        let all = self.read(&Vec::from_iter(0..class.n()));
        let tables: Vec<Table> =
            all.iter().map(|h| Table::new(&source, h.id, &h.seeds).expect("a table")).collect();
        let offset = |&set: &u32| {
            let rests =
                Vec::from_iter(sets::members(set).iter().map(|&i| tables[i].rest(set).expect("a rest")));
            let sum = |j: usize, c: usize| rests.iter().map(|r| r.x[j][c]).sum::<i64>();
            (set, (0..7).map(|j| std::array::from_fn(|c| class.scale() * s[j][c] - sum(j, c))).collect())
        };
        sets::subsets(sets::all(class.n()), class.t()).iter().map(offset).collect()
    }

    /// The best linear estimate of s_1 from the offsets, the stores of a coalition and a leak, and its variance in units
    /// of the squared width. Each hidden copy and the sum of the noises of the parts are the unknowns. An offset
    /// carries the rounding of the honest rests. The further variances are those of the model if each honest signer
    /// blurs each offset by one of the variances in blurs.
    pub fn estimate(
        &self,
        offsets: &[(u32, Vec<Int>)],
        held: &[Held],
        leak: &Leak,
        blurs: &[f64],
    ) -> (Vec<Int>, Vec<f64>) {
        let (class, source, salt) = (self.class(), self.source(), self.names()[1]);
        let (n, m, scale) = (class.n(), class.m(), class.scale() as f64);
        let root = |window: u32| match (held.iter().find(|h| window >> h.id & 1 == 1), leak) {
            (Some(h), _) => {
                let mut out = [0; 64];
                source.root(h.id, &h.seeds, window, &mut out);
                Some(out)
            }
            (None, Leak::Root(group, root)) if *group == window => Some(*root),
            _ => None,
        };
        let (mut seen, mut hidden) = (Vec::new(), Vec::new());
        let shapes = Vec::from_iter((1..=m).map(|size| class.shape(class.steps(size))));
        for z in (1..=m).flat_map(|size| sets::subsets(sets::all(n), size)) {
            let shape = &shapes[z.count_ones() as usize - 1];
            for window in sets::windows(z, class.h()) {
                let Some(root) = root(window) else {
                    hidden.push((z, window));
                    continue;
                };
                let names = [z, window].map(|x| u64::from(x).to_le_bytes());
                let mut d = Draw::new("glaze-groups/copy", &[&salt, &names[0], &names[1], &root]);
                let (mut blocks, mut copy) = (vec![[0u8; 136]; shape.blocks()], vec![[0; 256]; 15]);
                blocks.iter_mut().for_each(|b| d.fill(b));
                let (one, two) = copy.split_at_mut(7);
                assert!(shape.sample(&blocks, one, two));
                seen.push((z, window, copy));
            }
        }
        let (table, unit) = (class.weights(class.t()).expect("weights"), (class.kappa_bar() << 29) as f64);
        let honest = held.iter().fold(sets::all(n), |all, h| all ^ 1 << h.id);
        // The weight of a copy in the rests of these members of a set.
        let weight = |(z, window): (u32, u32), set: u32, who: u32| {
            let (size, j) = (z.count_ones() as usize, (z & set).count_ones() as usize);
            let counts = j >= 1 && (j == 1 || size <= class.small());
            if counts {
                table[size - 1][j - 1] as f64 / unit * f64::from((window & who).count_ones())
            } else {
                0.0
            }
        };
        let single = |(z, _): (u32, u32)| if z.count_ones() == 1 { 1.0 / (32 * m) as f64 } else { 0.0 };
        let sum = |of: &dyn Fn((u32, u32)) -> f64| {
            let (used, mut out) = (seen.iter().map(|c| (of((c.0, c.1)), &c.2)), vec![0.0; 1792]);
            for (w, copy) in used.filter(|x| x.0 != 0.0) {
                (0..1792).for_each(|x| out[x] += w * f64::from(copy[x / 256][x % 256]));
            }
            out
        };
        let tables: Vec<Table> =
            held.iter().map(|h| Table::new(&source, h.id, &h.seeds).expect("a table")).collect();
        let row = |(set, offset): &(u32, Vec<Int>)| {
            let (who, mut value) =
                (set & honest, sum(&|c| weight(c, *set, set & honest) - scale * single(c)));
            (0..1792).for_each(|x| value[x] += offset[x / 256][x % 256] as f64);
            for (_, table) in held.iter().zip(&tables).filter(|(h, _)| set >> h.id & 1 == 1) {
                let rest = table.rest(*set).expect("a rest");
                (0..1792).for_each(|x| value[x] += rest.x[x / 256][x % 256] as f64);
            }
            let form = hidden.iter().map(|&c| scale * single(c) - weight(c, *set, who)).chain([scale]);
            (Vec::from_iter(form), f64::from(who.count_ones()), value)
        };
        let (base, mut rows) = (sum(&single), each(offsets, row));
        if let Leak::Rest(i, set, rest) = leak {
            let mut value = sum(&|c| -weight(c, *set, 1 << i));
            (0..1792).for_each(|x| value[x] += rest[x / 256][x % 256] as f64);
            let form = hidden.iter().map(|&c| weight(c, *set, 1 << i)).chain([0.0]);
            // The model takes this rounding as independent of the one in the offset of its set.
            rows.push((Vec::from_iter(form), 1.0, value));
        }
        let steps = hidden.iter().map(|c| class.steps(c.0.count_ones() as usize)[0] as f64);
        let prior = Vec::from_iter(steps.chain([n as f64 * (8.0 + 1.0 / 12.0)]));
        let aim = Vec::from_iter(hidden.iter().map(|&c| single(c)).chain([1.0]));
        let dot = |a: &[f64], b: &[f64]| (0..a.len()).map(|k| a[k] * prior[k] * b[k]).sum::<f64>();
        let (with, width) =
            (Vec::from_iter(rows.iter().map(|r| dot(&r.0, &aim))), self.group.row.core.widths[0] as f64);
        let fit = |blur: f64| {
            let noise = |r: usize| {
                rows[r].1 * (1.0 / 12.0 + if r < offsets.len() { blur * scale * scale } else { 0.0 })
            };
            let entry =
                |r: usize, k: usize| dot(&rows[r].0, &rows[k].0) + if r == k { noise(r) } else { 0.0 };
            let line = |r: usize| (0..rows.len()).map(|k| entry(r, k)).collect();
            let w = solved((0..rows.len()).map(line).collect(), with.clone());
            let left = dot(&aim, &aim) - with.iter().zip(&w).map(|(a, b)| a * b).sum::<f64>();
            (w, left * 1e6 / (width * width))
        };
        let (w, left) = fit(0.0);
        let value =
            |x: usize| (base[x] + rows.iter().zip(&w).map(|(r, w)| w * r.2[x]).sum::<f64>()).round() as i64;
        let s1 = (0..7).map(|j| std::array::from_fn(|c| value(256 * j + c))).collect();
        (s1, [left].into_iter().chain(blurs.iter().map(|&b| fit(b).1)).collect())
    }
}

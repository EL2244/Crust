//! The assumptions (Z), (S) and (C), and the facts (G1) to (G4), on the sixteen circuits.
use crate::common::*;
use crate::view::{corners, stop, Job};
use prover::block::*;
use prover::cx::{Cx, Mode};
use prover::field::F;
use prover::fold::Folder;
use prover::hash::compress64;
use prover::matrix::{Circuit, Table};
use prover::node::{Claim, Dims, Frames, Inputs, Object, Oracle, Provers};
use prover::wide::triple;
use std::collections::{HashMap, HashSet};

fn columns(c: &Circuit) -> HashSet<u32> {
    let mut o = HashSet::new();
    (0..32).for_each(|s| c.entries(s, |_, col, _| _ = o.insert(col)));
    o
}
/// The constraints of a circuit, each as the list of its entries.
fn constraints(c: &Circuit) -> Vec<Vec<(usize, u32, [u64; 3])>> {
    let mut o: HashMap<(usize, usize), Vec<_>> = HashMap::new();
    for s in 0..32 {
        c.entries(s, |r, col, v| o.entry((if s < 3 { 0 } else { s.min(4) }, r)).or_default().push((s, col, v.0)));
    }
    o.into_values().collect()
}
/// Runs the frame alone, that is, all but the app. Returns its table, its matrices and places if set up, and the tests
/// on values.
fn frame(
    f: &Frames,
    mode: Mode,
    id: u64,
    inp: &Inputs,
    oracle: &mut dyn Oracle,
) -> (Table, Option<Circuit>, Vec<u32>, bool) {
    let mut c = Cx::new(mode, &f.spec(id).shape);
    f.frame(&mut c, id, inp, oracle);
    let (ok, places) = (c.ok, std::mem::take(&mut c.trace.places));
    let (t, m) = c.finish(id);
    (t, m, places, ok)
}
fn blank(f: &Frames, id: u64) -> Circuit {
    f.setup(id).0.finish(id).1.unwrap()
}
/// True values of the claims, and random messages in the fold.
struct Junk<'a>(Folder<'a>, Rng);
impl Oracle for Junk<'_> {
    fn value(&mut self, c: &Claim) -> F {
        self.0.value(c)
    }
    fn fold(&mut self, d: Dims, _: &[Claim], _: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        (0..d.point()).for_each(|_| _ = round([F::at(&self.1.words(3)), F::at(&self.1.words(3))]));
        F::at(&self.1.words(3))
    }
}

/// Prints lines of counts, and their sums when dropped.
#[derive(Default)]
struct Lines(Vec<usize>);
impl Lines {
    fn put(&mut self, name: &str, v: &[usize]) {
        println!("{name:>5}: {v:?}");
        self.0.resize(v.len(), 0);
        self.0.iter_mut().zip(v).for_each(|(s, x)| *s += x);
    }
}
impl Drop for Lines {
    fn drop(&mut self) {
        println!("  all: {:?}", self.0);
    }
}

fn zone(c: &Chain) {
    println!("(Z): lowest block read, entries and matrices in use");
    for id in c.ids(true) {
        let (m, mut low, mut n) = (&c.circuits[&id], u32::MAX, [0; 32]);
        (0..32).for_each(|s| m.entries(s, |_, col, _| (low, n[s]) = (low.min(col >> 8), n[s] + 1)));
        println!("{:>5}: {low}, {}, {}", c.name(id), n.iter().sum::<usize>(), n.iter().filter(|x| **x > 0).count());
    }
    println!("ones in the bit matrices: {}", narrow().col.iter().map(|x| x.len()).sum::<usize>());
}

fn draws(c: &Chain, frames: &HashMap<u64, Circuit>) {
    println!(
        "\n(S): words that change with the fold draws, those of them that the app wrote; constraints that read them, those of"
    );
    println!(
        "them outside the frame; failing constraints over 12 draws; failing constraints under random fold messages"
    );
    let mut rng = Rng::new(10, 0);
    for id in c.ids(true).into_iter().filter(|id| !c.frames().spec(*id).slots.is_empty()) {
        let (s, m) = (c.of(id, 1)[0], &c.circuits[&id]);
        let app = c.sys.relations.filling(&s.wit);
        let n = c.draws(id, &mut rng).len();
        // random draws; all zero; all ones; and the key, the shift or the salt of the commitment zero
        let mut all: Vec<Vec<u64>> = (0..10).map(|_| rng.words(n)).chain([vec![0; n], vec![!0; n]]).collect();
        [n - 23..n - 12, n - 12..n - 8, n - 8..n].into_iter().zip(&mut all).for_each(|(r, d)| d[r].fill(0));
        let tables: Vec<_> = all.iter().map(|d| c.table(s, &app, d, None)).collect();
        let bad = par(&tables, |t| failures(m, &t.0) + !t.2 as usize).iter().sum::<usize>();
        let full: Vec<Table> = tables.iter().map(|t| filled(&m.sh, &t.0)).collect();
        let moved: HashSet<u32> =
            columns(m).into_iter().filter(|x| full.iter().any(|t| t.get(*x) != full[0].get(*x))).collect();
        let (mut cx, mut own) = (Cx::new(Mode::Witness, &m.sh), HashSet::new());
        _ = app.fill_seen(&mut cx, &mut |x| _ = own.insert(x));
        let known: HashSet<_> = constraints(&frames[&id]).into_iter().collect();
        let reading: Vec<_> = constraints(m).into_iter().filter(|r| r.iter().any(|e| moved.contains(&e.1))).collect();
        let inp = Inputs { key: c.key(), children: &s.kids(), root: s.wit.out, trapdoor: None, coins: &all[5] };
        let junk = frame(
            c.frames(),
            Mode::Witness,
            id,
            &inp,
            &mut Junk(Folder::new(&c.sys.proofs.registry), Rng::new(11, id)),
        );
        let outside = reading.iter().filter(|r| !known.contains(*r)).count();
        let (mine, wrong) = (moved.intersection(&own).count(), failures(&frames[&id], &junk.0));
        println!("{:>5}: {}, {mine}; {}, {outside}; {bad}; {wrong}", c.name(id), moved.len(), reading.len());
    }
}

fn honest(c: &Chain) {
    println!(
        "\n(C), (G3), (G4) on the chain's steps: tables, failing constraints, words read by a constraint that the filler changes,"
    );
    println!("carry words read in one table, carry words read that are above 3");
    let (mut rng, mut lines) = (Rng::new(12, 0), Lines::default());
    for id in c.ids(false) {
        let (m, mut tables) = (&c.circuits[&id], vec![]);
        let steps = c.of(id, if m.sh.wide() { 2 } else { 20 });
        for s in &steps {
            let app = c.sys.relations.filling(&s.wit);
            let n = if m.sh.wide() { 1 } else { 20usize.div_ceil(steps.len()) };
            tables
                .extend((0..n).map(|_| c.table(s, &app, &if m.sh.zk { c.draws(id, &mut rng) } else { vec![] }, None)));
        }
        let read = columns(m);
        let carries: Vec<u32> = read.iter().copied().filter(|x| !m.sh.wide() && (x & 255) as usize == J_CO).collect();
        let r = par(&tables, |(t, _, ok)| {
            let full = filled(&m.sh, t);
            let changed = read.iter().filter(|x| t.get(**x) != full.get(**x)).count();
            [failures(m, t) + !ok as usize, changed, carries.iter().filter(|x| t.get(**x) > 3).count()]
        });
        let sum = |i: usize| r.iter().map(|x| x[i]).sum::<usize>();
        lines.put(c.name(id), &[tables.len(), sum(0), sum(1), carries.len(), sum(2)]);
    }
}

/// The prover's own test of its table against plain evaluation, on tables with one word changed.
fn guard(c: &Chain) {
    println!(
        "\nthe prover's test of its table, with one bit of one outer word changed: tables, refused, disagreements with plain evaluation"
    );
    let (mut rng, mut lines) = (Rng::new(13, 0), Lines::default());
    for id in c.ids(true) {
        let (s, m) = (c.of(id, 1)[0], &c.circuits[&id]);
        let job = Job::new(c, c.table(s, &c.sys.relations.filling(&s.wit), &c.draws(id, &mut rng), None));
        let places: Vec<_> =
            (0..40).map(|_| (256 * (64 + rng.below(3904)) + 166 + rng.below(42), rng.below(64))).collect();
        let r = par(&places, |&(x, i)| {
            let mut job = job.clone();
            job.table.set(x as u32, job.table.get(x as u32) ^ 1 << i);
            (refuses(&job), failures(m, &job.table) > 0)
        });
        lines.put(c.name(id), &[r.len(), r.iter().filter(|x| x.0).count(), r.iter().filter(|x| x.0 != x.1).count()]);
    }
}

/// The app's data with one bit changed.
fn data(c: &Chain) {
    println!(
        "\nthe app's data with one bit changed: inputs, passing the app's tests on values, of these failing a constraint,"
    );
    println!("and disagreements of the prover's test of its table with plain evaluation");
    let (mut rng, mut lines) = (Rng::new(20, 0), Lines::default());
    for id in c.ids(true).into_iter().filter(|id| !c.of(*id, 1)[0].wit.parts.is_empty()) {
        let mut one = || {
            let mut s = c.of(id, 1)[0].clone();
            let n = rng.below(s.wit.parts.len());
            let v = &mut s.wit.parts[n].1;
            match (rng.below(3), rng.word() as usize) {
                (0, i) if !v.n.is_empty() => {
                    let n = v.n.len();
                    v.n[i % n] ^= 1
                }
                (1, i) if !v.b.is_empty() => {
                    let n = v.b.len();
                    v.b[i % n] ^= true
                }
                (_, i) => {
                    let n = v.w.len();
                    v.w[i % n][0] ^= 1
                }
            }
            c.table(&s, &c.sys.relations.filling(&s.wit), &c.draws(id, &mut rng), None)
        };
        let jobs: Vec<Job> = (0..40).map(|_| one()).filter(|t| t.2).map(|t| Job::new(c, t)).collect();
        let m = &c.circuits[&id];
        let r = par(&jobs, |j| (refuses(j), failures(m, &j.table) > 0));
        lines
            .put(c.name(id), &[40, r.len(), r.iter().filter(|x| x.1).count(), r.iter().filter(|x| x.0 != x.1).count()]);
    }
}
/// Whether the prover refuses its table. The challenge z = 0 stops the attempt soon after that test.
fn refuses(job: &Job) -> bool {
    Wired::new(0).with(Z, F::ZERO).run(false, || job.random(&mut Rng::new(0, 0))).0 == Err(prover::prove::Stop::Invalid)
}

/// Children proved at corner and bad challenges, past the stops, in every narrow circuit that takes them.
fn wired(c: &Chain) {
    println!(
        "\n(C) with wired challenges: children made, accepted by Check, of these at challenges where the prover stops;"
    );
    println!("frames run on them with corner values in the fold, failing tests on values, failing constraints");
    let (mut rng, f, reg) = (Rng::new(14, 0), c.frames(), &c.sys.proofs.registry);
    let parents: Vec<u64> =
        c.ids(false).into_iter().filter(|id| !c.shape(*id).wide() && !f.spec(*id).slots.is_empty()).collect();
    let laid: HashMap<u64, Circuit> =
        parents.iter().copied().zip(par(&parents, |id| Wired::new(0).run(false, || blank(f, *id)).0)).collect();
    let mut lines = Lines::default();
    for id in c.ids(true).into_iter().chain([18]) {
        let s = c.of(id, 1)[0];
        let made =
            c.table(s, &c.sys.relations.filling(&s.wit), &if id == 18 { vec![] } else { c.draws(id, &mut rng) }, None);
        let set = |i: u64| {
            let (mut w, mut rng) = (
                if id == 18 { Wired { ground: true, ..Wired::new(i) } } else { corners(i, 12, false) },
                Rng::new(15, i),
            );
            for s in 1..150 {
                corner(&mut rng, if i % 3 == 0 { 4 } else { 12 }).into_iter().for_each(|x| w.put(true, s, 0, x));
                // the wide circuit's challenges are not named here, and its ground words must stay zero
                corner(&mut rng, 200)
                    .into_iter()
                    .filter(|x| id == 18 && x.is_zero())
                    .for_each(|x| w.put(false, s, 0, x));
            }
            w
        };
        let sets: Vec<Wired> = (0..30).map(|i| set(100 * id + i)).collect();
        let kids: Vec<Option<Object>> = if id == 18 {
            let prove = |w: &Wired| w.run(true, || c.sys.proofs.prove(id, made.0.clone(), None, 0).ok()).0;
            sets.iter().map(|w| prove(w).map(|proof| Object { proof, ..made.1.clone() })).collect()
        } else {
            let job = Job::new(c, made);
            par(&sets, |w| {
                w.run(true, || job.random(&mut Rng::new(16, w.seed)).ok())
                    .0
                    .map(|proof| Object { proof, ..job.object.clone() })
            })
        };
        let key = c.key();
        let check = |w: &Wired, a: &Object| w.run(false, || f.check(&key, a, &mut Folder::values(reg))).0;
        let good: Vec<_> =
            sets.iter().zip(&kids).filter_map(|(w, a)| Some((w, a.as_ref().filter(|a| check(w, a))?))).collect();
        let runs: Vec<_> = good
            .iter()
            .flat_map(|x| parents.iter().filter(|p| f.spec(**p).slots[0].contains(&id)).map(move |p| (*x, *p)))
            .collect();
        let r = par(&runs, |&((w, a), p)| {
            let s = f.spec(p);
            // with zero pads, the fold's point is its challenges
            let mut coins = Rng::new(17, w.seed).words(if s.shape.zk { f.dims(s.iota).coins() } else { 23 });
            let n = coins.len() - 23;
            coins[..n].fill(0);
            let inp = Inputs { key, children: &vec![a; s.slots.len()], root: a.out, trapdoor: None, coins: &coins };
            let t = w.run(false, || frame(f, Mode::Witness, p, &inp, &mut Folder::new(reg))).0;
            [!t.3 as usize, failures(&laid[&p], &t.0)]
        });
        let bad = good.iter().filter(|x| id != 18 && stop(x.0).is_some()).count();
        let sum = |i: usize| r.iter().map(|x| x[i]).sum::<usize>();
        lines.put(c.name(id), &[sets.len(), good.len(), bad, r.len(), sum(0), sum(1)]);
    }
}

fn layout(c: &Chain, frames: &HashMap<u64, Circuit>) {
    println!(
        "\n(G1), (G2): set-up against the prover on the same input (real, one word changed, junk): pairs, passing the tests on"
    );
    println!("values, other matrices, other tables; places that the frame writes twice, or shares with the app");
    let (f, reg, key, mut lines) = (c.frames(), &c.sys.proofs.registry, c.key(), Lines::default());
    for id in c.ids(false) {
        let (s, spec) = (c.of(id, 1)[0], f.spec(id));
        let (kids, root) = (&s.children, s.wit.out);
        let runs: Vec<u64> = (0..if spec.shape.wide() { 3 } else { 60 }).collect();
        let r = par(&runs, |&i| {
            let (mut rng, mut kids) = (Rng::new(18, 100 * id + i), kids.clone());
            for (a, ids) in kids.iter_mut().zip(&spec.slots) {
                let part = [&mut a.proof[..], &mut a.acc, &mut a.out].into_iter().nth(rng.below(3)).unwrap();
                if i % 3 == 1 {
                    part[rng.below(part.len())] ^= 1 << rng.below(64);
                }
                if i % 3 == 2 {
                    (a.id, a.rank, a.out) =
                        (ids[rng.below(ids.len())], rng.word() >> (rng.below(2) * 62), rng.digest());
                    let n = a.proof.len() - rng.below(2) * 1000;
                    (a.acc, a.proof) = (rng.words(a.acc.len()), rng.words(n));
                }
            }
            let coins = rng.words(f.dims(spec.iota).coins());
            let trapdoor = (spec.trap && i % 4 == 3).then(|| (rng.digest(), rng.digest()));
            let inp = Inputs { key, children: &kids.iter().collect::<Vec<_>>(), root, trapdoor, coins: &coins };
            let [a, b] = [Mode::Setup, Mode::Witness].map(|m| frame(f, m, id, &inp, &mut Folder::new(reg)));
            let (m, twice) = (a.1.unwrap(), a.2.len() - a.2.iter().collect::<HashSet<_>>().len());
            (
                [
                    b.3 as usize,
                    (m.rep != frames[&id].rep || m.top != frames[&id].top) as usize,
                    (a.0.w != b.0.w || a.3 != b.3) as usize,
                    twice,
                ],
                a.2,
            )
        });
        let (mut cx, mut own) = (Cx::new(Mode::Witness, &spec.shape), HashSet::new());
        _ = c.sys.relations.filling(&s.wit).fill_seen(&mut cx, &mut |x| _ = own.insert(x));
        let sum = |i: usize| r.iter().map(|x| x.0[i]).sum::<usize>();
        let both = r[0].1.iter().filter(|x| own.contains(x)).count();
        lines.put(spec.name, &[r.len(), sum(0), sum(1), sum(2), sum(3), both]);
    }
}

/// Random blocks with random control bits, and cur made to match what they select.
fn filler(wide: bool) {
    let (n, st, mut o) = (12800, 208, vec![0; 32 * RW]);
    let mut z = Rng::new(19, 0).words(n * st);
    let call = |b: &[u64]| {
        compress64(
            b[J_K..][..4].try_into().unwrap(),
            b[J_M..][..8].try_into().unwrap(),
            b[J_T],
            b[J_LF] & 0xff_0000_00ff,
        )
    };
    for (u, b) in z.chunks_mut(st).enumerate() {
        b[J_LF] = b[J_LF] & !(0x81 << CTL) | ((u % 8 > 0) as u64) << CTL;
        if u % 8 == 1 {
            b[J_LF] = b[J_LF] & !(0x7e << CTL) | 1 << 63;
            let h = call(b)[1];
            b[J_CUR..J_CUR + 4].copy_from_slice(&h);
        }
        for w in 0..12 {
            if b[J_LF] >> (CTL + 1 + w / 2) & 1 == 1 {
                b[selected(w)] = b[J_CUR + w % 4];
            }
        }
    }
    if wide {
        z.chunks_mut(st).for_each(triple::fill);
    } else {
        z.chunks_mut(16 * st).for_each(|w| trace16(w, st, &mut o));
    }
    let wrong = |b: &&[u64]| {
        let s = b[J_X] as u128 + b[J_Y] as u128 + (b[J_CO] >> 1) as u128;
        let adds =
            b[J_X] ^ b[J_Y] ^ b[J_C] == s as u64 && b[J_CO] & 1 == (s >> 64) as u64 && b[J_AND] == b[J_X] & b[J_Y];
        let (on, h) = (b[J_LF] >> CTL & 1 == 1, call(b));
        on && b[J_OUT..J_OUT + 4] != h[0] || if wide { on && b[190..194] != h[1] } else { !adds }
    };
    let (bad, wrong) = (bit_failures(&z, st, wide), z.chunks(st).filter(wrong).count());
    println!(
        "\n(G3), {}: of {n} filled blocks, {bad} fail a bit constraint and {wrong} have a wrong output",
        ["narrow", "wide"][wide as usize]
    );
    println!("a zero block fails {}", bit_failures(&[0; 208], st, wide) > 0);
    let mut rng = Rng::new(19, 1);
    z.chunks_mut(st).for_each(|b| {
        b[[rng.below(166), J_OUT + rng.below(4), 190 + rng.below(3)][rng.below(3)]] ^= 1 << rng.below(64)
    });
    println!("control, one bit of a derived word changed in each: {} fail", bit_failures(&z, st, wide));
}

pub fn main(c: &Chain) {
    let ids = c.ids(false);
    let f = c.frames();
    let frames: HashMap<u64, Circuit> = ids.iter().copied().zip(par(&ids, |id| blank(f, *id))).collect();
    zone(c);
    draws(c, &frames);
    honest(c);
    guard(c);
    data(c);
    wired(c);
    layout(c, &frames);
    filler(false);
    filler(true);
}

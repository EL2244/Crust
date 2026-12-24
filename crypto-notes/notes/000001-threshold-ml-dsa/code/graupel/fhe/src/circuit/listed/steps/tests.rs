//! One block on a uniform table: the load, each call and the read-out bounds against the model.
use super::*;
use crate::memory::Buffer;
use crate::table::RowKind;
use crate::testing::{Rng, basis_at};
use crate::weights::{NONCE_FACTOR, Weights, inverse, nonce_weights, roots, weights};

/// The error of double precision that a comparison of bounds allows. The engine's own slack is 2^-30.
const CLOSE: f64 = 1.0 + 1.0 / (1u64 << 36) as f64;
const ROTATE_BY_ONE: Move = [5, 0, 0, 0];
const ROTATE_BY_16: Move = [449, 0, 0, 0];

/// The values at all slots 256 (20 z + q) + a, from the coefficients and the two roots that the model names.
fn slot_values(x: &[i64], eps: &[usize]) -> Vec<Slot> {
    let powers = |w: Slot, n: usize| Vec::from_iter((0..n).map(|e| w.pow(e as u128)));
    let (point, zeta) =
        (powers(Slot(0, 119_875_402_435), 512), powers(Slot(258_881_275_476, 296_689_102_883), 385));
    // Rows with equal coefficients are evaluated once.
    let mut groups: HashMap<&[i64], Vec<usize>> = HashMap::new();
    x.chunks(ROW).enumerate().for_each(|(r, x)| groups.entry(x).or_default().push(r));
    let mut out = vec![Slot(0, 0); 60 * ROW];
    for (x, rows) in groups {
        let term = |a: usize, t: usize| Slot::int(x[t]).mul(point[eps[a] * t % 512]);
        let at: [Slot; ROW] = from_fn(|a| (0..ROW).fold(Slot(0, 0), |sum, t| sum.add(term(a, t))));
        for (k, out) in out.chunks_mut(ROW).enumerate() {
            let (z, q) = (k as u32 / 20, k % 20);
            let unit = |&r: &usize| {
                let (z5, z11) = (77 << (1 + 2 * (q / 10) + r / 60), 35 << (q % 10 + r % 10));
                zeta[(z5 + 55 * 3usize.pow(2 * z + r as u32 / 10 % 6) + z11) % 385]
            };
            let unit = rows.iter().map(unit).fold(Slot(0, 0), Slot::add);
            out.iter_mut().zip(at).for_each(|(out, at)| *out = out.add(unit.mul(at)));
        }
    }
    out
}

/// Whether the element that stands for a constant passes the model's test.
fn meets(c: &Constant, x: &[i64], listed: &Listed, vectors: &[u16]) -> bool {
    let values = slot_values(x, &listed.eps);
    let all = |e: u32, due: &dyn Fn(usize) -> Slot| {
        let reduced = |v: Slot| (v.0 % P.pow(e), v.1 % P.pow(e));
        values.iter().enumerate().all(|(s, &v)| reduced(v) == reduced(due(s)))
    };
    let point = |e: usize| Slot(0, 119_875_402_435).pow(e as u128 % 512);
    match c {
        Constant::Spots { e, slots } => all(*e, &|s| Slot(slots.contains(&s) as u64, 0)),
        Constant::Rows { e, rows, values, other } => all(*e, &|s| {
            Slot(
                if rows.contains(&(s / ROW)) { values.get(s % ROW).copied().unwrap_or(0) } else { *other },
                0,
            )
        }),
        Constant::Marks { e, marks, scale } => all(*e, &|s| {
            let here = marks.iter().filter(|mark| mark.0 == s);
            here.fold(Slot(0, 0), |sum, mark| sum.add(Slot(mark.1, 0))).mul(Slot(*scale, 0))
        }),
        Constant::Diagonal { g, b } => {
            let row: [Slot; ROW] = from_fn(|a| point(listed.eps[a] * listed.giant[*g] * listed.along[*b][a]));
            all(FULL, &|s| row[s % ROW])
        }
        // The specification's value h1(x) + 707 sqrt(7) h2(x) at the point x of each index, on all rows.
        Constant::Seed { i, g, b } => {
            let stream = &vectors[((i * STEPS + g) * DERIVED_ROWS + b) * STREAM_LEN..][..STREAM_LEN];
            let at =
                |h: &[u16], x: Slot| h.iter().rev().fold(Slot(0, 0), |y, &h| y.mul(x).add(Slot(h as u64, 0)));
            let value = |x: Slot| at(&stream[..ROW], x).add(Slot(0, 707).mul(at(&stream[ROW..], x)));
            let row: [Slot; ROW] = from_fn(|a| value(point(listed.eps[a])));
            all(1, &|s| row[s % ROW])
        }
        Constant::Delta => {
            (0..DEGREE).all(|n| x[n] == if n % ROW == 0 { 1 - 2 * (n % PART / 2560 % 2) as i64 } else { 0 })
        }
        _ => unreachable!(),
    }
}

/// Whether pi^n divides t - k, by the values at the two roots over pi.
fn scalar_meets(t: [i64; 4], n: u32, k: u64) -> bool {
    let zeta = |e: usize| Slot(258_881_275_476, 296_689_102_883).pow(e as u128);
    (0..2).all(|h| {
        let value =
            (0..4).fold(Slot(0, 0), |sum, a| sum.add(Slot::int(t[a]).mul(zeta(77 << (1 + 2 * h + a)))));
        let rest = value.sub(Slot(k, 0));
        rest.0 % P.pow(n) == 0 && rest.1 % P.pow(n) == 0
    })
}

/// The keys of the list. The derived ones come from the pair (0, k) by switches at the working level.
fn keys<'a>(model: &Model, listed: &'a Listed, table: &mut HashMap<usize, Vec<Pair>>) -> Vec<Key<'a>> {
    let dealt = |line| Key { line, error: DEALT, rows: table.remove(&key_place(line)).unwrap_or_default() };
    let mut keys = Vec::from_iter(listed.keys.iter().map(dealt));
    for &[made, source, steps, work] in &listed.derives {
        let (line, source) = (keys[made].line, &keys[source]);
        let ends = line.starts[1..].iter().chain([&line.level]);
        let row = |(&a, &b): (&usize, &usize)| {
            let top = Vec::from_iter(line.level..work);
            let k = |i: usize| if (a..b).contains(&i) { product_of(&top, PRIMES[i]) } else { 0 };
            let c = [vec![vec![0; DEGREE]; work], (0..work).map(|i| vec![k(i) as u32; DEGREE]).collect()];
            let applied = |x: Wire, _| model.down(&model.image(&x, source, source.line.special), 0);
            let last = (0..steps).fold(settled(c, 1, Claim::zero()), applied);
            model
                .divide(&model.extend(&last, line.special).c, &places(work, line.special), line.level..work)
                .0
        };
        let rows = line.starts.iter().zip(ends).map(row).collect();
        keys[made] = Key { line, error: 2.0 * DEALT, rows };
    }
    keys
}

/// The 48 derived rows, and the bound on the noise of their derivation that a seed sum reads.
fn turned(model: &Model, seed: Vec<Pair>, key: &Key) -> (Vec<Pair>, Vec<f64>) {
    let (pi, mut rows, mut squares) = (pi_at(1).map(f64::abs), vec![], vec![0.0; H]);
    for row in seed {
        let (mut c, mut rho, mut kappa) = (row, vec![], vec![]);
        for m in 0..16 {
            let chained = |j: usize| {
                let at = |k: usize| kept(after(j, power_of(ROTATE_BY_ONE, m - 1 - k)));
                let sum =
                    |f: &Vec<Vec<f64>>, power: i32| (0..m).map(|k| f[k][at(k)].powi(power)).sum::<f64>();
                let (smax, m) = (RULES.smax, m as f64);
                m * pi[j / PART] * (ONE * 61_440f64.sqrt() * (0.5 + 2f64.powi(-30)))
                    + (smax * sum(&rho, 1)).min(((m * smax * smax).min(EX) * sum(&rho, 2)).sqrt())
                    + sum(&kappa, 2).sqrt()
            };
            squares.iter_mut().zip(each_kept(chained)).for_each(|(sum, bound)| *sum += bound * bound);
            rows.push(c.clone());
            if m < 15 {
                let (image, on) = (model.image(&settled(c, 1, Claim::zero()), key, 5), places(LEVELS, 5));
                let (next, [_, t1]) = model.divide(&image.c, &on, LEVELS..on.len());
                rho.push(each_kept(|j| pi[j / PART] * t1[j].abs()));
                kappa.push(each_kept(|j| pi[j / PART] * image.key[j] / crate::bgv::size(&on[LEVELS..])));
                c = next;
            }
        }
    }
    (rows, each_kept(|j| over_steps(|_| &squares, j).sqrt()))
}

/// The sum over the steps g of values(g) at the embedding that reads the rotation by 16 g.
fn over_steps<'a>(values: impl Fn(usize) -> &'a Vec<f64>, j: usize) -> f64 {
    (0..STEPS).map(|g| values(g)[kept(after(j, power_of(ROTATE_BY_16, g)))]).sum()
}

/// The dual values of weights over pi^4, by row of embeddings.
fn dual(w: &Weights) -> Vec<Complex> {
    let factor =
        |r: usize, k: usize| Complex::root(r - power_of_generator(r, k), r).sub(Complex::new(1.0, 0.0));
    let term = |o: usize, b: usize| {
        factor(5, o / 60 + b / 60).mul(factor(7, o / 10 % 6 + b / 10 % 6)).mul(factor(11, o % 10 + b % 10))
    };
    let value =
        |o: usize| (0..ROWS).fold(Complex::default(), |sum, b| sum.add(term(o, b).scale(w[b] as f64)));
    (0..ROWS).map(|o| value(o).scale(1.0 / 385.0 / pi_at(4)[o / 60])).collect()
}

/// The weights of the 14 read-outs of attempt k, each with the output that it reads and the bound that counts.
fn read_outs(k: usize) -> Vec<(Weights, usize, usize)> {
    let (roots, mask) = (roots(), [5, 11, 17][k % 3]);
    let mut rows = Vec::from_iter((0..219).map(|i| [5, 11, 17, 15, 1, 7][(219 * k + i) / 256]));
    rows.extend([mask, [0, 2, 3, 4, 6, 8, 9][k]]);
    rows.sort();
    rows.dedup();
    let head = weights(&roots, 0, &rows, 0, 1, inverse(PRIMES[6]));
    let hot = weights(&roots, k / 3, &[mask], 1, invm(259, P), NONCE_FACTOR);
    let x = (0..11).map(|j| (nonce_weights(&roots, k, j), if k < 6 { k / 3 } else { (j >= 7) as usize }, 0));
    [([1; ROWS], 2 + k, 0), (head, 9 + k, 1), (hot, 16, 0)].into_iter().chain(x).collect()
}

#[test]
fn maps_on_coefficients_and_on_embeddings_agree() {
    let (cx, mut r) = (Context::new(), Rng(3));
    let x = r.error(DEGREE);
    let naive = |x: &[i64], j: usize| {
        basis_at(j).iter().zip(x).fold(Complex::default(), |sum, (b, &x)| sum.add(b.scale(x as f64)))
    };
    for map in model_list().keys.iter().filter_map(|key| key.map) {
        let (image, j) = (moved(&x, map, |v| -v), r.below(H as u64) as usize);
        let value = cx.embedding.embed_int(&image).0[j];
        assert!(value.sub(naive(&image, j)).abs() < 1e-6 && value.sub(naive(&x, after(j, map))).abs() < 1e-6);
        assert!(value.sub(naive(&x, j)).abs() > 1e-3, "control: the map moves the value");
    }
}

#[test]
fn an_undefined_or_negative_bound_covers_nothing() {
    let claim = Claim::known(|_| Complex::default(), |_| 1.0);
    let stored = || NoiseBound {
        a: Buffer::filled(Complex::default()),
        b: Buffer::filled(Complex::default()),
        g: Buffer::filled(0.0),
        e: Buffer::filled(2.0),
        foreign: None,
        sub: false,
    };
    let needed = |stored: &NoiseBound| claim.covered(stored).expect("no foreign term").1;
    assert_eq!(needed(&stored()), 0.5);
    let faults: [fn(&mut NoiseBound); 6] = [
        |s| s.a[7].re = f64::NAN,
        |s| s.b[7].im = f64::NAN,
        |s| s.g[7] = f64::NAN,
        |s| s.e[7] = f64::NAN,
        |s| s.g[7] = -1.0,
        |s| s.e[7] = -2.0,
    ];
    for (n, fault) in faults.iter().enumerate() {
        let mut spoiled = stored();
        fault(&mut spoiled);
        assert!(needed(&spoiled) > CLOSE, "fault {n}");
    }
}

/// The run of the model beside the replay.
struct Run<'a> {
    model: Model<'a>,
    replay: Replay<'a>,
    keys: Vec<Key<'a>>,
    turned: Vec<Pair>,
    sbar: Vec<Pair>,
    wires: HashMap<usize, Wire>,
    /// The sum of the squared sizes of the seed factors, by output and step.
    energy: HashMap<(usize, usize), Vec<f64>>,
}

impl Run<'_> {
    /// The element for a constant, which must pass the model's test.
    fn factor(&self, c: &Constant, level: usize) -> Factor {
        match c {
            Constant::Integer(k) => Factor::Five([-k; 4]),
            Constant::Scalar { n, k } => {
                let t = self.model.cx.power(*n).scalar(*k);
                assert!(scalar_meets(t, *n, *k) && !scalar_meets(t, *n, (k + 1) % P4), "{c:?}");
                Factor::Five(t)
            }
            _ => {
                let x = self.replay.coefficients(c);
                assert!(meets(c, &x, self.replay.listed, self.replay.vectors), "{c:?}");
                Factor::Whole(
                    self.model.whole(&x, &places(level, 0)),
                    self.model.cx.embedding.embed_int(&x).0,
                )
            }
        }
    }

    /// The steps of one call from the replay's inputs, as the model expands it, up to the cover.
    fn steps(&mut self, call: &Call, special: usize) -> Wire {
        let (m, [zero, one]) = (&self.model, [0, 1].map(|k| Factor::Five([-k; 4])));
        match &call.op {
            Op::Seed(b) => settled(std::mem::take(&mut self.turned[*b]), 1, Claim::zero()),
            Op::Sbar(i) => {
                let e = |j: usize| 11.0 * 61_440.0 * 1_362_236.0 * 32.0 + pi_at(4)[j / PART] * (ONE * DEALT);
                settled(self.sbar[*i].clone(), 4, Claim::known(|_| Complex::default(), e))
            }
            Op::Lin { inputs, k, k0 } => {
                let factors: Vec<_> = k.par_iter().map(|k| self.factor(k, call.level)).collect();
                if let Constant::Seed { i, g, .. } = k[0] {
                    let energy = each_kept(|j| factors.iter().map(|k| k.at(j).abs().powi(2)).sum());
                    self.energy.insert((i, g), energy);
                }
                let terms = Vec::from_iter(inputs.iter().map(|x| &self.wires[x]).zip(&factors));
                m.sum(&terms, &self.factor(k0, call.level), call.level)
            }
            Op::Apply { input, key } => m.down(&m.image(&self.wires[input], &self.keys[*key], special), 0),
            Op::MulSum { pairs, rest, key, drop } => {
                let (level, folded) = (call.level + drop, |x: usize| m.fold(&self.wires[&x]));
                let pairs = Vec::from_iter(pairs.iter().map(|&(x, y)| (folded(x), folded(y))));
                let mut sum = m.product(&pairs, &self.keys[*key], level, special);
                if let Some(rest) = rest {
                    sum = m.sum(&[(&sum, &one), (&m.extend(&folded(*rest), special), &one)], &zero, level);
                }
                m.down(&sum, *drop)
            }
            Op::Rescale { input, drop } => m.down(&m.fold(&self.wires[input]), *drop),
            Op::Widen(x) => m.widen(&self.wires[x]),
            Op::Raise(x) => m.raise(&self.wires[x]),
            Op::Shift { input, key: None } => m.extend(&self.wires[input], special),
            Op::Shift { input, key: Some(key) } => m.image(&self.wires[input], &self.keys[*key], special),
            Op::MixSum { inputs, k } => {
                let factors = Vec::from_iter(k.iter().map(|k| self.factor(k, call.level)));
                let terms = Vec::from_iter(inputs.iter().map(|x| &self.wires[x]).zip(&factors));
                m.down(&m.sum(&terms, &zero, call.level), 0)
            }
            Op::Absorb { input, output } => {
                let (mut x, added) = (self.wires[input].clone(), self.replay.circuit.seed_added());
                let energy = each_kept(|j| over_steps(|g| &self.energy[&(*output, g)], j));
                for (j, at) in x.claim.at.iter_mut().enumerate() {
                    at.e += energy[j].sqrt() * (ONE * PRF * 3f64.sqrt() + added[j]);
                }
                x
            }
        }
    }

    /// The model's wire if it has the words of the replay's result, with the stored claim where a cover follows,
    /// and the share of the stored bound that the rule needs.
    fn check(&mut self, call: &Call, special: usize) -> Result<(Wire, f64), String> {
        let wire = self.steps(call, special);
        let (c, bound) = match &self.replay.values[&call.id] {
            Value::Ct(ct) => (&ct.c, ct.bound.as_deref()),
            Value::Shift { c, .. } => (c, None),
        };
        let on = places(wire.level, wire.special);
        if (wire.level, wire.e, c[0].len()) != (call.level, call.e, on.len())
            || self.model.plain(c, &on) != *wire.c
        {
            return Err("other words".into());
        }
        if matches!(call.op, Op::Seed(_) | Op::Sbar(_) | Op::Widen(_) | Op::Shift { .. }) {
            return Ok((wire, 0.0));
        }
        let (claim, share) = wire.claim.covered(bound.ok_or("no bound")?)?;
        if share > CLOSE {
            return Err(format!("the rule needs {share} times the stored bound"));
        }
        Ok((Wire { claim, ..wire }, share))
    }

    /// A call that passes must fail under these rules and this count of special primes.
    fn control(&mut self, call: &Call, rules: Rules, special: usize) {
        self.model.rules = rules;
        assert!(self.check(call, special).is_err(), "control at wire {}", call.id);
        self.model.rules = RULES;
    }
}

#[test]
#[ignore = "slow: a whole block in long arithmetic"]
fn each_call_is_a_run_of_its_steps() {
    let (listed, vectors, mut r) = (model_list(), test_vectors(), Rng(11));
    let (mut table, mut seed, mut sbar) = (HashMap::<_, Vec<Pair>>::new(), vec![], vec![]);
    let mut source = |row: &Row| {
        let halves = [r.uniform(row), r.uniform(row)];
        let pair: Pair = halves.each_ref().map(|half| half.chunks(DEGREE).map(<[u32]>::to_vec).collect());
        match (row.kind.key(), row.kind) {
            (Some(key), _) => table.entry(key).or_default().push(pair),
            (_, RowKind::Seed) => seed.push(pair),
            (_, RowKind::ConjugateKey) => sbar.push((row.clone(), halves.clone(), pair)),
            _ => {}
        }
        Some(halves)
    };
    let engine = crate::Evaluator::load(&mut source).expect("the table loads");
    let (circuit, model) = (&engine.circuit, Model::new(&engine.circuit.cx));

    // The load: derived keys, derived seed rows and the bound on their noise.
    let keys = keys(&model, &listed, &mut table);
    for &[made, ..] in &listed.derives {
        let (key, on) = (&keys[made], places(keys[made].line.level, keys[made].line.special));
        let rows = circuit.keys[key_place(key.line)].rows.iter().map(|row| model.plain(row, &on));
        assert!(rows.eq(key.rows.iter().cloned()), "the rows of {}", key.line.name);
    }
    let (turned, added) = turned(&model, seed, &keys[listed.key("x5")]);
    let shares = added.iter().zip(circuit.seed_added()).map(|(need, have)| share(*need, *have));
    let (least, most) = shares.fold((f64::INFINITY, 0.0), |(a, b): (f64, f64), x| (a.min(x), b.max(x)));
    println!("the derivation needs {least:.4} to {most:.4} of its stored bound");
    assert!(least > 0.9 && most <= CLOSE);

    // Each call, with four controls on the way.
    let stored = Vec::from_iter(sbar.iter().map(|(row, c, _)| circuit.stored_conjugate(row, c.clone())));
    let (replay, last) = (Replay::new(circuit, &stored, &vectors, &listed), listed.last_uses());
    let sbar = sbar.into_iter().map(|row| row.2).collect();
    let mut run = Run { model, replay, keys, turned, sbar, wires: HashMap::new(), energy: HashMap::new() };
    let (mut controls, mut worst) = ([false; 4], std::collections::BTreeMap::new());
    for (at, call) in listed.calls.iter().enumerate() {
        run.replay.step(call);
        let (wire, share) = run.check(call, call.special).unwrap_or_else(|e| panic!("wire {}: {e}", call.id));
        let control = match call.op {
            Op::Apply { .. } => Some((0, Rules { error: 1.05, ..RULES }, call.special)),
            Op::Rescale { .. } => Some((1, Rules { folds: false, ..RULES }, call.special)),
            Op::MulSum { drop: 0, .. } => Some((2, Rules { smax: 650.0, ..RULES }, 5)),
            Op::MulSum { .. } if call.special < 5 => Some((3, RULES, 5)),
            _ => None,
        };
        if let Some((n, rules, special)) = control.filter(|control| !controls[control.0]) {
            run.control(call, rules, special);
            controls[n] = true;
        }
        let (low, high) = worst.entry(call_code(call)[4]).or_insert((f64::INFINITY, 0.0));
        (*low, *high) = (share.min(*low), share.max(*high));
        run.wires.insert(call.id, wire);
        run.replay.free(at, &last);
        run.wires.retain(|id, _| run.replay.values.contains_key(id));
    }
    println!("shares of the stored bounds, by kind of call: {worst:.12?}");
    assert_eq!(controls, [true; 4]);

    // The outputs are those of the circuit, and the bounds of the block lie above the rule's.
    let out = circuit.evaluate(&vectors);
    let due = out.nonces.iter().chain(&out.products).chain(&out.exponentials).chain([&out.one_hot]);
    assert!(listed.outputs.iter().zip(due).all(|(&id, due)| run.replay.ct(id).c == due.c));
    assert!(listed.outputs.iter().enumerate().all(|(n, id)| run.wires[id].sub == (n < 2)));
    let (q, mut shares) = (crate::bgv::size(&places(BOTTOM, 0)), vec![]);
    for (k, bounds) in engine.evaluate(&vectors).bounds().iter().enumerate() {
        for ((w, output, which), bound) in read_outs(k).iter().zip(bounds) {
            let claim = &run.wires[&listed.outputs[*output]].claim;
            shares.push(claim.read_out(&dual(w), RULES.smax)[*which] / q / bound);
        }
    }
    shares.sort_by(f64::total_cmp);
    println!("the read-outs need {:.4} to {:.4} of the block's bounds", shares[0], shares[97]);
    assert!(shares.len() == 98 && shares[97] <= 1.0);
    assert!(shares[0] > 0.5, "control: half of any bound would fail");
}

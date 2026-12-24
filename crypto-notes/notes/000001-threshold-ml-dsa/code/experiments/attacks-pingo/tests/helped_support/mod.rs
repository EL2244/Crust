//! From responses and cells to a key: steps that the plays on stolen stores and on repeats share.
use attacks_pingo::fit::{Slope, back, rms};
use attacks_pingo::forges;
use glaze_helped::key::{Group, Store};
use glaze_helped::pieces::{Held, Laws};
use mldsa::{Poly, ring};

/// The piece of these holders, from the store of one of them.
pub fn piece(store: &Store, holders: u64) -> Vec<i64> {
    let (g, (groups, seeds), mut x) = (store.group(), store.held(), vec![[0; 256]; 11]);
    let held = Held { sid: &g.sid, salt: &g.salt, groups, seeds };
    assert!(Laws::new(g.plan.row()).piece(&g.plan, held, holders, &mut x));
    x.as_flattened().iter().map(|&v| v.into()).collect()
}

/// The image of the key less a known part of it.
pub fn image_less(g: &Group, known: &[Poly]) -> Vec<Poly> {
    let mut image = vec![[0; 256]; 6];
    g.public.a.times(&known[..5], &mut image);
    let t = |j: usize, i: usize| ring::reduce_signed(8192 * g.public.t1[j][i] as i64 + g.public.t0[j][i]);
    (0..6)
        .map(|j| std::array::from_fn(|i| ring::sub(t(j, i), ring::add(image[j][i], known[5 + j][i]))))
        .collect()
}

pub fn residues(x: &[i64]) -> Vec<Poly> {
    x.as_chunks::<256>().0.iter().map(|p| p.map(ring::reduce_signed)).collect()
}

/// Appends to a response z the second part that cells w give: w - A z + c times the image of the part behind z.
pub fn second_part(g: &Group, z: &mut Vec<Poly>, w: &[Poly], c: &Poly, image: &[Poly]) {
    let mut az = vec![[0; 256]; 6];
    g.public.a.times(z, &mut az);
    for j in 0..6 {
        let mut out = attacks_pingo::minus(&w[j], &az[j]);
        ring::add_assign(&mut out, &ring::multiply(c, &image[j]));
        z.push(out);
    }
}

/// Solves a linear system modulo q, whose last column is the right side. It gives None unless one solution exists.
fn solve(mut rows: Vec<Vec<u32>>) -> Option<Vec<u32>> {
    let n = rows[0].len() - 1;
    for col in 0..n {
        let pivot = (col..rows.len()).find(|&r| rows[r][col] != 0)?;
        rows.swap(col, pivot);
        let over = pingo::key::inverse(rows[col][col]);
        let top: Vec<u32> = rows[col].iter().map(|&x| ring::mul(x, over)).collect();
        for row in rows.iter_mut() {
            let by = row[col];
            row.iter_mut().zip(&top).for_each(|(x, &y)| *x = ring::sub(*x, ring::mul(by, y)));
        }
        rows[col] = top;
    }
    rows[n..].iter().all(|row| row[n] == 0).then(|| rows[..n].iter().map(|row| row[n]).collect())
}

fn transform(p: &Poly) -> Poly {
    let mut out = *p;
    ring::ntt(&mut out);
    out
}

/// The first part of a vector from its image and an estimate of its second part, with entries up to most in size. The
/// image less the second part lies in the span of A, which gives 256 equations. The 240 least sure coefficients are
/// their unknowns.
pub fn first_part(g: &Group, image: &[Poly], second: &[[f64; 256]], most: f64) -> Option<[Poly; 5]> {
    let column = |l: usize| {
        let (mut unit, mut out) = ([[0; 256]; 5], vec![[0; 256]; 6]);
        unit[l][0] = 1;
        g.public.a.times(&unit, &mut out);
        out.iter().map(transform).collect::<Vec<_>>()
    };
    let a: Vec<_> = (0..5).map(column).collect();
    let near = |x: f64| x.round().clamp(-most, most);
    let mut guess: Vec<Poly> = second.iter().map(|p| p.map(|x| ring::from_signed(near(x) as i32))).collect();
    let doubt = |&at: &usize| {
        let x = second[at / 256][at % 256];
        if x.abs() > most { 0.0 } else { (x - x.round()).abs() }
    };
    let mut unsure: Vec<usize> = (0..1536).collect();
    unsure.sort_by(|x, y| doubt(y).total_cmp(&doubt(x)));
    unsure.truncate(240);
    let left = |guess: &[Poly]| {
        (0..6).map(|j| transform(&attacks_pingo::minus(&image[j], &guess[j]))).collect::<Vec<_>>()
    };
    let power = |&at: &usize| transform(&std::array::from_fn(|i| u32::from(i == at % 256)));
    let (moved, powers): (_, Vec<_>) = (left(&guess), unsure.iter().map(power).collect());
    let equation = |r: usize| {
        // h with h A = 0 and a last entry of 1.
        let system = (0..5).map(|l| (0..5).map(|j| a[l][j][r]).chain([ring::sub(0, a[l][5][r])]).collect());
        let h = [solve(system.collect())?, vec![1]].concat();
        let row = unsure.iter().zip(&powers).map(|(at, x)| ring::mul(h[at / 256], x[r]));
        Some(row.chain([(0..6).fold(0, |s, j| ring::add(s, ring::mul(h[j], moved[j][r])))]).collect())
    };
    let errors = solve((0..256).map(equation).collect::<Option<_>>()?)?;
    unsure
        .iter()
        .zip(errors)
        .for_each(|(at, e)| guess[at / 256][at % 256] = ring::add(guess[at / 256][at % 256], e));
    let (moved, mut out) = (left(&guess), [[0; 256]; 5]);
    for r in 0..256 {
        let x = solve((0..6).map(|j| (0..5).map(|l| a[l][j][r]).chain([moved[j][r]]).collect()).collect())?;
        (0..5).for_each(|l| out[l][r] = x[l]);
    }
    out.iter_mut().for_each(ring::intt);
    Some(out)
}

/// What stolen Gaussian pieces give: a known part of the key, the image of the other part, and the steps of 2^-10 that
/// the hidden pieces add to this other part.
pub struct Split {
    known: Vec<Poly>,
    image: Vec<Poly>,
    steps: Vec<i64>,
}

impl Split {
    pub fn new(g: &Group, held: &[Vec<i64>]) -> Split {
        let sum = |x: usize| held.iter().map(|p| p[x]).sum::<i64>();
        let fraction = |x: usize| i64::from(ring::mul(g.fraction[x / 256][x % 256], 1024));
        let steps: Vec<i64> = (0..2816).map(|x| (fraction(x) - sum(x)) & 1023).collect();
        let known = residues(&(0..2816).map(|x| (sum(x) + steps[x] - fraction(x)) >> 10).collect::<Vec<_>>());
        Split { image: image_less(g, &known), known, steps }
    }

    /// The second part of the summed responses z of all signers on hidden pieces, from their summed cells w.
    pub fn second(&self, g: &Group, mut z: Vec<Poly>, w: &[Poly], c: &Poly) -> Vec<Poly> {
        let over = pingo::key::inverse(1024);
        for (l, part) in residues(&self.steps[..1280]).iter().enumerate() {
            ring::sub_assign(&mut z[l], &ring::multiply(c, &part.map(|x| ring::mul(x, over))));
        }
        second_part(g, &mut z, w, c, &self.image);
        z.split_off(5)
    }

    /// Joins the sums of several pools, by hidden signer and polynomial. It gives the error against the second part of
    /// the hidden pieces, the slope on it, and whether the key that follows forges.
    pub fn judge(&self, g: &Group, pools: &[&Vec<Vec<Slope>>], truth: &[f64]) -> (f64, f64, bool) {
        let mut found = vec![[0.0; 256]; 6];
        for (h, j) in (0..pools[0].len()).flat_map(|h| (0..6).map(move |j| (h, j))) {
            let mut all = Slope::default();
            pools.iter().for_each(|x| all.join(&x[h][j]));
            found[j].iter_mut().zip(back(&all.value())).for_each(|(x, y)| *x += y);
        }
        let pairs = || found.as_flattened().iter().zip(truth);
        let slope = pairs().map(|(x, y)| x * y).sum::<f64>() / truth.iter().map(|y| y * y).sum::<f64>();
        let less =
            |j: usize| std::array::from_fn(|i| found[j][i] - self.steps[1280 + 256 * j + i] as f64 / 1024.0);
        let key = first_part(g, &self.image, &(0..6).map(less).collect::<Vec<_>>(), 100.0).map(|mut s| {
            (0..5).for_each(|l| ring::add_assign(&mut s[l], &self.known[l]));
            s
        });
        (rms(pairs().map(|(x, y)| x - y)), slope, key.is_some_and(|s| forges(&g.public.pk, &s)))
    }
}

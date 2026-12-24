//! The relations between values on which the proof rests and which no refusal shows: the nonce follows the latent, its
//! covariance with the score is -X c, a pick is admissible, pads cover what they hide, Combine takes c u_0 off, and the
//! rotation reads normal values.
#[allow(dead_code)]
mod common;
#[path = "common/reals.rs"]
mod reals;
use glaze::draw::Draw;
use glaze::latent::{self, BITS, Latent};
use glaze::params::{self, Format, Q, Row};
use glaze::ring::{self, N};
use glaze::rotation::Rotation;
use glaze::session::{self, Group, Key, Signer};
use glaze::{dealer, fips, key, link, nonce, quick, score, steer, tree};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;

fn rows() -> [Row; 2] {
    [params::row(8, 8).unwrap(), params::ROWS_87[0]]
}

fn deal(row: Row) -> (Arc<Group>, Vec<Key>) {
    (0..8).find_map(|s| dealer::deal_for(row, glaze_proof::Params::level192(), &[s; 32]).ok()).expect("a key")
}

fn challenge(format: Format, i: u16) -> [i64; N] {
    let mut mu = [0; 64];
    mu[..2].copy_from_slice(&i.to_le_bytes());
    fips::challenge(format, &mu, &vec![[0; 256]; format.k()]).1
}

/// The values of a real polynomial at the roots of X^256 + 1.
fn at_roots(a: impl Fn(usize) -> f64) -> Vec<(f64, f64)> {
    let (re, im) = reals::values(&core::array::from_fn(a));
    re.into_iter().zip(im).collect()
}

fn times(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

#[test]
fn the_nonce_covaries_with_the_score_by_minus_c_x() {
    for row in rows() {
        let (g, keys) = deal(row);
        let (t, d) = (&keys[0].tested, &g.derived());
        let c = (0..).map(|i| challenge(row.format, i)).find(|c| steer::admissible(row.format, c)).unwrap();
        let (kc, _) = score::pad(&t.kappa, &c, d.b).expect("an admissible challenge fits");
        // The score is affine in g, so its gradient is the change along each unit vector; its norm is B.
        let at = |i: Option<usize>| {
            let mut g = vec![0; N + 1];
            i.inspect(|&i| g[i] = 1 << BITS);
            score::padded(d, &kc, d.b, &Latent { shell: 0, rho: 0, g })
        };
        let gradient: Vec<i128> = (0..N + 1).map(|i| at(Some(i)) - at(None)).collect();
        let square: f64 = gradient.iter().map(|&x| (x as f64 / 2f64.powi(80)).powi(2)).sum();
        let b = d.b as f64 * 2f64.powi(64) / d.scale as f64;
        assert!(
            (square / (b * b) - 1.0).abs() < 1e-12
                && (at(None) as f64 / 2f64.powi(80) + b * b / 2.0).abs() < 1e-12
        );
        // The centres are affine in g too, and the covariance is their change along the gradient.
        let zero = vec![[0; N]; t.rest.x.len()];
        let moved = nonce::centres(t, &gradient[..N], &zero);
        for j in 0..zero.len() {
            let cx = ring::mul_sparse(&c, &t.rest.x[j]);
            for i in 0..N {
                assert!((moved[j][i] + ((cx[i] as i128) << 64)).abs() < 1 << 24, "{j} {i}");
            }
        }
        // The built nonce moves with its centres: one stream, and a whole shift.
        let build = |g0: &[i128]| {
            nonce::build(&mut Draw::new("glaze/test", &[b"ties"]), g.samplers(), g.public(), t, g0)
        };
        let (still, shifted) = (build(&[0; N]), build(&gradient[..N]));
        for j in 0..zero.len() {
            let cx = ring::mul_sparse(&c, &t.rest.x[j]);
            assert!((0..N).all(|i| shifted.y[j][i] - still.y[j][i] == -cx[i]), "{j}");
        }
    }
}

#[test]
fn the_draw_shrinks_along_the_rest_by_what_the_latent_adds() {
    // For n_0 = x v the centre is x v sqrt(1 - Gamma / kappa^2) at each root, so that draw and latent add up to Sigma_0.
    for row in rows() {
        let (g, keys) = deal(row);
        let t = &keys[0].tested;
        // Sigma_0 is the row's covariance less 16^2, and less the rounding of the cells on the second part.
        let (signers, cell) = (row.signers as i64, (Q - 1) >> row.cell_bits);
        let second = 12 * row.dev2 * row.dev2 - signers * (cell * cell + 12 * 256);
        assert_eq!(t.variances, [(row.dev1 * row.dev1 - 256 * signers, signers), (second, 12 * signers)]);
        let v = challenge(row.format, 7).map(|x| 1000 * x);
        let n0: Vec<[i64; N]> = t.rest.x.iter().map(|x| ring::mul_ints(x, &v).map(|y| y as i64)).collect();
        let centres = nonce::centres(t, &[0; N], &n0);
        let kappa = at_roots(|i| t.kappa[i] as f64 * 2f64.powi(64) / g.derived().scale as f64);
        let x: Vec<_> = t.rest.x.iter().map(|p| at_roots(|i| p[i] as f64)).collect();
        let variance =
            |j: usize| t.variances[(j >= t.l) as usize].0 as f64 / t.variances[(j >= t.l) as usize].1 as f64;
        let gamma = |k: usize| {
            (0..x.len()).map(|j| (x[j][k].0.powi(2) + x[j][k].1.powi(2)) / variance(j)).sum::<f64>()
        };
        let v = at_roots(|i| v[i] as f64);
        for j in 0..x.len() {
            let got = at_roots(|i| centres[j][i] as f64 / 2f64.powi(64));
            for k in 0..N {
                let s = (1.0 - gamma(k) / kappa[k].0.powi(2)).sqrt();
                let want = times(x[j][k], v[k]);
                assert!(s < 0.5 && (got[k].0 - s * want.0).hypot(got[k].1 - s * want.1) < 1e-4, "{j} {k}");
            }
        }
    }
}

#[test]
fn each_party_attempt_and_toss_has_its_own_rotation() {
    let first = |seed, party, attempt| Rotation::expand(&[seed; 64], party, attempt).reflection(0).to_vec();
    for other in [first(2, 0, 0), first(1, 1, 0), first(1, 0, 1)] {
        assert!(first(1, 0, 0) != other);
    }
}

#[test]
fn indices_dither_and_rounding_are_random() {
    let mut d = Draw::new("glaze/test", &[b"noise"]);
    let fixed: Vec<_> = (0..400).map(|_| latent::fix(&mut d)).collect();
    assert!((0..32).all(|v| fixed.iter().any(|f| f.j == v) && fixed.iter().any(|f| f.j2 == v)));
    assert!(fixed.iter().filter(|f| f.j == f.j2).count() < 40);
    // The dither has deviation 2^-14 nat and mean -2^-29 nat.
    let unit = params::UNITS_PER_NAT as f64 / 2f64.powi(params::NAT_BITS as i32);
    let square: f64 = (0..4000).map(|_| (score::dithered(&mut d, 0) as f64).powi(2)).sum();
    assert!((square / 4000.0 / (unit / 16384.0).powi(2) - 1.0).abs() < 0.1);
    assert_eq!(-score::in_units(0, 0) >> score::UNIT_BITS, (unit / 2f64.powi(29)) as i128);
    // On a rest of zero and draws of variance 1, the nonce's variance is 1 plus the 16^2 of its rounding.
    let (g, _) = deal(rows()[0]);
    let zero = key::Rest { x: vec![[0; N]; 11], scale: 1 };
    let tested = key::test(g.row(), g.derived(), zero).expect("a pass");
    let mut narrow = params::derive(g.row());
    (narrow.var1, narrow.var2, narrow.var0) = ((257, 1), (257, 1), (257, 1));
    let y = nonce::build(&mut d, &nonce::Samplers::new(&narrow), g.public(), &tested, &[0; N]);
    let square: i64 = y.y.as_flattened().iter().map(|x| x * x).sum();
    assert!((square as f64 / (11.0 * 256.0 * 257.0) - 1.0).abs() < 0.12, "{square}");
    // Polynomial l has its own variance, of which the rounding gives 16^2.
    narrow.var0 = (600, 1);
    let samplers = nonce::Samplers::new(&narrow);
    let wide = |_| nonce::build(&mut d, &samplers, g.public(), &tested, &[0; N]).y[5].map(|x| x * x);
    let square: i64 = (0..8).flat_map(wide).sum();
    assert!((square as f64 / (8.0 * 256.0 * 600.0) - 1.0).abs() < 0.12, "{square}");
}

#[test]
fn public_calls_refuse_other_counts_and_places() {
    let (g, _) = deal(rows()[0]);
    let set: Vec<usize> = (0..8).collect();
    let sums = vec![0; g.per_block() * g.cells_bytes()];
    let opened = |pads: usize| session::open_sums(&g, &[0; 32], &set, 0, &sums, &vec![[0; 32]; pads]);
    assert!(opened(7).is_none() && opened(9).is_none());
    let cells = opened(8).expect("sums").remove(0);
    assert!(steer::steer(g.steering(), &[0; 64], &cells, 8).is_some());
    assert!(steer::steer(g.steering(), &[0; 64], &cells[..5], 8).is_none());
    let leaves = [[1; 64], [2; 64], [3; 64], [4; 64]];
    let tree = tree::Tree::new(&leaves);
    let holds = |place| tree::check(&tree.root(), &leaves[1], place, &tree.path(1));
    assert!(holds(1) && !holds(1 + 4));
}

#[test]
fn a_pick_is_admissible() {
    for (row, bound) in rows().into_iter().zip([44.76, 54.9]) {
        let tau = row.format.tau() as f64;
        let spread = |c: &[i64; N]| {
            let sum: f64 =
                at_roots(|i| c[i] as f64).iter().map(|z| (z.0 * z.0 + z.1 * z.1 - tau).powi(2)).sum();
            (sum / N as f64).sqrt()
        };
        let mut admitted = 0;
        for i in 0..400 {
            let c = challenge(row.format, i);
            assert_eq!(steer::admissible(row.format, &c), spread(&c) <= bound, "{i}");
            admitted += steer::admissible(row.format, &c) as usize;
        }
        assert!((50..120).contains(&admitted), "{admitted}");
        // Both rules of the pick, the first admissible choice and the cheapest one.
        let (g, mut d) = (deal(row).0, Draw::new("glaze/test", &[b"cells"]));
        for i in 0..12 {
            let mut cells = vec![[0; 256]; row.format.k()];
            cells.iter_mut().flatten().for_each(|c| *c = d.below(1 << row.cell_bits) as u16);
            cells[0][0] = 16 + i % 2;
            let pick = steer::steer(g.steering(), &[i as u8; 64], &cells, row.t).expect("not void");
            assert!(spread(&pick.c) <= bound);
            assert_eq!(fips::challenge(row.format, &[i as u8; 64], &pick.w1), (pick.c_tilde, pick.c));
        }
    }
}

#[test]
fn the_pads_of_the_check_cancel_on_one_view_alone() {
    let (set, pairs) =
        ([0, 2, 3], |i: usize| (0..4).map(|j| [(i + j + 4 * i * j) as u8; 32]).collect::<Vec<_>>());
    let sum = |pools: [u8; 3], views: [u8; 3]| {
        let pad = |p: usize| link::check_pad(&pairs(set[p]), set[p], &set, &[pools[p]; 32], &[views[p]; 64]);
        assert!(pad(0) != [glaze_proof::Fp::ZERO; 3]);
        link::add(link::add(pad(0), pad(1)), pad(2)) == [glaze_proof::Fp::ZERO; 3]
    };
    assert!(sum([1; 3], [1; 3]));
    assert!(!sum([1; 3], [1, 1, 2]) && !sum([1, 2, 1], [1; 3]));
}

#[test]
fn combine_takes_c_u0_off_and_reads_values_below_q() {
    // The dealt key less a public u_0, at 5 of 5: it signs with u_0 in the group, and gives no signature without.
    let row = params::ROWS_87[0];
    let u0: Vec<[i64; N]> = (0..15).map(|j| challenge(row.format, j)).collect();
    for with in [true, false] {
        let (group, mut keys) = deal(row);
        let mut g = Arc::into_inner(group).expect("one owner");
        let key =
            |j: usize| core::array::from_fn(|i| keys.iter().map(|k| k.share[j][i]).sum::<i64>() - u0[j][i]);
        let p = g.parts();
        *p.public = fips::Public::of_key(row.format, p.public.rho, &(0..15).map(key).collect::<Vec<_>>());
        *p.steering = steer::Table::new(p.public, row.dev2, p.derived.cell);
        (*p.centre, *p.per_block) = (with.then(|| u0.clone()), 1);
        keys.iter_mut().for_each(|k| k.group = session::group_digest(&g));
        let g = Arc::new(g);
        let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
        let (mut meter, set, seeds) = (Meter::new(5), [0, 1, 2, 3, 4], Seeds::Fixed("glaze/centre"));
        let pass = common::into_window;
        let pre =
            common::prepare_changed(&mut meter, &g, &mut signers, &set, 3, seeds, 0, &pass).expect("pool");
        let r = common::sign(&mut meter, &g, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0);
        match r {
            Ok(sig) if with => harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig),
            Err(common::Fail::Exhausted) if !with => {}
            r => panic!("{with}: {r:?}"),
        }
    }
    // With t1 = 0 the zero response meets w1 = 0. The same value written as q is refused, and so is another length.
    let mut g = Arc::into_inner(deal(row).0).expect("one owner");
    *g.parts().public = fips::Public::from_parts(row.format, [0; 32], &[[0; N]; 8], &[[0; N]; 8]);
    let pick =
        steer::Pick { offset: (0, 0), first: None, w1: vec![[0; 256]; 8], c_tilde: [0; 64], c: [0; N] };
    let response = |first: i64, second: i64| {
        let mut r = vec![0; g.response_bytes()];
        r[..3].copy_from_slice(&first.to_le_bytes()[..3]);
        r[736..739].copy_from_slice(&second.to_le_bytes()[..3]);
        r
    };
    // The response takes the offset (1, 1, 0, ...) off again.
    let (minus, zero) = (response(Q - 1, Q - 1), response(0, 0));
    assert!(session::combine(&g, &pick, &[&minus, &zero]).is_some());
    assert!(session::combine(&g, &pick, &[&minus, &response(Q, 0)]).is_none());
    assert!(session::combine(&g, &pick, &[&minus, &zero[1..]]).is_none());
    // finish tests each row and each polynomial: a false value in the first row, and a long value in the first polynomial.
    let finish = |first: i64, high: Option<u32>| {
        let mut z = vec![[0; N]; 15];
        z[0][0] = first;
        let mut w1 = g.public().image(&z);
        w1.iter_mut().for_each(|x| *x = mldsa::round::high_bits(row.format.set(), x));
        w1[0][0] = high.unwrap_or(w1[0][0]);
        g.public().finish(&[0; 64], &z, &w1).is_some()
    };
    let edge = (1 << 19) - row.format.beta();
    assert_eq!((finish(0, Some(15)), finish(0, Some(2))), (true, false));
    assert_eq!((finish(edge - 1, None), finish(edge, None)), (true, false));
    assert!(session::sum_links(1, &[&[0; 24]]).is_some() && session::sum_links(1, &[&[0; 25]]).is_none());
}

#[test]
fn the_pad_covers_each_bit_of_a_cell() {
    // Opening zero sums under one seed gives the pad's negative, which follows the specification's stream.
    for row in rows() {
        let g = deal(row).0;
        let sums = vec![0; g.per_block() * g.cells_bytes()];
        let opened = session::open_sums(&g, &[1; 32], &[2], 3, &sums, &[[4; 32]]).expect("opens");
        let mut d = Draw::new("glaze/cell-pad", &[&[1; 32], &[2, 0], &[3, 0], &[4; 32], &1u64.to_le_bytes()]);
        for &cell in opened[1].iter().flatten() {
            let mut two = [0; 2];
            d.fill(&mut two);
            assert_eq!(cell.wrapping_add(u16::from_le_bytes(two)) % (1 << row.cell_bits), 0);
        }
        assert_eq!(opened[1].len(), row.format.k());
    }
}

#[test]
fn the_rotations_normal_values_are_box_and_mullers() {
    let (mut d, mut e) = (Draw::new("glaze/test", &[b"pair"]), Draw::new("glaze/test", &[b"pair"]));
    for j in 0..4096 {
        let (a, b) = quick::pair(&mut d);
        let (x, y) = (e.u64(), e.u64());
        let r = (-2.0 * ((x as f64 + 1.0) / 2f64.powi(64)).ln()).sqrt();
        let angle = core::f64::consts::TAU * (y >> 16) as f64 / 2f64.powi(48);
        let off = |got: i128, want: f64| (got as f64 / 2f64.powi(48) - want).abs();
        assert!(off(a, r * angle.cos()).max(off(b, r * angle.sin())) < 1e-11, "{j}");
    }
}

#[test]
fn a_response_is_masked_in_each_polynomial() {
    // An unmasked response has a deviation under 50,000 around zero, and a masked one is uniform mod q.
    for row in rows() {
        let (mut meter, seen) = (Meter::new(row.t), Rc::new(Cell::new(0)));
        let count = seen.clone();
        meter.tamper(move |hop, z| {
            if hop.from_party && hop.phase == Phase::Online && hop.step == 3 {
                for poly in z.chunks(736) {
                    let at = |i: usize| {
                        u32::from_le_bytes(poly[23 * i..23 * i + 4].try_into().unwrap()) & 0x7f_ffff
                    };
                    assert!((0..31).filter(|&i| (1_000_000..7_380_417).contains(&at(i))).count() > 12);
                    count.set(count.get() + 1);
                }
            }
            Some(z)
        });
        common::short(&mut meter, row, Seeds::Fixed("glaze/masks"), &|_| {}, &|_| {}).expect("signed");
        assert!(seen.get() >= row.t * row.format.l());
    }
}

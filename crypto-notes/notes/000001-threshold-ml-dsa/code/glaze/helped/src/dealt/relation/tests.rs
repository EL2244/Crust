//! Proofs on masks that are shared by plain Shamir sharing: true values give zero, and each false relation does not,
//! unless its rule is left out.
use super::lab::Dropped;
use super::*;
use crate::dealt::{attempt, gf};
use pingo::{hash, latent, names, params, score};

/// The points of t places on polynomials of degree (t - 1) / 2 through these values.
pub fn share(values: &[Fp], t: usize, s: &mut Stream) -> Vec<Vec<Fp>> {
    let all: Vec<Vec<Fp>> = values.iter().map(|_| (0..t / 2).map(|_| Fp::draw(s)).collect()).collect();
    let at = |x: Fp, c: &[Fp]| c.iter().fold(Fp::ZERO, |y, &a| (y + a) * x);
    (0..t)
        .map(|j| values.iter().zip(&all).map(|(&v, c)| v + at(Fp::small(j as u64 + 1), c)).collect())
        .collect()
}

/// The same in B.
pub fn share_small(values: &[u8], t: usize, s: &mut Stream) -> Vec<Vec<u8>> {
    let all: Vec<Vec<u8>> = values.iter().map(|_| (0..t / 2).map(|_| s.byte() & 31).collect()).collect();
    let at = |x: u8, c: &[u8]| c.iter().fold(0, |y, &a| gf::mul(y ^ a, x));
    (0..t).map(|j| values.iter().zip(&all).map(|(&v, c)| v ^ at(j as u8 + 1, c)).collect()).collect()
}

pub fn opened(points: &[Ext]) -> Ext {
    points.iter().enumerate().fold(Ext::ZERO, |y, (j, x)| y + x.scale(fp::lagrange(points.len(), j)))
}

pub fn opened_small(points: &[Big]) -> Big {
    points.iter().enumerate().fold(Big::ZERO, |y, (j, x)| y.plus(&x.scale(gf::lagrange(points.len(), j))))
}

/// A kappa that leaves room for the pad.
pub fn kappa(b: i64, d: &mut Draw) -> [i64; KAPPA] {
    core::array::from_fn(|t| if t == 0 { b / 8 } else { d.below(801) as i64 - 400 })
}

fn derived() -> Derived {
    let (t, n, f, active) = (25, 25, 12, 25);
    params::derive(&params::Row {
        t,
        n,
        f,
        active,
        dev1: 120_000,
        dev2: 21_250,
        b: 430,
        level: 206,
        chain: 15,
    })
}

/// An attempt on the limbs r, with all that a prover can change.
#[derive(Clone)]
struct Case {
    n: Numbers,
    c: [i64; 256],
    rotation: Vec<i32>,
    shifts: [u32; 2],
    a: [i64; DIM],
    u: [u32; 2],
    shell: usize,
    radius: i64,
    kappa: [i64; KAPPA],
    score: i64,
    mask: u16,
    twins: u16,
}

impl Case {
    fn new(seed: u8, r: Option<[u32; 2]>) -> Case {
        let (d, mut draw) = (derived(), Draw::new("pingo/test", &[&[seed]]));
        let (mut f, mut t) = (attempt::fix(&mut draw), attempt::twist(&[seed; 64], 0, 0, 0));
        if let Some(r) = r {
            t.shifts = [0, 1].map(|i| r[i].wrapping_sub(f.u[i]) & 0x1ffff);
        }
        let (kappa, c) = (kappa(d.b, &mut draw), names::challenge(&[seed; 48]).1);
        let whole = core::array::from_fn(|i| match i {
            0..128 => kappa[i],
            128 => 0,
            _ => -kappa[256 - i],
        });
        let l = attempt::draw(&mut draw, &mut f, &t);
        let score = score::rounded(&mut draw, &d, &whole, &c, &l).unwrap();
        let (mask, twins) = (draw.below(8192) as u16, draw.below(8192) as u16);
        let (n, rotation, radius) = (Numbers::new(&d), t.matrix(), latent::radius(&l));
        let (shifts, a, u, shell) = (t.shifts, f.base.a, f.u, l.shell);
        Case { n, c, rotation, shifts, a, u, shell, radius, kappa, score, mask, twins }
    }

    fn statement(&self) -> Statement<'_> {
        let sent = (self.score + LIFT - self.mask as i64).rem_euclid(8192) as u16;
        let (c, rotation, shifts) = (&self.c, &self.rotation[..], self.shifts);
        Statement { name: b"name", c, rotation, shifts, sent, chi: self.mask ^ self.twins }
    }

    fn witness(&self) -> Witness<'_> {
        let Case { a, u, shell, radius, kappa, score, mask, twins, .. } = self;
        let (u, shell, radius, score, mask, twins) = (*u, *shell, *radius, *score, *mask, *twins);
        Witness { a, u, shell, radius, kappa, score, mask, twins }
    }

    fn entries(&self) -> Vec<i128> {
        entries(&self.n, self.statement(), &self.witness()).0.to_vec()
    }

    /// The score that fits psi, and the entries on it.
    fn fit(&mut self, psi: i128) -> Vec<i128> {
        self.score = ((-(self.n.half as i128) - self.radius as i128 * psi + (1 << 24)) >> 25) as i64;
        let mut x = self.entries();
        let gap = ((self.score as i128) << 25) + self.n.half as i128 + self.radius as i128 * psi;
        x[at::PRODUCT] = psi;
        roots(&mut x, 7, self.n.theta as i128 - gap, GAP_SCAN, &mut 0);
        roots(&mut x, 8, self.n.theta as i128 + gap, GAP_SCAN, &mut 0);
        x
    }

    /// The same for the true psi.
    fn refit(&mut self) -> Vec<i128> {
        self.fit(self.entries()[at::PRODUCT])
    }

    /// The entries on another pad.
    fn padded(&mut self, change: fn(i128) -> i128) -> Vec<i128> {
        let ((kc, long), pad) = (turned(&self.c, &self.kappa), change(self.entries()[at::PAD]));
        let y = product(&self.rotation, &kc, pad as i64, &self.a) + (1 << 35);
        let (mut x, left) = (self.fit(y >> 36), (self.n.b as i128).pow(2) - long - pad * pad);
        (x[at::PAD], x[at::HIGH], x[at::LOW]) = (pad, (y >> 19) & 0x1ffff, y & 0x7ffff);
        let range = x[at::HIGH] * (0x1ffff - x[at::HIGH]);
        roots(&mut x, 4, left, squares::PAD, &mut 0);
        roots(&mut x, 5, 2 * pad - left, squares::PAD, &mut 0);
        roots(&mut x, 6, range, squares::RANK, &mut 0);
        x
    }

    /// The value that t checkers open on a proof, without some rules.
    fn check(&self, st: Statement, proof: &[u8], zero: &[Fp], t: usize, off: Dropped) -> Ext {
        let mut s = hash::xof("pingo/test", &[b"points"]);
        let (masks, kappa) = (share(zero, t, &mut s), share(&lift(&self.kappa), t, &mut s));
        let (twins, body) = (share(&spread(self.twins), t, &mut s), read(proof).unwrap());
        let full = |j: usize| point(&self.n, st, &body, &masks[j], &kappa[j], &twins[j]);
        let part = |j: usize| lab::point(&self.n, st, &body, &masks[j], &kappa[j], &twins[j], off);
        opened(&(0..t).map(|j| if off.equations == 0 { full(j) } else { part(j) }).collect::<Vec<_>>())
    }

    /// Whether these entries fail under all rules and pass without the named ones.
    fn caught(&self, st: Statement, x: &[Fp], rules: &[usize]) -> bool {
        let off = Dropped { equations: rules.iter().map(|r| 1 << r).sum() };
        // The weights of the rows stand in Z alone, so a prover that skips the rows folds as under all rules.
        let skip = Dropped { equations: off.equations & (1 << rule::ROWS) };
        let (zero, mut d) = (zero(), Draw::new("pingo/test", &[b"rows"]));
        let mut prove = |off| lab::prove(&self.n, st, self.witness(), x, &zero, &mut d, off).unwrap();
        let (held, dropped) = (prove(skip), prove(off));
        self.check(st, &held, &zero, 5, Dropped::default()) != Ext::ZERO
            && self.check(st, &dropped, &zero, 5, off) == Ext::ZERO
    }
}

fn zero() -> Vec<Fp> {
    let mut s = hash::xof("pingo/test", &[b"zero"]);
    (0..MASKS).map(|_| Fp::draw(&mut s)).collect()
}

fn field(x: &[i128]) -> Vec<Fp> {
    x.iter().map(|&v| Fp::signed(v)).collect()
}

#[test]
fn vector_numbers() {
    assert_eq!(Numbers::new(&derived()), Numbers { b: 260_197, half: 11_456_978, theta: 46_066_040 });
    let mut other = derived();
    other.b = 280_166;
    assert_eq!(Numbers::new(&other), Numbers { b: 280_166, half: 13_283_006, theta: 47_014_839 });
    assert_eq!((BODY, MASKS), (4980, 462));
}

/// X, Y and Z on arbitrary inputs, against the function claim of code/calc/variants/_dealt_present.py. The vectors are
/// read at 3, as polynomials.
#[test]
fn vector_of_the_claim() {
    let n = Numbers { b: 260_197, half: 11_456_978, theta: 46_066_040 };
    let entry = |i: i128| (1 - 2 * (i % 2)) * (i * i + 1) * 3i128.pow(i as u32 % 40);
    let x = field(&(0..ENTRIES as i128).map(entry).collect::<Vec<_>>());
    let kappa = field(&(0..128).map(|t| 7 * t * t - 900).collect::<Vec<_>>());
    let twins = field(&(0..13).map(|l| 5 * l + 2).collect::<Vec<_>>());
    let mut c = [0; 256];
    (0..49).for_each(|e| c[5 * e + e % 3] = if e % 3 == 0 { -1 } else { 1 });
    let at = |i: i32, j: i32| (i * j * 31 + 7 * i + j) % (1 << 23) - (1 << 22);
    let rotation: Vec<i32> = (0..257 * 257).map(|p| at(p / 257, p % 257)).collect();
    let st =
        Statement { name: b"", c: &c, rotation: &rotation, shifts: [12345, 67890], sent: 1234, chi: 4321 };
    let power = |x: u64| (0..50).fold(Fp::ONE, |p, _| p * Fp::small(x));
    let b: Vec<Ext> = (0..29).map(|i| Ext([0, 200, 400].map(|c| power(i + 2 + c)))).collect();
    let claim = claim(&n, st, &b, &x, &kappa, &twins, Ext([77, 78, 79].map(Fp::small)));
    let read = |v: &[Ext]| v.iter().rev().fold(Ext::ZERO, |s, &a| s.scale(Fp::small(3)) + a).0.map(Fp::value);
    assert_eq!((claim.x.len(), claim.y.len()), (437, 437));
    assert_eq!(
        read(&claim.x),
        [1128255069560194551400750, 107882006592410193069722, 822221361834273683192152]
    );
    assert_eq!(
        read(&claim.y),
        [943163191855725292718749, 1094046337302737816218272, 259209906871850515339271]
    );
    assert_eq!(
        read(&[claim.z]),
        [425251161305477382057351, 699799766419437323104768, 757805058502075600633279]
    );
}

#[test]
fn true_values_open_to_zero() {
    for (seed, t) in [(1, 5), (2, 7), (3, 9), (4, 25), (5, 5), (6, 5)] {
        let (case, zero) = (Case::new(seed, (seed == 6).then_some([1, 1])), zero());
        let (st, mut d) = (case.statement(), Draw::new("pingo/test", &[b"rows", &[seed]]));
        let proof = prove(&case.n, st, case.witness(), &zero, &mut d).unwrap();
        assert_eq!((proof.len(), case.check(st, &proof, &zero, t, Dropped::default())), (BODY, Ext::ZERO));
        assert!(seed != 6 || case.shell == 15);
        let leaf: Vec<Fp> =
            case.entries()[..LEAF].iter().zip(&zero).map(|(&x, &r)| Fp::signed(x) - r).collect();
        assert_eq!(read(&proof).unwrap().leaf(), leaf);
        let others = [
            Statement { name: b"nama", ..st },
            Statement { sent: st.sent ^ 1, ..st },
            Statement { chi: st.chi ^ 4, ..st },
            Statement { shifts: [st.shifts[0], st.shifts[1] ^ 1], ..st },
        ];
        assert!(others.iter().all(|&o| case.check(o, &proof, &zero, 5, Dropped::default()) != Ext::ZERO));
    }
}

#[test]
fn vector_of_a_proof() {
    let case = Case::new(14, None);
    let proof =
        prove(&case.n, case.statement(), case.witness(), &zero(), &mut Draw::new("pingo/test", &[])).unwrap();
    assert_eq!(harness::hex(&hash::bytes::<16>("pingo/test", &[&proof])), "dad6bf91dd7841df593462a3574fc87d");
}

#[test]
fn a_changed_byte_of_a_proof_is_caught() {
    let (case, zero) = (Case::new(7, None), zero());
    let st = case.statement();
    let proof = prove(&case.n, st, case.witness(), &zero, &mut Draw::new("pingo/test", &[b"rows"])).unwrap();
    for at in [0, 2589, 2590, 3089, 3090, 4049, 4050, 4409, 4410, 4949, 4950, 4979] {
        let mut other = proof.clone();
        other[at] ^= 1;
        assert_ne!(case.check(st, &other, &zero, 5, Dropped::default()), Ext::ZERO, "{at}");
    }
    for at in [0, 4040, 4410, 4970] {
        let mut other = proof.clone();
        other[at..at + 10].copy_from_slice(&fp::P.to_le_bytes()[..10]);
        assert_eq!(read(&other).err(), Some(Abort::Malformed));
        other[at] -= 1;
        assert!(read(&other).is_ok());
    }
    let mut long = proof.clone();
    long[4409] = 255;
    assert_eq!(read(&long).err(), Some(Abort::Test));
    assert!(read(&proof[1..]).is_err() && read(&[&proof[..], &[0]].concat()).is_err());
}

#[test]
fn an_honest_prover_refuses_false_values() {
    let changes: [fn(&mut Case); 6] = [
        |c| c.score += 3,
        |c| c.score -= 3,
        |c| c.shell = 12,
        |c| c.shell = 16,
        |c| c.radius = ENDS[c.shell] + 1,
        |c| c.a[0] += 9000,
    ];
    let refused = |c: &Case, st: Statement| {
        prove(&c.n, st, c.witness(), &zero(), &mut Draw::new("pingo/test", &[])).err()
    };
    let case = Case::new(8, Some([100_000, 70_000]));
    assert_eq!(refused(&case, case.statement()), None);
    for change in changes {
        let mut other = case.clone();
        change(&mut other);
        assert_eq!(refused(&other, other.statement()), Some(Abort::Own));
    }
    let st = case.statement();
    assert_eq!(refused(&case, Statement { chi: st.chi ^ 1, ..st }), Some(Abort::Own));
    assert_eq!(refused(&case, Statement { sent: st.sent ^ 1, ..st }), Some(Abort::Own));
}

#[test]
fn each_false_relation_is_caught_by_its_rule() {
    type Lie = fn(&mut Case) -> Vec<i128>;
    let low = [100_000, 70_000];
    let lies: [([u32; 2], Lie, &[usize]); 11] = [
        (low, |c| (c.a.iter_mut().for_each(|x| *x *= 2), c.refit()).1, &[rule::NORM]),
        (low, |c| ((c.shell, c.radius) = (12, ENDS[12]), c.refit()).1, &[rule::LIMB]),
        ([1, 70_000], |c| ((c.shell, c.radius) = (15, ENDS[15]), c.refit()).1, &[rule::LIMB + 1]),
        (low, |c| (c.radius = ENDS[0] + 5000, c.refit()).1, &[rule::RADIUS]),
        (low, |c| c.padded(|pad| pad + 1), &[rule::PAD_LONG]),
        (low, |c| c.padded(|pad| -pad), &[rule::PAD_SHORT]),
        (low, |c| c.fit(c.entries()[at::PRODUCT] + 2000), &[rule::SPLIT]),
        (
            low,
            |c| {
                let mut x = c.fit(c.entries()[at::PRODUCT] - 20);
                x[at::HIGH] += 20 << 17;
                x
            },
            &[rule::HIGH],
        ),
        (low, |c| (c.score += 3, c.entries()).1, &[rule::UP]),
        (low, |c| (c.score -= 3, c.entries()).1, &[rule::DOWN]),
        (
            low,
            |c| {
                c.radius = 2 * ENDS[1] - ENDS[2];
                let mut x = c.refit();
                (x[at::SHELL], x[at::SHELL + 1]) = (2, -1);
                roots(&mut x, 3, 0, squares::RADIUS, &mut 0);
                x
            },
            &[rule::BIT + 1, rule::BIT + 2],
        ),
    ];
    for (i, (r, lie, rules)) in lies.into_iter().enumerate() {
        let mut case = Case::new(9, Some(r));
        let x = field(&lie(&mut case));
        assert!(case.caught(case.statement(), &x, rules), "{i}");
    }
}

#[test]
fn rational_wraps_and_carries_are_caught() {
    let over = |x: i128, bits: u32| Fp::signed(x) * Fp::small(1 << bits).inverse();
    for (t, r, shell) in [(0, [100_000, 70_000], 12), (1, [1, 70_000], 15)] {
        let mut case = Case::new(10, Some(r));
        (case.shell, case.radius) = (shell, ENDS[shell]);
        let mut x = case.refit();
        roots(&mut x, 1 + t, 0, LIMB_SCAN, &mut 0);
        let mut x = field(&x);
        x[at::WRAP + t] = over(case.u[t] as i128 + case.shifts[t] as i128, 17);
        assert!(case.caught(case.statement(), &x, &[rule::BIT + 16 + t]));
    }
    let case = Case::new(10, None);
    let (st, mut x) =
        (Statement { sent: case.statement().sent ^ 64, ..case.statement() }, field(&case.entries()));
    x[at::CARRY] = over(st.sent as i128 + case.mask as i128 - case.score as i128 - 4096, 13);
    assert!(case.caught(st, &x, &[rule::BIT + 18]));
}

/// Each residue is a sum of squares modulo p, so only the rows stop a false score on long roots.
#[test]
fn long_roots_are_caught_by_the_rows() {
    let power = |x: Fp, e: u128| {
        (0..80).rev().fold(Fp::ONE, |y, b| if (e >> b) & 1 == 1 { y * y * x } else { y * y })
    };
    let mut case = Case::new(11, None);
    case.score += 50;
    let plain = case.entries();
    let gap = ((case.score as i128) << 25) + case.n.half as i128 + plain[at::RADIUS] * plain[at::PRODUCT];
    let mut x = field(&plain);
    for (g, n) in [(7, case.n.theta as i128 - gap), (8, case.n.theta as i128 + gap)] {
        let rest = |y: u64| Fp::signed(4 * n + 1) - Fp::small(y * y);
        let root = |y: u64| power(rest(y), (fp::P + 1) / 4);
        let y = (0..64).find(|&y| root(y) * root(y) == rest(y)).unwrap();
        x[at::ROOTS + 3 * g..][..3].copy_from_slice(&[root(y), Fp::small(y), Fp::ZERO]);
    }
    let (st, mut d) = (case.statement(), Draw::new("pingo/test", &[]));
    assert!(lab::prove(&case.n, st, case.witness(), &x, &zero(), &mut d, Dropped::default()).is_err());
    assert!(case.caught(st, &x, &[rule::ROWS]));
}

/// A false chi carries another mask to the prime, where the proof holds. Only the check in L finds it.
#[test]
fn a_false_chi_is_caught_in_the_second_field() {
    let (mut case, mut s) = (Case::new(12, None), hash::xof("pingo/test", &[b"chi"]));
    let bits = |x: u16| (0..13).map(|l| (x >> l) as u8 & 1).collect::<Vec<_>>();
    let (mask, twins) = (share_small(&bits(case.mask), 7, &mut s), share_small(&bits(case.twins), 7, &mut s));
    let open = |chi| {
        let one = |j: usize| small(chi, &mask[j], &twins[j], &mut hash::xof("pingo/test", &[b"weights"]));
        opened_small(&(0..7).map(one).collect::<Vec<_>>())
    };
    assert_eq!(open(case.statement().chi), Big::ZERO);
    case.mask ^= 32;
    let (st, zero) = (case.statement(), zero());
    let proof = prove(&case.n, st, case.witness(), &zero, &mut Draw::new("pingo/test", &[])).unwrap();
    assert_eq!(case.check(st, &proof, &zero, 7, Dropped::default()), Ext::ZERO);
    assert_ne!(open(st.chi), Big::ZERO);
}

/// The worst limb takes all tries of its scan, and the worst gap below 8 Theta + 3 takes 62.
#[test]
fn scans_serve_the_worst_values() {
    let fits = |n: u64, scan: Scan| squares::three(n, scan).iter().map(|x| x * x).sum::<i128>() == n as i128;
    let limb = 4 * 25_119 * (98_303 - 25_119) + 1;
    assert!(fits(limb, LIMB_SCAN) && !fits(limb, Scan { bits: 34, tries: 50 }));
    assert!(fits(317_834_113, GAP_SCAN) && !fits(317_834_113, Scan { bits: 30, tries: 61 }));
    assert_eq!([LIMB_SCAN.bits, GAP_SCAN.bits], [34, 30]);
    assert_eq!([LIMB_SCAN.tries, GAP_SCAN.tries], [51, 71]);
}

/// A short direction, a shell with no name and a carry of two fail test (E) with all else fitted.
#[test]
fn each_part_of_the_own_test_refuses() {
    let holds = |c: &Case, st: Statement| entries(&c.n, st, &c.witness()).1;
    let mut short = Case::new(8, Some([100_000, 70_000]));
    short.refit();
    assert!(holds(&short, short.statement()));
    short.a.iter_mut().for_each(|x| *x = *x * 127 / 128);
    short.refit();
    assert!(!holds(&short, short.statement()));
    let mut deep = Case::new(8, Some([0, 0]));
    deep.radius = 0;
    deep.refit();
    assert!(deep.shell == 15 && holds(&deep, deep.statement()));
    deep.shell = 16;
    assert!(!holds(&deep, deep.statement()));
    for mask in [0, 8191] {
        let mut case = Case::new(8, Some([100_000, 70_000]));
        case.mask = mask;
        let st = case.statement();
        assert!(holds(&case, st));
        assert_eq!(holds(&case, Statement { sent: st.sent + 8192, ..st }), mask == 0);
        assert!(!holds(&case, Statement { sent: st.sent + 16_384, ..st }));
    }
}

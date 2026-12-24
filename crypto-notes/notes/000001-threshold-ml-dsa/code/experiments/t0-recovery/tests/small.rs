//! The solvers on made-up rows under a small bound, where a few thousand rows pin the point.
use t0_recovery::{Certificate, Challenge, N, Projection, Row, Search, TAU, Verdict};

const BOUND: i32 = 2000;

/// SplitMix64.
struct Coins(u64);

impl Coins {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        (z ^ z >> 31) % n
    }

    fn challenge(&mut self) -> Challenge {
        let mut c = Challenge { at: [0; TAU], sign: [0; TAU] };
        let mut n = 0;
        while n < TAU {
            let at = self.below(N as u64) as u8;
            if !c.at[..n].contains(&at) {
                (c.at[n], c.sign[n]) = (at, 2 * self.below(2) as i8 - 1);
                n += 1;
            }
        }
        c
    }

    fn point(&mut self) -> [i32; N] {
        std::array::from_fn(|_| self.below(65) as i32 - 32)
    }

    /// A challenge c, and c x plus noise that is uniform up to BOUND.
    fn sample(&mut self, x: &[i32; N]) -> (Challenge, [i32; N]) {
        let c = self.challenge();
        (c, c.times(x).map(|v| v + self.below(2 * BOUND as u64 + 1) as i32 - BOUND))
    }
}

/// A search on samples of a point x. They are moved to fit x + shift X^0 as well, which a shift of 0 leaves as they are.
fn search(bound: i32, samples: usize, shift: i32) -> (Search, [i32; N]) {
    let mut coins = Coins(1);
    let x = coins.point();
    let mut second = x;
    second[0] += shift;
    let mut search = Search::new(bound);
    for n in 1..=samples {
        let (c, mut u) = coins.sample(&x);
        let y = c.times(&second);
        for j in 0..N {
            u[j] = u[j].clamp(y[j] - BOUND, y[j] + BOUND);
        }
        search.add(&c, &u);
        if n >= 64 && (n.is_power_of_two() || n == samples) {
            search.refine();
        }
    }
    (search, x)
}

#[test]
fn enough_samples_pin_the_point() {
    let (search, x) = search(BOUND, 6000, 0);
    assert!(matches!(search.verdict(), Verdict::Pinned(y) if *y == x));
    assert!(search.tight().unwrap().iter().all(|g| g.residue(&x) == BOUND));
}

#[test]
fn a_second_point_leaves_it_open() {
    let (search, _) = search(BOUND, 6000, 1);
    assert!(search.tight().unwrap().len() > 600);
    assert!(matches!(search.verdict(), Verdict::Open));
}

#[test]
fn too_few_samples_leave_it_open() {
    assert!(matches!(search(BOUND, 3300, 0).0.verdict(), Verdict::Open));
}

#[test]
fn a_bound_off_by_one_pins_nothing() {
    assert!(matches!(search(BOUND + 1, 6000, 0).0.verdict(), Verdict::Open));
    assert!(matches!(search(BOUND - 1, 6000, 0).0.verdict(), Verdict::Broken));
}

fn rows(coins: &mut Coins, m: usize) -> Vec<Row> {
    (0..m).map(|_| Row::new(&coins.challenge(), 0, 0)).collect()
}

#[test]
fn a_certificate_fits_its_rows_alone() {
    let mut rows = rows(&mut Coins(2), 700);
    let found = Certificate::find(&rows).unwrap();
    assert!(found.check(&rows));
    rows[3] = rows[3].negated();
    assert!(!found.check(&rows));
    rows[3] = rows[3].negated();
    let none = Certificate { weights: vec![0; 700], factor: found.factor.clone() };
    assert!(!none.check(&rows));
    let few = Certificate { weights: vec![1 << 20; 2], factor: vec![[0; N]; N] };
    assert!(!few.check(&[rows[0], rows[0].negated()]));
}

#[test]
fn find_gives_nothing_that_check_refuses() {
    // Rows 127 times as long span as well, but the rounded factor is too coarse for them.
    let rows = rows(&mut Coins(2), 2000);
    let long: Vec<Row> = rows.iter().map(|row| Row { sign: row.sign.map(|s| 127 * s), ..*row }).collect();
    assert!(Certificate::find(&rows).is_some());
    assert!(Certificate::find(&long).is_none());
}

#[test]
fn the_least_count_is_the_first_with_a_certificate() {
    let rows = rows(&mut Coins(2), 700);
    let m = Certificate::least(&rows).unwrap();
    assert!(Certificate::find(&rows[..m]).is_some() && Certificate::find(&rows[..m - 1]).is_none());
    assert_eq!(Certificate::least(&rows[..m]), Some(m));
    assert_eq!(Certificate::least(&rows[..m - 1]), None);
}

#[test]
fn rows_in_a_half_space_have_no_certificate() {
    let mut coins = Coins(3);
    let d = coins.point();
    let turn = |row: Row| if row.residue(&d) <= 0 { row } else { row.negated() };
    let all = rows(&mut coins, 2000);
    assert!(Certificate::find(&all).is_some());
    assert!(Certificate::find(&all.into_iter().map(turn).collect::<Vec<_>>()).is_none());
}

#[test]
fn projections_never_move_away_and_arrive() {
    let mut coins = Coins(4);
    let x = coins.point();
    let square = |p: &Projection| (0..N).map(|j| (p.point()[j] - x[j] as f64).powi(2)).sum::<f64>();
    let (mut right, mut tight) = (Projection::new(BOUND), Projection::new(BOUND - 8));
    let mut last = square(&right);
    for _ in 0..40000 {
        let (c, u) = coins.sample(&x);
        right.add(&c, &u);
        tight.add(&c, &u);
        assert!(square(&right) <= last + 1e-9);
        last = square(&right);
    }
    assert!(last < 0.25);
    assert!(square(&tight) > 0.25);
}

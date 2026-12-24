//! Runs the calls of the dealer on inputs that are marked secret (CT_EXAMPLE=ct-dealer bash ct.sh graupel-fhe): both
//! tests on keys, one main row of each kind and a lock row of each form. The outputs are opened at the end.
use graupel_fhe::dealer::{Dealer, lock_row, lock_row_linear, main_key_fits, opening_key_fits};
use graupel_fhe::opening::{DEGREE, LOCK_KEY_LEN, ROW};
use graupel_fhe::table::{Row, lock_rows, main_rows};

fn main() {
    let word = |k: usize| (k as u32).wrapping_mul(2_654_435_761) >> 5;
    let short = |from: usize, count: usize, size: i64| {
        Vec::from_iter((from..from + count).map(|k| ct::secret(word(k) as i64 % (2 * size + 1) - size)))
    };
    let uniform = |row: &Row| Vec::from_iter((0..row.primes.len() * row.count).map(|k| word(k) >> 4));
    let (main, opening, lock_key) = (short(1, 4 * DEGREE, 1), short(2, DEGREE, 1), short(3, LOCK_KEY_LEN, 1));
    println!("{} {}", ct::open(main_key_fits(&main)), ct::open(opening_key_fits(&opening)));

    let (signing, gamma) = (short(4, 11 * ROW, 4), short(5, ROW / 2, 1 << 20));
    let whole = Dealer::new(&main, &opening, &signing, &gamma);
    let linear = Dealer::linear(&main, &short(6, 4 * DEGREE, 1 << 20), &opening, &signing, &gamma);
    let (mut rows, error) = (Vec::new(), short(7, 4 * DEGREE, 40));
    for row in main_rows().iter().filter(|row| row.number == 0) {
        rows.extend(whole.stored(row, &uniform(row), &error));
    }
    let first = &main_rows()[0];
    rows.extend(linear.stored(first, &uniform(first), &error));
    for row in &lock_rows()[..4] {
        rows.extend(lock_row(row, &opening, &lock_key, &uniform(row), &error[..DEGREE]));
        rows.extend(&*lock_row_linear(row, &opening, &lock_key, &error[..DEGREE], &uniform(row)));
    }
    ct::open_slice(&rows);
    println!("{}", rows.iter().fold(0, |sum, word| sum ^ word));
}

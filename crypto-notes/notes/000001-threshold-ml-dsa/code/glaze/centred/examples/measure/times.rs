//! Times on one thread: medians of 31 samples for short calls, and of five runs or keys for Rate and Make, with their
//! quartiles. A first cell that is 0 modulo 16 makes a rule stop at its first admissible challenge, so such calls time
//! the search among the offsets with about five challenges. The word make=0 leaves Make out.
use crate::{Alone, REDUCED, kept, matrix};
use glaze::centred::{self, File};
use glaze::check::{self, Steps};
use glaze::draw::Draw;
use glaze::key::{self, Rest};
use glaze::list;
use glaze::nonce::Samplers;
use glaze::params::{self, Format, Q};
use glaze::steer::{self, Table};
use glaze_centred::Basis;
use harness::meter::thread_time;
use harness::{Row, Setting};

/// Prints the time of one of count calls, and gives it in ms.
fn show(what: &str, row: Row, count: f64) -> f64 {
    println!("{what}: {:.4} ms ({:.4} to {:.4})", row.value / count, row.low / count, row.high / count);
    row.value / count
}

fn short<T>(what: &str, count: f64, call: impl FnMut() -> T) -> f64 {
    show(what, Row::time("", &Setting::default(), what, call), count)
}

fn long(what: &str, runs: [f64; 5]) {
    show(what, Row::median("", &Setting::default(), what, &runs.map(|x| (x, 1))), 1.0);
}

pub fn run() {
    let (mut d, file) =
        (Draw::new("glaze-centred/test", &[b"times"]), || File::read(REDUCED).expect("a file"));
    let targets: Vec<_> = (0..64).map(|_| [0; 256].map(|_: u32| d.below(Q as u64) as u32)).collect();
    let tables = file();
    short("Centre", 64.0, || targets.iter().map(|w| tables.centre(w)[0]).max());
    for row in [12, 20, 26, 28].map(|x| list::row(x).expect("a row")) {
        println!("row {}", row.number);
        let (derived, k, l, mut public) =
            (params::derive(&row), row.format.k(), row.format.l(), matrix(row.format, 1));
        public.t0.iter_mut().flatten().for_each(|t| *t = d.below(8192) as i64 - 4095);
        let mut centred = Table::centred(&public, row.dev2, derived.cell, file());
        let plain = Table::new(&public, row.dev2, derived.cell);
        let mut cells: Vec<Vec<_>> =
            (0..32).map(|_| (0..k).map(|_| [0; 256].map(|_: u16| d.below(2048) as u16)).collect()).collect();
        let mut rule = |what: &str, table: &Table, low: u16| {
            cells.iter_mut().for_each(|x| x[0][0] = x[0][0] & !15 | low);
            short(what, 32.0, || {
                cells.iter().filter(|x| steer::steer(table, &[7; 64], x, 17).is_some()).count()
            })
        };
        let more = rule("SteerC", &centred, 1) - rule("Steer", &plain, 1);
        let search =
            [rule("Steer, first challenge", &plain, 0), rule("SteerC, first challenge", &centred, 0)];
        print!(
            "SteerC over Steer {more:.2} ms; four times the offsets add at most {:.2} ms",
            3.0 * search[0]
        );
        println!(" to Steer and {:.2} ms to SteerC", 3.0 * search[1]);
        let (three, two) =
            (Samplers::new(&derived), Samplers::with_variances(key::draw_variances(&derived), l, k));
        let more =
            short("n_0", 1.0, || three.draw(&mut d)) - short("n_0 with no Sample1", 1.0, || two.draw(&mut d));
        println!("Sample1 {more:.3} ms");
        if row.n == row.t {
            // A piece that passes, so that all steps run.
            let pieces = Samplers::with_variances(row.widths.map(|w| (w * w, 1_000_000)), l, k);
            let passes =
                |x: &Rest| check::run(&derived, x, &mut Steps { upper: [0; 3], target: [0; 128] }).is_ok();
            let rest =
                (0..99).map(|_| Rest { x: pieces.draw(&mut d), scale: 1 }).find(passes).expect("a piece");
            short("KeyCheck", 1.0, || passes(&rest));
        } else {
            let bd = centred::digest(&public.rho, REDUCED);
            long(
                "Rate",
                [0; 5].map(|_| thread_time(|| centred::rate(&mut centred, &row, &bd).expect("a pass")).1),
            );
        }
    }
    let make = |key: u8| {
        let public = matrix(Format::MlDsa65, key);
        let (mut basis, rows) = thread_time(|| Basis::make(&public, &Alone).expect("a basis"));
        [rows, rows + thread_time(|| basis.file(&[key; 32], &Alone, |_| true)).1]
    };
    if kept("make", 1) {
        let made = [1, 2, 3, 4, 5].map(make);
        long("Make, steps 1 to 4, on keys 1 to 5", made.map(|x| x[0]));
        long("Make, with one search for v0", made.map(|x| x[1]));
    }
}

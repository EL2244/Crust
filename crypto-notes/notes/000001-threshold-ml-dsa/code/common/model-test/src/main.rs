//! Prints one line for each input: run, time or text, the case's number and name, the input, a colon and the output or the word panic.
use core::time::Duration;

const EDGES: &[u64] = &[
    0,
    1,
    2,
    3,
    7,
    8,
    31,
    32,
    63,
    64,
    127,
    128,
    254,
    255,
    256,
    65_534,
    65_535,
    65_536,
    (1 << 31) - 1,
    1 << 31,
    (1 << 31) + 1,
    (1 << 32) - 1,
    1 << 32,
    (1 << 63) - 1,
    1 << 63,
    (1 << 63) + 1,
    u64::MAX - 1,
    u64::MAX,
    u64::MAX << 31,
    999_999_999,
];

struct Draw(u64);
impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    /// A small number, an edge, a number of any size, or a mix of these.
    fn word(&mut self, kind: u64) -> u64 {
        match if kind == 3 { self.next() % 3 } else { kind } {
            0 => self.next() % 4,
            1 => EDGES[self.next() as usize % EDGES.len()],
            _ => self.next() >> (self.next() % 64),
        }
    }
}

fn line(head: String, a: &[u64], f: impl FnOnce() -> Vec<u64> + std::panic::UnwindSafe) {
    let show = |v: &[u64]| v.iter().map(|x| format!(" {x}")).collect::<String>();
    let out = std::panic::catch_unwind(f).map_or(" panic".to_string(), |v| show(&v));
    println!("{head}{} :{out}", show(a));
}

fn main() {
    let count: u64 =
        std::env::args().nth(1).and_then(|x| x.parse().ok()).expect("a count of inputs for each case");
    std::panic::set_hook(Box::new(|_| {}));
    let mut d = Draw(66);
    for (case, name) in model_test::NAMES.iter().enumerate() {
        let script = name.starts_with("map_") && *name != "map_or" && *name != "map_err";
        for i in 0..count {
            let (head, tail) = (i % 4, if script { 2 } else { i / 4 % 4 });
            let mut a: Vec<u64> = (0..4).map(|_| d.word(head)).collect();
            let len = if script { d.next() % 40 } else { d.next() % 9 };
            a.extend((0..len).map(|_| if script { d.next() } else { d.word(tail) }));
            line(format!("run {case} {name}"), &a, || model_test::run(case as u32, &a));
        }
        // Each pair of edges at the first two words, under an even and an odd third word, and at the last two.
        for (&x, &y) in EDGES.iter().flat_map(|x| EDGES.iter().map(move |y| (x, y))).filter(|_| !script) {
            let (u, w, list) = (d.next() % 10 * 2, d.word(3), [d.word(3), d.word(0), d.word(0)]);
            for head in [[x, y, u, w], [x, y, u + 1, w], [u + 1, u, x, y]] {
                let a = [&head[..], &list[..d.next() as usize % 4]].concat();
                line(format!("run {case} {name}"), &a, || model_test::run(case as u32, &a));
            }
        }
    }
    for (case, name) in model_test::TIMES.iter().enumerate() {
        for i in 0..count {
            let mut a: Vec<u64> = (0..5).map(|_| d.word(i % 4)).collect();
            if i % 8 == 7 {
                (a[0], a[1], a[2]) = (u64::MAX - a[2] % 3, 999_999_999 - a[1] % 3, a[2] % 3);
            }
            (a[1], a[3], a[4]) = (a[1] % 1_000_000_000, a[3] % 1_000_000_000, a[4] as u32 as u64);
            // Every 16th input makes x + y the greatest Duration.
            if i % 16 == 15 {
                (a[0], a[1]) = (u64::MAX - a[2], 999_999_999 - a[3]);
            }
            let (x, y) = (Duration::new(a[0], a[1] as u32), Duration::new(a[2], a[3] as u32));
            line(format!("time {case} {name}"), &a, || model_test::time(case as u32, x, y, a[4] as u32));
        }
    }
    // The first word is the length of the first string, and the others are the characters of both.
    for (case, name) in model_test::TEXTS.iter().enumerate() {
        for i in 0..count {
            let mut letter = || char::from_u32((d.word(i % 4) % 0x11_0000) as u32).unwrap_or('\u{7ff}');
            let x: String = (0..i % 5).map(|_| letter()).collect();
            let y: String = if i % 3 == 0 { x.clone() } else { (0..i / 5 % 5).map(|_| letter()).collect() };
            let a: Vec<u64> = [i % 5].into_iter().chain(x.chars().chain(y.chars()).map(u64::from)).collect();
            line(format!("text {case} {name}"), &a, || model_test::text(case as u32, &x, &y));
        }
    }
}

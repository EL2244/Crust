//! Prints one line for each input: the word chain, the case's number and name, the input, a colon and the output or the word panic.

const EDGES: &[u64] = &[
    0,
    1,
    2,
    3,
    7,
    8,
    255,
    256,
    65_535,
    65_536,
    999_999_999,
    1_000_000_000,
    (1 << 32) - 1,
    1 << 32,
    (1 << 63) - 1,
    1 << 63,
    u64::MAX - 1,
    u64::MAX,
];

struct Draw(u64);
impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    /// A small number, an edge, a number of any size, a full word, or a mix of these.
    fn word(&mut self, kind: u64) -> u64 {
        match if kind == 4 { self.next() % 4 } else { kind } {
            0 => self.next() % 8,
            1 => EDGES[self.next() as usize % EDGES.len()],
            2 => self.next() >> (self.next() % 64),
            _ => self.next(),
        }
    }
}

fn line(case: usize, name: &str, a: &[u64]) {
    let show = |v: &[u64]| v.iter().map(|x| format!(" {x}")).collect::<String>();
    let out = std::panic::catch_unwind(|| chain_model_test::run(case as u32, a));
    println!("chain {case} {name}{} :{}", show(a), out.map_or(" panic".to_string(), |v| show(&v)));
}

fn main() {
    let count: u64 =
        std::env::args().nth(1).and_then(|x| x.parse().ok()).expect("a count of inputs for each case");
    std::panic::set_hook(Box::new(|_| {}));
    let mut d = Draw(67);
    for (case, name) in chain_model_test::NAMES.iter().enumerate() {
        // Long lists of full words drive the collections, and short lists go through the five kinds of word.
        for i in 0..2 * count {
            let long = i % 2 == 0;
            let mut a: Vec<u64> = (0..4).map(|_| d.word(if long { 3 } else { i / 2 % 5 })).collect();
            let len = d.next() % if long { 40 } else { 9 };
            a.extend((0..len).map(|_| d.word(if long { 3 } else { i / 10 % 5 })));
            line(case, name, &a);
        }
        // Each pair of edges at the first two words, at the next two, and at the first and the third.
        for (&x, &y) in EDGES.iter().flat_map(|x| EDGES.iter().map(move |y| (x, y))) {
            let (u, w, list) = (d.word(0), d.word(4), [d.word(4), d.word(0), d.word(0)]);
            for head in [[x, y, u, w], [u, w, x, y], [x, w, y, u]] {
                line(case, name, &[&head[..], &list[..d.next() as usize % 4]].concat());
            }
        }
    }
}

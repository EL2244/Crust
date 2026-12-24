//! The blocks that the built programs read from the long streams of one seed, and the term that AES in counter mode
//! adds for them (section 6 of proofs/serac.md, section 9 of specs/serac.md). Nothing runs: the regions come from the
//! plans. A stream of b blocks under one key adds b^2 / 2^129. The term sums over the streams of the seed that reads
//! most, for two hidden seeds, and leaves out spare strings.
//! cargo run --release -p serac --features lab --example streams
#[cfg(feature = "lab")]
mod count {
    use seed_engine::keys::{Long, Terms};
    use seed_engine::program::{Family, Parties, Plan, Program, Ring};
    use serac::order::Name;
    use serac::profile::{Kind, Profile};
    use serac::{attempts, keygen, kits, nonces};

    /// The text between two marks.
    fn between<'a>(text: &'a str, from: &str, to: &str) -> &'a str {
        let rest = text.split_once(from).expect("a field").1;
        rest.split_once(to).expect("its end").0
    }

    /// Stream, family and blocks of each region that is no copy, from the printed plan.
    fn regions(plan: &Plan) -> Vec<(String, Family, usize)> {
        let text = format!("{plan:?}");
        let numbers = |x: &str| -> Vec<usize> {
            x.split(|c: char| !c.is_ascii_digit()).filter_map(|y| y.parse().ok()).collect()
        };
        let own =
            between(&text, "regions: [", "], ties").split("Region {").filter(|r| r.contains("copy: None"));
        own.map(|r| {
            let (family, unit) = (between(r, "family: ", ", unit"), between(r, "unit: ", ", slot"));
            let family = match numbers(family)[..] {
                [] => Family::All,
                [set] => Family::One(set as u32),
                [owner, within] => Family::Known(owner, within as u32),
                _ => unreachable!(),
            };
            let bytes = match unit {
                "Word" | "Prime" | "Down" => 8,
                "String" | "Up" | "Small" => 4,
                _ => numbers(unit)[0],
            };
            let len = numbers(between(r, "len: ", ","))[0];
            (between(r, "stream: ", ",").to_string(), family, (bytes * len).div_ceil(16))
        })
        .collect()
    }

    /// The bytes of each stream at the seed that reads most, and the base-2 logarithm of the term.
    fn term(plan: &Plan) -> String {
        let (all, terms) = (regions(plan), plan.terms());
        let mut most = (0, [0; 4]);
        for set in (0..1u32 << terms.n).filter(|s| s.count_ones() as usize == terms.f) {
            let blocks = |stream: &str| {
                all.iter().filter(|r| r.0 == stream && r.1.holds(set)).map(|r| r.2).sum::<usize>()
            };
            let each = ["Source", "Mask", "Blind", "Release"].map(blocks);
            let squares: usize = each.iter().map(|b| b * b).sum();
            if squares > most.0 {
                most = (squares, each);
            }
        }
        let bytes = most.1.map(|b| (16 * b).to_string()).join(" | ");
        format!("{bytes} | {:.2}", (2.0 * most.0 as f64).log2() - 129.0)
    }

    /// The sources of Algorithm 8.
    fn release(terms: &Terms, t: usize) -> Plan {
        let (all, count) = ((1 << terms.n) - 1, terms.f + 1);
        let folds = terms.slots == 1;
        let mut p =
            Program::new(terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds });
        p.source_in_all_slots(count);
        for keeper in terms.n - t..terms.n - t + count {
            for (ring, values) in [(Ring::K, 2), (Ring::F, 1), (Ring::P, 6)] {
                p.source(Family::Known(keeper, 0), ring, values);
            }
        }
        for (ring, values) in [(Ring::F, count), (Ring::P, 6 * count), (Ring::K, count)] {
            p.source(Family::All, ring, values);
        }
        p.outside().expect("a plan")
    }

    pub fn main() {
        println!(
            "T of N | program | bytes of the streams source | mask | blind | release | log2 of the term"
        );
        for (t, n, f) in
            [(2, 3, 1), (3, 5, 2), (5, 5, 2), (5, 9, 4), (5, 7, 2), (7, 10, 3), (9, 13, 4), (17, 25, 8)]
        {
            let p = Profile::row(t, n, f, 2).expect("a row");
            let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.cores.slots };
            let (all, signers) = ((1u32 << n) - 1, ((1u32 << t) - 1) << (n - t));
            let nonce = |index| Some(Name { batch: [0; 64], index });
            let names: Vec<Vec<_>> = (0..128).map(|k| vec![nonce(k), None, None]).collect();
            let show = |name: &str, plan: Plan| println!("{t} of {n} | {name} | {}", term(&plan));
            show("a key", keygen::Layout::new(&p, &terms).unwrap().1);
            show(
                "128 attempts on new cores",
                attempts::Layout::new(&p, &terms, (signers, all, 0), &names).unwrap().1,
            );
            for count in [36, 128] {
                show(&format!("{count} nonces"), nonces::plan(&p, &terms, signers, all, count).unwrap());
            }
            for count in [256, 1024] {
                show(&format!("{count} kits"), kits::plan(&p, &terms, signers, all, count).unwrap());
            }
            if p.kind == Kind::Second {
                show("a release", release(&terms, t));
            }
        }
    }
}

fn main() {
    #[cfg(feature = "lab")]
    count::main();
    #[cfg(not(feature = "lab"))]
    println!("this example needs the feature lab");
}

//! The numbers that the built programs read from the long streams of one seed (proofs/serac-streams.md). Nothing runs:
//! the regions come from the plans. For each row and program it prints, for each stream, the most blocks, tested strings
//! of four bytes and tested strings of eight bytes that one seed reads, and the block at which the last region ends.
//! Strings count by whole blocks, since a reader also tests the fill of a last block. Attempts take the most over all
//! stages and turns. It stops if two regions that are no copies share a block, if a copy reads another unit, or if a
//! sealed profile has other regions than the plain one.
//! cargo run --release -p serac --features lab --example stream_caps
#[cfg(feature = "lab")]
mod count {
    use seed_engine::keys::{Long, Terms};
    use seed_engine::program::{Family, Parties, Plan, Program, Ring};
    use serac::order::Name;
    use serac::profile::{Kind, Profile};
    use serac::{attempts, keygen, kits, nonces};

    struct Region {
        stream: usize,
        family: Family,
        unit: String,
        len: usize,
        start: usize,
        blocks: usize,
        copy: Option<usize>,
    }

    /// The text between two marks.
    fn between<'a>(text: &'a str, from: &str, to: &str) -> &'a str {
        let rest = text.split_once(from).expect("a field").1;
        rest.split_once(to).expect("its end").0
    }

    fn numbers(x: &str) -> Vec<usize> {
        x.split(|c: char| !c.is_ascii_digit()).filter_map(|y| y.parse().ok()).collect()
    }

    /// All regions, from the printed plan.
    fn regions(plan: &Plan) -> Vec<Region> {
        let text = format!("{plan:?}");
        let all = between(&text, "regions: [", "], ties").split("Region {").skip(1);
        all.map(|r| {
            let unit = between(r, "unit: ", ", slot").to_string();
            let family = match numbers(between(r, "family: ", ", unit"))[..] {
                [] => Family::All,
                [set] => Family::One(set as u32),
                [owner, within] => Family::Known(owner, within as u32),
                _ => unreachable!(),
            };
            let bytes = match &unit[..] {
                "Word" | "Prime" | "Down" => 8,
                "String" | "Up" | "Small" => 4,
                _ => numbers(&unit)[0],
            };
            let stream =
                ["Source", "Mask", "Blind", "Release"].iter().position(|s| *s == between(r, "stream: ", ","));
            let len = numbers(between(r, "len: ", ","))[0];
            let (start, copy) = (numbers(between(r, "start: ", "}"))[0], numbers(between(r, "copy: ", ",")));
            let (stream, blocks) = (stream.expect("a stream"), (bytes * len).div_ceil(16));
            Region { stream, family, unit, len, start, blocks, copy: copy.first().copied() }
        })
        .collect()
    }

    /// For each family and stream: blocks, tested strings of four bytes and of eight bytes.
    type Sums = Vec<(Family, [[usize; 3]; 4])>;
    /// For each stream: the most of these that one seed reads, and the end of the last region.
    type Caps = [[usize; 4]; 4];

    fn sums(plan: &Plan) -> (Sums, [usize; 4]) {
        let (all, mut ends, mut families) = (regions(plan), [0; 4], Sums::new());
        for r in &all {
            if let Some(first) = r.copy {
                let o = &all[first];
                assert!((o.stream, &o.unit, o.len, o.start) == (r.stream, &r.unit, r.len, r.start));
                assert!(o.family == r.family && o.copy.is_none());
                continue;
            }
            assert!(r.start >= ends[r.stream]);
            ends[r.stream] = r.start + r.blocks;
            if !families.iter().any(|x| x.0 == r.family) {
                families.push((r.family, [[0; 3]; 4]));
            }
            let here = &mut families.iter_mut().find(|x| x.0 == r.family).unwrap().1[r.stream];
            here[0] += r.blocks;
            here[1] += if r.unit == "String" { 4 * r.blocks } else { 0 };
            here[2] += if r.unit == "Prime" || r.unit == "Down" { 2 * r.blocks } else { 0 };
        }
        (families, ends)
    }

    fn caps(plan: &Plan) -> Caps {
        let ((families, ends), terms, mut most) = (sums(plan), plan.terms(), [[0; 4]; 4]);
        for set in (0..1u32 << terms.n).filter(|s| s.count_ones() as usize == terms.f) {
            let mut here = [[0; 3]; 4];
            for (_, each) in families.iter().filter(|x| x.0.holds(set)) {
                for i in 0..12 {
                    here[i / 3][i % 3] += each[i / 3][i % 3];
                }
            }
            for i in 0..12 {
                most[i / 3][i % 3] = most[i / 3][i % 3].max(here[i / 3][i % 3]);
            }
        }
        for s in 0..4 {
            most[s][3] = ends[s];
        }
        most
    }

    /// By how many blocks or strings the families of a plan pass those of the largest one, in all.
    fn above(plan: &Plan, largest: &Sums) -> usize {
        let over = |(family, each): &(Family, [[usize; 3]; 4])| {
            let top = largest.iter().find(|x| x.0 == *family).map_or([[0; 3]; 4], |x| x.1);
            (0..12).map(|i| each[i / 3][i % 3].saturating_sub(top[i / 3][i % 3])).sum::<usize>()
        };
        sums(plan).0.iter().map(over).sum()
    }

    /// The most levels that a ring of the check has.
    fn levels(plan: &Plan) -> usize {
        let text = format!("{plan:?}");
        let rings = text.split("Folds {").skip(1);
        rings.map(|x| numbers(between(x, "blocks: [", "]")).len()).max().unwrap_or(0)
    }

    fn larger(a: Caps, b: Caps) -> Caps {
        core::array::from_fn(|s| core::array::from_fn(|i| a[s][i].max(b[s][i])))
    }

    /// Stops unless the sealed form of a profile gives a plan with the same regions.
    fn same_if_sealed(p: &Profile, plan: impl Fn(&Profile) -> Plan) {
        #[cfg(feature = "sealed")]
        {
            let text = |p: &Profile| between(&format!("{:?}", plan(p)), "regions: [", "], ties").to_string();
            assert!(text(p) == text(&Profile { sealed: true, ..*p }));
        }
        #[cfg(not(feature = "sealed"))]
        let _ = (p, plan);
    }

    /// The sources of Algorithm 8, for the first keeper and the slot of the kit. The crate keeps this program private,
    /// so it is written again here.
    fn release(terms: &Terms, first: usize, slot: usize) -> Plan {
        let (all, count) = ((1 << terms.n) - 1, terms.f + 1);
        let folds = terms.slots == 1;
        let mut p =
            Program::new(terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds });
        p.source_in_all_slots(count);
        for keeper in first..first + count {
            for (ring, values) in [(Ring::K, 2), (Ring::F, 1), (Ring::P, 6)] {
                p.source(Family::Known(keeper, 0), ring, values);
            }
        }
        p.source(Family::All, Ring::F, count);
        p.source(Family::All, Ring::P, 6 * count);
        p.turn_to(slot);
        p.source(Family::All, Ring::K, count);
        p.outside().expect("a plan")
    }

    pub fn main() {
        println!(
            "T N f slots | program | source; mask; blind; release: blocks, strings of 4 bytes, of 8 bytes, end"
        );
        let rows = [
            (2, 3, 1),
            (3, 3, 1),
            (3, 5, 2),
            (5, 5, 2),
            (5, 9, 4),
            (3, 4, 1),
            (5, 7, 2),
            (7, 10, 3),
            (9, 13, 4),
            (17, 25, 8),
        ];
        let (mut over, mut depth) = (0, 0);
        for (t, n, f) in rows {
            let p = Profile::row(t, n, f, 2).expect("a row");
            let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.cores.slots };
            let (all, signers) = ((1u32 << n) - 1, ((1u32 << t) - 1) << (n - t));
            let show = |name: &str, c: Caps| {
                let cells = c.map(|x| x.map(|y| y.to_string()).join(" ")).join("; ");
                println!("{t} {n} {f} {} | {name} | {cells}", terms.slots);
            };
            let mut most = [[0; 4]; 4];
            for stages in 1..=3 {
                let p = Profile::row(t, n, f, stages).expect("a row");
                // The first new parts are new, and the others are carried.
                let under = |p: &Profile, count: usize, new: usize, turn: usize| {
                    let name = |index: usize| Some(Name { batch: [0; 64], index });
                    let part = |i: usize| if i < new { None } else { name(i) };
                    let parts = |k: usize| {
                        [name(k)].into_iter().chain((0..stages).map(move |s| part(k * stages + s)))
                    };
                    let names: Vec<Vec<_>> = (0..count).map(|k| parts(k).collect()).collect();
                    attempts::Layout::new(p, &terms, (signers, all, turn), &names).unwrap().1
                };
                let batch = |count: usize, new: usize, turn: usize| under(&p, count, new, turn);
                same_if_sealed(&p, |p| under(p, 128, 128 * stages, 0));
                for turn in 0..t {
                    most = larger(most, caps(&batch(128, 128 * stages, turn)));
                }
                depth = depth.max(levels(&batch(128, 128 * stages, 0)));
                let largest = sums(&batch(128, 128 * stages, 0)).0;
                for count in 1..128 {
                    over = over.max(above(&batch(count, count * stages, 0), &largest));
                }
                for new in 0..128 * stages {
                    over = over.max(above(&batch(128, new, 0), &largest));
                }
            }
            show("128 attempts", most);
            let nonces = |count| nonces::plan(&p, &terms, signers, all, count).unwrap();
            let kits = |count| kits::plan(&p, &terms, signers, all, count).unwrap();
            let largest = (sums(&nonces(128)).0, sums(&kits(1024)).0);
            over = over.max((1..128).map(|count| above(&nonces(count), &largest.0)).max().unwrap());
            over = over.max((1..1024).map(|count| above(&kits(count), &largest.1)).max().unwrap());
            same_if_sealed(&p, |p| nonces::plan(p, &terms, signers, all, 128).unwrap());
            same_if_sealed(&p, |p| kits::plan(p, &terms, signers, all, 1024).unwrap());
            same_if_sealed(&p, |p| keygen::Layout::new(p, &terms).unwrap().1);
            for count in [36, 128] {
                show(&format!("{count} nonces"), caps(&nonces(count)));
            }
            for count in [256, 1024] {
                show(&format!("{count} kits"), caps(&kits(count)));
            }
            show("key", caps(&keygen::Layout::new(&p, &terms).unwrap().1));
            if p.kind == Kind::Second {
                show(
                    "release",
                    (0..terms.slots).map(|s| caps(&release(&terms, n - t, s))).reduce(larger).unwrap(),
                );
            }
        }
        println!("smaller bodies pass the largest one of their kind by at most {over} blocks");
        println!("the check of 128 attempts on new blocks has at most {depth} levels");
    }
}

fn main() {
    #[cfg(feature = "lab")]
    count::main();
    #[cfg(not(feature = "lab"))]
    println!("this example needs the feature lab");
}

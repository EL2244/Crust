//! The residues that the long streams of one seed give under one name, and what refused strings cost on them.
//! A value whose string and 32 spares are all refused reads as 0 (sections 1 and 10 of specs/seed-engine.md), so the
//! values under one name lie within delta of uniform, the sum of these chances. The claims in
//! lean/ExactSeeds/Specified and lean/ExactSeeds/SlotSpecified pay delta for each key and call that reads, and ask for
//! 2^-129 in all. The counts are those of this crate's programs, beside those of the larger frames on which Lean shows
//! that the premises can be met. Pads and covers read on until a value is good, so they add nothing.
//! cargo run --release -p yedoma --features lab --example streams
#[cfg(feature = "lab")]
#[path = "../tests/common/mod.rs"]
mod common;

#[cfg(not(feature = "lab"))]
fn main() {
    eprintln!("this example needs the feature lab");
}

#[cfg(feature = "lab")]
fn main() {
    counts::main();
}

#[cfg(feature = "lab")]
mod counts {
    use crate::common::{self, World};
    use harness::Meter;
    use harness::meter::To;
    use harness::seed::Seeds;
    use seed_engine::keys::Long;
    use seed_engine::program::{Family, Plan, Unit, members};
    use std::collections::BTreeMap;
    use yedoma::coordinator::Turn;
    use yedoma::items::{Named, New, Order};
    use yedoma::layout::Layout;
    use yedoma::profile::{Code, Profile};
    use yedoma::{Approval, keygen::Host};

    /// A region that reads strings of its own: family, name, whether they have ten bits, and their count.
    type Strings = (Family, usize, bool, usize);

    fn field<'a>(region: &'a str, name: &str, next: &str) -> &'a str {
        let from = region.find(name).expect("a field") + name.len();
        &region[from..from + region[from..].find(next).expect("the next field")]
    }

    fn numbers(text: &str) -> Vec<usize> {
        text.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect()
    }

    /// The regions of strings, read from the printed form of the plan, and the blocks of all regions.
    fn regions(plan: &Plan) -> (Vec<Strings>, usize) {
        let text = format!("{plan:?}");
        let (mut out, mut ends) = (Vec::new(), BTreeMap::new());
        for region in field(&text, "regions: [", "], ties: ").split("Region {").skip(1) {
            if field(region, "copy: ", ",") != "None" {
                continue;
            }
            let named = field(region, "family: ", ", unit");
            let family = match numbers(named)[..] {
                [] => Family::All,
                [set] => Family::One(set as u32),
                [owner, set] => Family::Known(owner, set as u32),
                _ => panic!("another family"),
            };
            assert_eq!(format!("{family:?}"), named);
            let unit = match field(region, "unit: ", ",") {
                "Word" => Unit::Word,
                "String" => Unit::String,
                "Short" => Unit::Short,
                _ => panic!("another unit"),
            };
            let (name, len) =
                (numbers(field(region, "name: ", ")")), numbers(field(region, "len: ", ","))[0]);
            // In its range each region starts where the one before it ends, so none is missed.
            let start = numbers(field(region, "start: ", "}"))[0];
            let end = ends.entry((field(region, "stream: ", ","), name.clone(), start >> 32)).or_insert(0);
            assert_eq!(start % (1 << 32), *end);
            *end += unit.blocks(len);
            if unit != Unit::Word {
                out.push((family, name[0], unit == Unit::Short, len));
            }
        }
        (out, ends.values().sum())
    }

    /// The strings modulo p and modulo q of all regions, and the most that one set of f holders reads.
    fn count(p: &Profile, regions: &[Strings]) -> ([usize; 2], [usize; 2]) {
        let mut families: Vec<(Family, [usize; 2])> = Vec::new();
        for &(family, _, short, len) in regions {
            if !families.iter().any(|x| x.0 == family) {
                families.push((family, [0; 2]));
            }
            families.iter_mut().find(|x| x.0 == family).unwrap().1[!short as usize] += len;
        }
        let sum = |keep: &dyn Fn(Family) -> bool| {
            families.iter().filter(|x| keep(x.0)).fold([0, 0], |a, x| [a[0] + x.1[0], a[1] + x.1[1]])
        };
        let sets = (0u32..1 << p.n).filter(|u| u.count_ones() as usize == p.f);
        let most = sets.map(|u| sum(&|family| family.holds(u)));
        (sum(&|_| true), most.fold([0, 0], |a, x| [a[0].max(x[0]), a[1].max(x[1])]))
    }

    /// log2 of delta for these counts of strings.
    fn delta(strings: [usize; 2]) -> f64 {
        let (short, long) = (3.0f64 / 1024.0, 8191.0f64 / 8388608.0);
        (strings[0] as f64 * short.powi(33) + strings[1] as f64 * long.powi(33)).log2()
    }

    fn show(what: &str, p: &Profile, plan: &Plan) -> f64 {
        let (regions, blocks) = regions(plan);
        let (all, most) = count(p, &regions);
        println!(
            "{what}: {blocks} blocks; strings modulo p {} (one seed at most {}), modulo q {} ({}); delta 2^{:.2}",
            all[0],
            most[0],
            all[1],
            most[1],
            delta(all)
        );
        delta(all)
    }

    /// The products that step 7 of Algorithm 5 in specs/yedoma.md keeps: the powers 2 to 2^b - 1 of each digit.
    fn powers(attempts: usize) -> usize {
        let parts = [(26, 6, 5), (17, 5, 5), (15, 5, 4)];
        attempts * parts.iter().map(|(slots, a, b)| slots * ((1 << a) + (1 << b) - 4)).sum::<usize>()
    }

    /// A first batch on new parts.
    fn batch(p: &Profile, attempts: usize, gates: usize) -> Plan {
        let new = |i| match p.code() {
            Code::Leaders(_) => New { turn: i * p.m / attempts, slot: 0 },
            _ => New { turn: 0, slot: p.bit_slot(i, attempts) },
        };
        let parts: Vec<_> = (0..attempts).map(new).collect();
        let named = (0..attempts).map(|i| [Named::New(i), Named::New(i)]).collect();
        let order = Order { online: 0, kept: parts.clone(), fresh: parts, attempts: named, gates };
        Layout::new(p, &common::terms(p, Long::Aes), (1 << p.m) - 1, &order, &[], 0).expect("a layout").1
    }

    fn keygen(p: &Profile) -> Plan {
        let mut host = Host::new(p, &common::terms(p, Long::Aes), &[5; 64]).expect("a program");
        host.round(&vec![vec![1; 64]; p.n]).expect("a request");
        host.layout().0.clone()
    }

    /// The most strings under the name of one attempt, over the runs up to some signatures on ideal batches.
    fn runs(p: &Profile, signatures: usize) -> [usize; 2] {
        let (mut w, mut m) = (World::dealt(p, Long::Aes, Seeds::Fixed("streams")), Meter::new(p.n));
        w.ideal = Some(Default::default());
        let mut most = [0; 2];
        for i in 0..signatures {
            let message = [i as u8];
            let approval = Approval::new(w.parties[0].group(), b"", &message).expect("a short context");
            let (ids, approvers) = (members(w.coordinator.sets().0), w.coordinator.sets().1);
            let mut turn = w.coordinator.begin(b"", &message).expect("a start");
            loop {
                if let Some((_, _, relay)) = w.coordinator.live() {
                    let mut names = BTreeMap::new();
                    for (_, name, short, len) in regions(relay.plan()).0 {
                        names.entry(name).or_insert([0; 2])[!short as usize] += len;
                    }
                    most = names.values().fold(most, |a, x| [a[0].max(x[0]), a[1].max(x[1])]);
                }
                turn = match turn {
                    Turn::Signed(_) => break,
                    Turn::Empty(close) => {
                        for (k, b) in close.iter().enumerate() {
                            w.parties[ids[k]].sign(None, b).expect("a close");
                        }
                        w.batch(&mut m, 32).expect("a batch");
                        w.coordinator.resume().expect("a turn")
                    }
                    Turn::Send(sent) => {
                        let answers = m.round(&ids, &mut w.parties, To::Each(&sent), |j, party, b| {
                            party.sign((approvers >> j & 1 == 1).then_some(&approval), b)
                        });
                        w.coordinator.round(&common::of(&ids, answers).expect("answers")).expect("a turn")
                    }
                };
            }
        }
        most
    }

    /// The bound perStep of lean/SeedEngine/Keyed/Statement/Worlds.lean beside a corrupt set: one seed, n + 1 reads for
    /// each pair of honest holders, and the keys for covers that the set misses.
    fn per_step(p: &Profile, corrupt: u32) -> f64 {
        let honest = p.n - corrupt.count_ones() as usize;
        let covers = common::terms(p, Long::Aes).covers().iter().filter(|&&b| b & corrupt == 0).count();
        ((1 + (p.n + 1) * honest * (honest - 1) / 2 + covers) as f64).log2()
    }

    /// The residues in the type of a batch's stream in Lean, used or not, for the bound n on indices and the columns of
    /// a group (sum_col and sum_place in lean/ExactSeeds/Joined/Witness/LongBits.lean). Link, check and blinds are left
    /// out.
    fn frame(n: usize, columns: usize) -> [usize; 2] {
        [(9 * columns + 384) * n, (2 * columns + 3) * n]
    }

    pub fn main() {
        println!("one value: modulo p 2^{:.1}, modulo q 2^{:.1}", delta([1, 0]), delta([0, 1]));
        // The frames and the first sizes are those of Witness/Met.lean in Specified and of Witness/Batches.lean in
        // SlotSpecified. A party takes up to 64 attempts, parts of a kind and gates. The corrupt set on slots lies in
        // one group of anchors, which leaves the most keys for covers hidden.
        let rows = [
            (Profile::least(4), 32, 0xf, frame(49161, 18)),
            (Profile::packed(8), 36, 0xaaaa, frame(55575, 50)),
        ];
        for (p, first, corrupt, frame) in rows {
            println!("{} holders, f = {}, slots {}", p.n, p.f, p.slots);
            let key = show("  key generation", &p, &keygen(&p));
            let steps = [per_step(&p, 0), per_step(&p, corrupt)];
            println!("  reads in a step: 2^{:.2} with nobody corrupt, 2^{:.2} with f", steps[0], steps[1]);
            let cap = |d: f64| format!("2^{:.2}, 2^{:.2}", -129.0 - d - steps[0], -129.0 - d - steps[1]);
            for size in [first, 64] {
                let what = format!("  batch of {size} attempts and gates");
                let d = show(&what, &p, &batch(&p, size, size)).max(key);
                println!("    masks of powers among these, by Algorithm 5: {}", powers(size));
                println!("    calls that read up to {}", cap(d));
            }
            let d = delta(frame);
            println!(
                "  the frame in Lean: strings modulo p {}, modulo q {}; delta 2^{d:.2}",
                frame[0], frame[1]
            );
            println!("    calls that read up to {}", cap(d));
        }
        for p in [Profile::least(4), Profile::packed(4)] {
            let most = runs(&p, 20);
            println!(
                "{} holders, slots {}, an attempt in the runs of 20 signatures: strings modulo p {}, modulo q {}; \
                 delta 2^{:.2}",
                p.n,
                p.slots,
                most[0],
                most[1],
                delta(most)
            );
        }
    }
}

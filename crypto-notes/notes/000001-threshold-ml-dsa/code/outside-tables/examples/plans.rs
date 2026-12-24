//! Counts on the built programs, with no run: the blocks that a batch reads from the four long streams of one seed, the
//! term for AES in counter mode that they give, and the bytes that a helper sends in a batch. A stream of B blocks under
//! one key adds B^2 / 2^129. Spare strings are left out. With outside signers one seed is hidden, and a signature takes
//! 1.8 attempts (proofs/outside-tables.md, sections 5 and 6). The last lines count the batch of Frazil itself, with the
//! pieces of all holders, under two hidden seeds (proofs/serac-keys.md, section 3).
//! cargo run --release -p outside-tables --features lab --example plans
use frazil::profile::Form;
use outside_tables::order::Order;
use outside_tables::profile::Profile;
use seed_engine::keys::{Long, Terms};
use seed_engine::program::Plan;

/// The text after this key in a printed region, up to the next comma or bracket.
fn field<'a>(region: &'a str, key: &str) -> &'a str {
    let rest = &region[region.find(key).expect("a field") + key.len()..];
    &rest[..rest.find([',', ' ', ')', '}']).expect("an end")]
}

/// The blocks of the streams source, mask and blind: the end of the last region of each.
fn blocks(plan: &Plan) -> [usize; 3] {
    let mut ends = [0; 3];
    for region in format!("{plan:?}").split("Region {").skip(1) {
        let (len, start): (usize, usize) =
            (field(region, "len: ").parse().unwrap(), field(region, "start: ").parse().unwrap());
        let bytes = match field(region, "unit: ") {
            "Word" | "Prime" | "Down" | "Large" => 8 * len,
            "String" | "Up" | "Small" => 4 * len,
            "Short" => 4 * len.div_ceil(3),
            number => number.strip_prefix("Number(").unwrap().parse::<usize>().unwrap() * len,
        };
        let at = ["Source", "Mask", "Blind"].iter().position(|&s| s == field(region, "stream: ")).unwrap();
        ends[at] = ends[at].max(start + bytes.div_ceil(16));
    }
    ends
}

/// The blocks of the stream of pieces (specs/outside-tables.md, section 4).
fn pieces(p: &Profile, o: &Order) -> usize {
    64 * o.counts[0] + o.counts[1] * (p.wires()[0] + 1 + 4 * p.wires()[1]) / 2
}

/// The mean over helpers of salt, rounds, verdict and hand-off, in kB.
#[cfg(feature = "lab")]
fn sent(p: &Profile, o: &Order, plan: &Plan) -> f64 {
    let last: usize = plan.rings().iter().map(|r| r.bytes(1)).sum();
    let rounds = |j| (1..=plan.rounds()).map(|r| plan.sent(r, j)).sum::<usize>();
    let each = |j| rounds(j) + 64 + (32 + last) * (p.m - 1) + outside_tables::hand::sent_bytes(p, o, j);
    (0..p.m).map(each).sum::<usize>() as f64 / p.m as f64 / 1e3
}
#[cfg(not(feature = "lab"))]
fn sent(_: &Profile, _: &Order, _: &Plan) -> f64 {
    f64::NAN
}

/// Sources and masks of 36 attempts by specs/frazil.md, section 4: bits and lifts on two or four bytes, and one bit for
/// each of the 55 and 74 gates of a place that is not kept under a lift.
fn control() {
    let p = Profile::row(4, 1, 25, 17).expect("a row");
    let terms = Terms { n: 4, f: 1, holders: [0; 64], long: Long::Aes, slots: 2 };
    let o = Order { counts: [36, 0, 1], short: false, turn: 0, signers: (1 << 17) - 1 };
    let [source, mask, _] = blocks(&frazil::batch::plan(&p.inner, &terms, &o.inner()).expect("a plan"));
    let sources =
        |sign: usize| 36 * ((1280 * 51 + 1536 * 63) / 8 + 1280 * (4 + 3 * 2 + sign) + 1536 * 6 * 2) / 16;
    let masks = |lifted: usize| 36 * (1280 * (55 - 4 * lifted) + 1536 * (74 - 5 * lifted)) / 128;
    assert!(source == sources(4) && source != sources(2) && mask == masks(1) && mask != masks(0));
    let (short, all) = (sources(2), masks(0));
    println!(
        "control: 36 attempts read {source} blocks of sources and {mask} of masks, as listed, and not {short}"
    );
    println!("with a shorter lift or {all} with a mask for each gate");
}

fn main() {
    control();
    println!(
        "helpers; corrupt | attempts, kits, coins | blocks: source, mask, blind, pieces | Mbit | log2 of the term:"
    );
    println!(
        "four streams, all blocks as one stream, four streams over 2^64 signatures | kB sent by a helper"
    );
    for (m, h) in [(3, 1), (4, 1), (13, 4), (17, 8), (25, 8)] {
        let p = Profile::row(m, h, 25, 17).expect("a row");
        let terms = Terms { n: m, f: h, holders: [0; 64], long: Long::Aes, slots: p.slots() };
        let whole = |n: usize| n.div_ceil(p.slots()) * p.slots();
        let usual = (36 + p.slots() / 2) / p.slots() * p.slots();
        // Kits for two positions in a step and for a pipeline, the largest batches, and first batches.
        let orders = [
            ([usual, whole(usual * 48 / 32), 23], false),
            ([usual, whole(usual * 72 / 32), 23], false),
            ([128, 512 / p.slots() * p.slots(), 128], false),
            ([128, 512 / p.slots() * p.slots(), 128], true),
            ([3, whole(3), 1], true),
            ([whole(3), whole(3), 1], true),
        ];
        for (i, &(counts, short)) in orders.iter().enumerate() {
            if i == 5 && whole(3) == 3 {
                continue;
            }
            let o = Order { counts, short, turn: 0, signers: (1 << 17) - 1 };
            let plan = frazil::batch::plan(&p.inner, &terms, &o.inner()).expect("a plan");
            let [source, mask, blind] = blocks(&plan);
            let all = [source, mask, blind, pieces(&p, &o)];
            let squares = all.iter().map(|&b| (b as f64).powi(2)).sum::<f64>().log2() - 129.0;
            let sum = all.iter().sum::<usize>() as f64;
            let life = squares + 64.0 + (1.8 / counts[0] as f64).log2();
            let (bits, one, up) = (128.0 * sum / 1e6, 2.0 * sum.log2() - 129.0, sent(&p, &o, &plan));
            let form = if short { ", short circuits" } else { "" };
            println!(
                "{m}; {h} | {counts:?}{form} | {all:?} | {bits:.1} | {squares:.1}, {one:.1}, {life:.1} | {up:.1}"
            );
        }
    }
    println!(
        "Frazil at 17 of 25, 8 corrupt | the same counts | log2 of the term under two seeds: four streams, one stream"
    );
    let mut most = Vec::new();
    for (form, counts, short) in [
        (Form::Three, [36, 144, 23], false),
        (Form::Two, [36, 0, 23], false),
        (Form::Three, [128, 512, 128], true),
        (Form::Two, [128, 0, 128], true),
        (Form::Three, [0, 512, 128], false),
    ] {
        let (p, [attempts, kits, coins]) =
            (frazil::profile::Profile::row(form, 17, 25, 8).expect("a row"), counts);
        let terms = Terms { n: 25, f: 8, holders: [0; 64], long: Long::Aes, slots: p.slots };
        let o = frazil::items::Order { attempts, kits, coins, short, turn: 0 };
        let [source, mask, blind] = blocks(&frazil::batch::plan(&p, &terms, &o).expect("a plan"));
        // The table of pieces in specs/frazil.md, section 4.
        let (attempt, steps) = if form == Form::Three { (384, 0) } else { (576 + 26 * 9, 26 * 25) };
        let pieces = attempt * attempts + (1 + 10 * 25) * o.made_kits(&p) + (4 + 6 * 25) * coins + steps;
        let all = [source, mask, blind, pieces];
        let four = all.iter().map(|&b| (b as f64).powi(2)).sum::<f64>().log2() - 128.0;
        let sum = all.iter().sum::<usize>() as f64;
        let (bits, one) = (128.0 * sum / 1e6, 2.0 * sum.log2() - 128.0);
        let circuits = if short { ", short circuits" } else { "" };
        println!("{form:?} | {counts:?}{circuits} | {all:?} | {bits:.1} | {four:.1}, {one:.1}");
        most.push([four, one]);
    }
    // A caller joins at most 2^65 attempts under one key, failed batches included (specs/frazil.md, section 9). They fill
    // 2^58 of the largest batches, and batches of kits alone hold no attempt.
    let life = |i: usize| ((most[2][i] + 58.0).exp2() + (most[4][i] + 64.0).exp2()).log2();
    let (four, one, two) = (life(0), life(1), most[3].map(|x| (10.0 * (x + 58.0)).round() / 10.0));
    println!(
        "2^65 joined attempts in the largest batches, and 2^64 batches of kits alone: {four:.1}, {one:.1}; two rounds {two:?}"
    );
}

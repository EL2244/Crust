//! Known answers under the names of specs/moulin-block.md, which vectors/block.txt holds. vectors/README.md gives their
//! inputs, and tests/vectors.rs compares them with the file.
use core::fmt::Write;

use moulin_core::field::Fp;
use moulin_mpc::hash::Uniform;
use moulin_mpc::program::outside::Linear;
use moulin_mpc::program::{Program, Wires};
use moulin_mpc::testing::tape;
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::write_values;
use sha3::{Digest, Sha3_256};

use crate::maps::{Lines, Mixer};
use crate::placement::Placement;
use crate::suite::{Eighteen, Suite};

fn put(out: &mut String, name: &str, bytes: &[u8]) {
    let hash = String::from_iter(Sha3_256::digest(bytes).iter().map(|byte| format!("{byte:02x}")));
    writeln!(out, "{name}: {} {hash}", bytes.len()).unwrap();
}

fn words(numbers: impl Iterator<Item = usize>) -> Vec<u8> {
    numbers.flat_map(|n| (n as u32).to_le_bytes()).collect()
}

fn layout(out: &mut String, placement: &Placement) {
    let (layout, mut program) = (placement.layout(), Program::public(placement.layout()));
    writeln!(out, "counts: {} {} {}", layout.ciphertexts(), layout.pairs(), layout.shown_count()).unwrap();
    let pairs = (0..layout.pairs()).flat_map(|p| layout.pair(p)).flat_map(|j| (j as u16).to_le_bytes());
    put(out, "pairs", &Vec::from_iter(pairs));
    put(out, "opened", &words(layout.shown_ranges().iter().flat_map(|range| [range.start, range.end])));
    let (copies, met) = placement.copies();
    put(out, "copy slots", &words(copies.iter().map(|wire| wire.0 as usize)));
    put(out, "copy entries", &words(met.into_iter()));
    let ([short, long], [last, mix]) =
        (placement.entry_masks(&mut program), placement.last_signs(&mut program));
    let lists = [
        ("masks of MACs", placement.mac_masks(&mut program)),
        ("sources of lines", placement.line_sources(&mut program)),
        ("masks of short", short),
        ("masks of long", long),
        ("sources of out", last),
        ("masks of mix", mix),
        ("bits of attempt 237", placement.attempt_bits(&mut program, 237, 0, 764)),
        ("square masks of attempt 237", placement.noise_masks(&mut program, 237)),
    ];
    let slots = |wires: Wires| words((0..wires.len()).map(|i| program.at(wires, i).0 as usize));
    lists.into_iter().for_each(|(name, wires)| put(out, name, &slots(wires)));
    let places = placement
        .rows()
        .iter()
        .flat_map(|set| [set.place(0, 0), set.place(set.rows() - 1, 0)])
        .collect::<Vec<_>>();
    put(out, "places of rows", &words(places.into_iter()));
}

fn map(out: &mut String, name: &str, map: &dyn Linear, inputs: usize, outputs: usize) {
    put(out, name, &write_values(&map.apply(&tape("inputs").uniform::<Fp>(inputs))));
    put(
        out,
        &format!("{name} transposed"),
        &write_values(&map.transpose(&tape("weights").uniform::<Fp>(outputs))),
    );
}

/// The lines of vectors/block.txt.
pub fn lines() -> String {
    let (mut out, profile) = (String::new(), Eighteen::PROFILE);
    layout(&mut out, &Placement::new(&profile, Eighteen::STACKS));
    let lines = Lines::new(profile, &Coin::on(tape("sid").bytes(), 1, tape("total").bytes()));
    put(&mut out, "public signs", lines.public());
    map(&mut out, "sums", &lines, profile.outer(), 2 * profile.lines());
    map(&mut out, "mixer", &Mixer::new(&profile), profile.lines(), profile.coordinates());
    out
}

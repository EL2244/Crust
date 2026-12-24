//! Known answers of the programs, which vectors/programs.txt holds. One holder has all values, so its shares are the
//! values. The counts below are those of the specification's table of openings, and each round must meet them.
use core::fmt::{Display, Write};

use moulin_core::dist::{CANDIDATE_BITS, NOISE_BITS, NUMBER_BITS, NUMBERS};
use moulin_core::params::{FIPS_SMALL, KeyDist, Params, WIDE_SMALL};
use sha3::{Digest, Sha3_256};

use super::hex;
use crate::batch::program::BatchProgram;
use crate::field::Fp;
use crate::hash::{Stream, Uniform, shake};
use crate::keygen::program::{KeygenProgram, dealing_weights};
use crate::layout::SLOTS;
use crate::placement::{DEAL_SUMS, Placement};
use crate::program::{Program, Wires};
use crate::reshare::program::ReshareProgram;
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::write_values;

fn tape(name: &str) -> Stream {
    shake(136, &[&[0], b"moulin vectors ", name.as_bytes()])
}

#[derive(Default)]
struct Lines(String);

impl Lines {
    fn long(&mut self, name: &str, bytes: &[u8]) {
        writeln!(self.0, "{name}: {} {}", bytes.len(), hex(&Sha3_256::digest(bytes))).unwrap();
    }

    fn numbers<T: Display>(&mut self, name: &str, numbers: impl Iterator<Item = T>) {
        writeln!(self.0, "{name}: {}", numbers.map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    }
}

/// The entries of one round, each with its count.
type Entries = Vec<(&'static str, usize)>;

/// The squares of one comparison by round, for numbers of 44 and of 46 bits.
const LESS_44: [usize; 5] = [21, 10, 5, 2, 1];
const LESS_46: [usize; 5] = [22, 11, 5, 2, 1];

struct Holder<'a> {
    kind: &'static str,
    program: Program,
    values: Vec<Fp>,
    round: usize,
    out: &'a mut Lines,
}

impl<'a> Holder<'a> {
    /// Draws the slots, sets the listed sources to their values, multiplies and takes round 3.
    fn new(
        kind: &'static str,
        placement: &Placement,
        set: &[(Wires, Fp)],
        lists: &Program,
        out: &'a mut Lines,
    ) -> Self {
        let layout = placement.layout();
        let mut values = tape(&format!("program {kind} slots")).uniform::<Fp>(layout.fresh().end).to_vec();
        for &(sources, value) in set {
            (0..sources.len()).for_each(|i| values[lists.at(sources, i).0 as usize] = value);
        }
        let mut program = Program::new(layout, Secret::new(values.clone()), true);
        for p in 0..layout.pairs() {
            let [a, b] = layout.pair(p);
            (0..SLOTS).for_each(|c| values.push(values[SLOTS * a + c] * values[SLOTS * b + c]));
        }
        let opened = Vec::from_iter(layout.products().filter(|&at| layout.shown(at)).map(|at| values[at]));
        program.take_products(&values[layout.fresh().end..], &opened);
        let mut holder = Self { kind, program, values, round: 3, out };
        holder.note(&opened, &[("1", opened.len())]);
        holder
    }

    fn weigh(&self) -> (Vec<Fp>, Fp) {
        let (weights, total) = self.program.weigh(tape(&format!("program {} weights", self.kind)));
        let sum = weights.iter().zip(&self.values).fold(Fp::ZERO, |sum, (&w, &x)| sum + w * x);
        assert!(sum == total, "the weighted slots give tot");
        (weights, total)
    }

    /// The lines of a round that has returned. The sums of the test on dealt shares have a field of their own.
    fn note(&mut self, opened: &[Fp], entries: &[(&str, usize)]) {
        let (kind, round) = (self.kind, self.round);
        assert_eq!(entries.iter().map(|e| e.1).sum::<usize>(), opened.len(), "{kind}, round {round}");
        let fields =
            if entries[0].0 == "2" { vec![&opened[..DEAL_SUMS], &opened[DEAL_SUMS..]] } else { vec![opened] };
        for (f, field) in fields.iter().map(|field| write_values(field)).enumerate() {
            self.out.long(&format!("{kind} round {round} field {f}"), &field);
            if !field.is_empty() {
                self.out.0.pop();
                self.out.0 += &format!(" {}\n", hex(&field[..field.len().min(16)]));
            }
        }
        let mut at = 0;
        for &(entry, count) in entries {
            self.out
                .long(&format!("{kind} round {round} entry {entry}"), &write_values(&opened[at..at + count]));
            at += count;
        }
        if entries[0].0 == "23" {
            self.out.numbers(&format!("{kind} bits of entry 23"), opened.iter().map(|x| x.value()));
        }
        self.out.long(&format!("{kind} weights to round {round}"), &write_values(&self.weigh().0));
        self.round += 1;
    }

    /// Runs the rounds from 4 on, and gives the lines of the last weights.
    fn run(mut self, rounds: &[Entries], mut stage: impl FnMut(&mut Program) -> bool) {
        for entries in rounds {
            assert!(stage(&mut self.program), "the program has this round");
            let opened = self.program.pending().to_vec();
            self.program.receive(&opened);
            self.note(&opened, entries);
        }
        assert!(!stage(&mut self.program), "the program has no further round");
        let ((weights, total), ciphertexts) = (self.weigh(), self.program.layout.ciphertexts());
        for (v, weights) in weights.chunks(SLOTS).enumerate() {
            let (name, j) = if v < ciphertexts { ("ciphertext", v) } else { ("pair", v - ciphertexts) };
            self.out.long(&format!("{} weights {name} {j}", self.kind), &write_values(weights));
        }
        self.out.numbers(&format!("{} tot", self.kind), [total.value()].iter());
    }
}

fn toss_4() -> Coin {
    Coin::on(tape("rid").bytes(), 4, tape("sum").bytes())
}

fn key(kind: &'static str, params: Params, out: &mut Lines) {
    let placement = Placement::keygen(params.key);
    let mut lists = Program::public(placement.layout());
    let (mut set, mut rounds, carry) =
        (Vec::new(), vec![vec![("2", 6), ("3", 22_497)]], [("6", 8_960), ("7", 4_096), ("8", 2_816)]);
    rounds.resize(6, Vec::new());
    if params.key == KeyDist::Fips204 {
        set.push((placement.candidate_bits(&mut lists, 0), Fp::ONE));
        set.push((placement.candidate_bits(&mut lists, 1), -Fp::ONE));
        rounds[0].push(("4", 5_632));
        rounds[1].push(("5", 5_632));
    }
    let first = if params.key == KeyDist::Fips204 { 2 } else { 0 };
    rounds[first].extend(carry);
    rounds[first + 1].extend([("15", 2_946), ("16", 127)]);
    rounds[0].push(("14", 132));
    (0..5).for_each(|r| rounds[1 + r].push(("21", 6 * LESS_44[r])));
    rounds.extend([vec![("23", 6)], vec![("24", 2)]]);
    rounds.extend((0..5).map(|r| vec![("26", 4 * LESS_44[r])]));
    rounds.push(vec![("27", 5_895), ("28", 2)]);
    let mut holder = Holder::new(kind, &placement, &set, &lists, out);
    let mut program = KeygenProgram::new(&mut holder.program, &placement, &params).unwrap();
    holder.run(&rounds, |values| program.stage(values, &toss_4()).unwrap());
}

fn batch(out: &mut Lines) {
    let (placement, n) = (Placement::batch(4), 4);
    let mut lists = Program::public(placement.layout());
    let candidates = NUMBERS * NUMBER_BITS + NOISE_BITS;
    let set = [
        (placement.attempt_bits(&mut lists, 1, candidates, CANDIDATE_BITS), Fp::ONE),
        (placement.attempt_bits(&mut lists, 2, candidates, 2 * CANDIDATE_BITS), Fp::ONE),
    ];
    let less = |r: usize| ("21", n * (13 * LESS_46[r] + 2 * LESS_44[r]));
    let loading =
        [("3", 8_835 + 3_315 * n), ("9", 2_946), ("10", 2_946), ("11", 2_816 * n), ("12", 5_632 * n)];
    let rounds = [
        [&loading[..], &[("13", 128 * n), ("13 then", 426 * n), ("14", 320 * n)]].concat(),
        vec![("17", 2_946), ("18", 2_816 * n), less(0), ("22", 24 * n)],
        vec![("19", 2_816 * n), less(1), ("22", 210 * n)],
        vec![("20", 256 * n), less(2)],
        vec![less(3)],
        vec![less(4)],
        vec![("23", 2 * n)],
        vec![("25", n - 1), ("25 then", 120 * (n - 1))],
    ];
    let mut holder = Holder::new("batch4", &placement, &set, &lists, out);
    let mut program = BatchProgram::new(&mut holder.program, &placement, &FIPS_SMALL).unwrap();
    holder.run(&rounds, |values| program.stage(values).unwrap());
}

fn reshare(out: &mut Lines) {
    let placement = Placement::reshare();
    let rounds =
        [vec![("2", 6), ("3", 29_673), ("6", 8_960), ("9", 2_946), ("10", 2_946)], vec![("17", 2_946)]];
    let mut holder = Holder::new("reshare", &placement, &[], &Program::public(placement.layout()), out);
    let mut program = ReshareProgram::new(&mut holder.program, &placement);
    holder.run(&rounds, |values| program.stage(values, &toss_4()).unwrap());
}

/// The lines of vectors/programs.txt.
pub fn program_vectors() -> String {
    let mut out = Lines::default();
    out.long("cv", &write_values(&dealing_weights(&toss_4()).unwrap().concat()));
    key("key", FIPS_SMALL, &mut out);
    key("wide", WIDE_SMALL, &mut out);
    batch(&mut out);
    reshare(&mut out);
    out.0
}

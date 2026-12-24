//! Tests in which somebody cheats.

use super::honest::FIELDS;
use super::program::{Op, Program, Register};
use super::{Backend, CONNECTING, ShareFault, View};
use std::collections::HashMap;
use tf_core::{BitMatrix, Prg};
use tf_net::adversary::{Attack, Fault, Log, Run, Slot, Sweep, draw};

/// Just over one word, so that there is padding to attack.
const LANES: usize = 70;

/// A small program, an honest run of it, and the messages of that run that reveal its first output.
struct Target {
    program: Program,
    honest: Run<View>,
    first_opening: usize,
    opening_shares: Vec<(usize, Slot)>,
}

impl Backend {
    /// Alters, truncates, replays, mirrors and equivocates on each message of each party.
    ///
    /// Besides what must hold in any run, cheating on an input or a product must either be harmless
    /// or stop every honest party before it sends a share of an output.
    pub fn wire_faults(&self) -> Sweep {
        let coins = &mut Prg::from_os();
        self.sweep("wire faults", |target, corrupt| plain(target.honest.wire_attacks(corrupt, coins)))
    }

    /// Like [`wire_faults`](Self::wire_faults) for a cheater who stays consistent with its lie: it
    /// alters a value at one of the backend's [`cheat::point`](tf_net::cheat::point)s, or its own
    /// share of an operand.
    pub fn insider_faults(&self) -> Sweep {
        let coins = &mut Prg::from_os();
        self.sweep("insider faults", |target, corrupt| {
            assert!(!target.honest.log.visits.is_empty(), "the backend has no cheat points");
            let mut groups = plain(target.honest.hook_attacks(corrupt, coins));
            for (step, op) in target.program.ops.iter().enumerate() {
                for register in op.operands() {
                    let share = &target.honest.honest[0].1.registers[register];
                    let planes = [0, share.planes().len() - 1, draw(coins) % share.planes().len()];
                    let attack = |plane| {
                        let (row, lane) = (draw(coins) % share.rows(), draw(coins) % share.lanes());
                        (
                            Attack { corrupt: corrupt.to_vec(), fault: Fault::None },
                            Some(ShareFault { step, register, plane, row, lane }),
                        )
                    };
                    groups.push(planes.map(attack).into());
                }
            }
            groups
        })
    }

    /// Tries each attack on all-zero and on all-one secrets, which the cheaters neither own nor are
    /// shown. Who aborts, and in which call, must have the same distribution; only a gross
    /// difference is detected.
    pub fn selective_failure(&self) -> Sweep {
        // The two counts differ by a variable of standard deviation at most 7.1.
        const REPEATS: usize = 100;
        const TOLERANCE: usize = 42;
        let coins = &mut Prg::from_os();
        let attacks = |corrupt: Vec<usize>| {
            let honest = self.run_honestly(&self.sealed_program(&corrupt, false));
            [honest.hook_attacks(&corrupt, coins), honest.wire_attacks(&corrupt, coins)]
        };
        Sweep::run("selective failure", self.coalitions().flat_map(attacks).flatten().collect(), |attack| {
            let run = |bit| self.run(&self.sealed_program(&attack.corrupt, bit), attack, None);
            let outcome = |run: &Run<View>| -> Vec<_> {
                run.honest.iter().map(|(_, view)| view.failure.as_ref().map(|failure| failure.0)).collect()
            };
            let [zeros, ones] = [false, true].map(run);
            if outcome(&zeros) != outcome(&ones) {
                let mut counts = [0usize; 2];
                for repeat in 1..=REPEATS {
                    for (count, bit) in counts.iter_mut().zip([false, true]) {
                        *count += usize::from(outcome(&run(bit)) == outcome(&zeros));
                    }
                    if repeat >= 6 && counts[0].abs_diff(counts[1]) < repeat / 4 {
                        break;
                    }
                }
                assert!(
                    counts[0].abs_diff(counts[1]) < TOLERANCE,
                    "aborting depends on the secrets ({counts:?}) under {attack:?}"
                );
            }
            zeros.log
        })
    }

    /// Each party as the cheater, alone and with as many accomplices as are tolerated.
    fn coalitions(&self) -> impl Iterator<Item = Vec<usize>> {
        let sizes = if self.corruptions > 1 { vec![1, self.corruptions] } else { vec![1] };
        let parties = self.parties;
        sizes.into_iter().flat_map(move |size| {
            (0..parties).map(move |first| (first..first + size).map(|party| party % parties).collect())
        })
    }

    /// Inputs, two layers of products, an opening of `rows` rows, and one more product and opening.
    /// If `private`, the first opening is to party 0 alone and shows only that party's own input.
    fn program(&self, private: bool, rows: usize, coins: &mut Prg) -> Program {
        let mut program = Program::default();
        let inputs = (0..self.parties).map(|owner| (owner, coins.matrix(2, LANES)));
        let inputs = program.push(Op::Input(inputs.collect()));
        program.push(Op::Random(1, LANES));
        let products = self.products(&mut program, inputs.clone());
        let filler = program.tile(&inputs[..1], rows, LANES);
        if private {
            program.push(Op::OpenTo(0, filler));
        }
        program.push(Op::Open(program.all()));
        let last = program.push(Op::Mul(vec![(FIELDS[0], products[3].0, products[4].0)]));
        program.push(Op::OpenTo(self.parties - 1, last[0]));
        program
    }

    /// The same circuit with every input bit equal to `bit`, which `corrupt` must not learn.
    ///
    /// An abort may depend on the cheaters' inputs and on opened values. So these have one
    /// distribution for both bits: a cheater inputs zeros, to which an honest input is added, the
    /// secrets are opened under fresh masks, and the last opening is to an honest party.
    fn sealed_program(&self, corrupt: &[usize], bit: bool) -> Program {
        let coins = &mut Prg::from_os();
        let honest = (0..self.parties).rfind(|party| !corrupt.contains(party)).expect("somebody is honest");
        let mut program = Program::default();
        let inputs = (0..self.parties)
            .map(|owner| (owner, BitMatrix::from_fn(2, LANES, |_, _| bit && !corrupt.contains(&owner))));
        let inputs = program.push(Op::Input(inputs.collect()));
        let mut public = program.push(Op::Random(1, LANES));
        let mut sources = inputs.clone();
        for &party in corrupt {
            public.push(inputs[party]);
            sources[party] = program.push(Op::Xor(inputs[party], inputs[honest]))[0];
        }
        let products = self.products(&mut program, sources.clone());
        let secrets: Vec<_> = sources.iter().map(|&source| (source, 2)).chain(products.clone()).collect();
        let masks = secrets.iter().map(|&(_, rows)| (honest, coins.matrix(rows, LANES)));
        let masks = program.push(Op::Input(masks.collect()));
        for ((secret, _), mask) in secrets.into_iter().zip(masks) {
            public.extend(program.push(Op::Xor(secret, mask)));
        }
        program.push(Op::Open(public));
        let last = program.push(Op::Mul(vec![(FIELDS[0], products[3].0, products[4].0)]));
        program.push(Op::OpenTo(honest, last[0]));
        program
    }

    /// Two layers of three products, then masked inversions. Returns the results and their rows.
    fn products(&self, program: &mut Program, mut sources: Vec<Register>) -> Vec<(Register, usize)> {
        let mut results = Vec::new();
        // The first layer uses every input bit, so no lie about one goes unnoticed until it is opened.
        for lengths in [[2 * self.parties, 1, 1], [1, 2, 2]] {
            let layer = FIELDS.into_iter().zip(lengths).map(|(field, length)| {
                let scalar = program.tile(&sources, field.degree(), LANES);
                sources.rotate_left(1);
                (field, scalar, program.tile(&sources, length * field.degree(), LANES))
            });
            let layer = Op::Mul(layer.collect());
            sources = program.push(layer);
            let rows = FIELDS.into_iter().zip(lengths).map(|(field, length)| length * field.degree());
            results.extend(sources.iter().copied().zip(rows));
        }
        // No backend has masked products of its own unless most parties are honest.
        if 2 * self.corruptions < self.parties {
            let bytes = program.tile(&sources, 8, LANES);
            results.push((program.push(Op::MaskedInverses(bytes))[0], 8));
        }
        results
    }

    /// Finds the opening shares without knowing the protocol: they are the messages that grow when
    /// more is opened.
    fn target(&self, private: bool) -> Target {
        let coins = &mut Prg::from_os();
        let [program, larger] = [1, 64].map(|rows| self.program(private, rows, coins));
        let (honest, larger) = (self.run_honestly(&program), self.run_honestly(&larger));
        let lengths: HashMap<_, _> =
            larger.log.messages.iter().map(|sent| ((sent.from, sent.slot), sent.length)).collect();
        let first_opening =
            program.ops.iter().position(|op| matches!(op, Op::Open(_) | Op::OpenTo(..))).expect("it opens");
        let grown = honest.log.messages.iter().filter(|sent| {
            sent.step == first_opening && lengths.get(&(sent.from, sent.slot)) != Some(&sent.length)
        });
        let opening_shares: Vec<_> = grown.map(|sent| (sent.from, sent.slot)).collect();
        assert!(!opening_shares.is_empty(), "no message grows with the size of an opening");
        Target { program, honest, first_opening, opening_shares }
    }

    fn sweep(&self, name: &str, mut attacks: impl FnMut(&Target, &[usize]) -> Vec<Vec<Deviation>>) -> Sweep {
        let targets = [false, true].map(|private| self.target(private));
        let mut groups = Vec::new();
        for target in &targets {
            for group in self.coalitions().flat_map(|corrupt| attacks(target, &corrupt)) {
                groups.push(group.into_iter().map(|deviation| (target, deviation)).collect());
            }
        }
        let sweep = Sweep::run(name, groups, |(target, deviation)| self.attempt(target, deviation));
        assert!(sweep.caught > 0, "no attack made a check fail; does the backend use tf_net::ensure?");
        sweep
    }

    fn attempt(&self, target: &Target, (attack, share_fault): &Deviation) -> Log {
        let run = self.run(&target.program, attack, *share_fault);
        let fault_step = share_fault.map(|fault| fault.step).or(run.log.fault_step);
        let early = fault_step.is_some_and(|step| step != CONNECTING && step < target.first_opening);
        let noticed = run.honest.iter().any(|(_, view)| view.failure.is_some());
        // A mirroring cheater also lies during the opening, so its abort proves nothing.
        if early && noticed && !matches!(attack.fault, Fault::Mirror(_)) {
            let mut sent = run.log.messages.iter().filter(|sent| !attack.corrupt.contains(&sent.from));
            let leak = sent.find(|sent| target.opening_shares.contains(&(sent.from, sent.slot)));
            let failures: Vec<_> = run.honest.iter().map(|(party, view)| (party, &view.failure)).collect();
            assert!(
                leak.is_none(),
                "{attack:?} {share_fault:?} in step {fault_step:?} was noticed ({failures:?}) only after the opening share {leak:?} went out"
            );
        }
        run.log
    }
}

type Deviation = (Attack, Option<ShareFault>);

fn plain(groups: Vec<Vec<Attack>>) -> Vec<Vec<Deviation>> {
    groups.into_iter().map(|group| group.into_iter().map(|attack| (attack, None)).collect()).collect()
}

#[cfg(test)]
mod tests {
    use super::super::tests::clear;
    use super::*;

    #[test]
    fn every_party_cheats_alone_and_with_accomplices() {
        let coalitions = |parties, corruptions| clear(parties, corruptions).coalitions().collect::<Vec<_>>();
        assert_eq!(coalitions(3, 1), [[0], [1], [2]]);
        let pairs = [vec![0], vec![1], vec![2], vec![0, 1], vec![1, 2], vec![2, 0]];
        assert_eq!(coalitions(3, 2), pairs);
    }

    #[test]
    fn the_program_uses_all_inputs_and_ends_with_a_private_opening() {
        for (parties, corruptions, masked) in [(2, 1, false), (3, 1, true), (4, 2, false), (5, 2, true)] {
            let ops = clear(parties, corruptions).program(false, 1, &mut Prg::new([0; 32])).ops;
            assert!(matches!(&ops[3], Op::Tile(_, shape) if shape.rows() == 2 * parties));
            assert_eq!(ops.iter().any(|op| matches!(op, Op::MaskedInverses(_))), masked);
            assert!(matches!(ops.last(), Some(&Op::OpenTo(receiver, _)) if receiver == parties - 1));
        }
    }
}

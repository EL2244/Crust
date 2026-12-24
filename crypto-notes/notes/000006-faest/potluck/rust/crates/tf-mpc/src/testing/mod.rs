//! Tests that every backend must pass.
//!
//! Any backend runs [`Backend::conformance`] and [`Backend::privacy`]. A maliciously secure one also
//! runs [`Backend::wire_faults`], [`Backend::insider_faults`] and [`Backend::selective_failure`].
//! If it has masked products of its own, it runs [`Backend::masked_products`] too.
//! These find missing or misplaced checks; they cannot show that a protocol is secure.

mod faults;
mod honest;
mod masked;
mod program;

use crate::{Abb, Field, Result, Shared};
use program::{Op, Opened, Program, Register};
use tf_core::BitMatrix;
use tf_net::Net;
use tf_net::adversary::{Attack, Probe, Run, simulate};

type Connect = dyn Fn(Net) -> Result<Box<dyn Abb>> + Sync;

/// A backend under test.
pub struct Backend {
    parties: usize,
    corruptions: usize,
    connect: Box<Connect>,
}

/// What one party ends a run with.
#[derive(Default)]
struct View {
    registers: Vec<Shared>,
    opened: Opened,
    /// The step that failed, and why.
    failure: Option<(usize, String)>,
}

/// The cheater flips one bit of its share of an operand just before a step.
#[derive(Clone, Copy, Debug)]
struct ShareFault {
    step: usize,
    register: Register,
    plane: usize,
    row: usize,
    lane: usize,
}

/// Steps are the positions of operations in the program, and these two.
const CONNECTING: usize = usize::MAX;
const AFTER_FAILURE: usize = usize::MAX - 1;

impl Backend {
    /// `connect` sets up one party of a fresh session that tolerates `corruptions` cheaters.
    pub fn new<A: Abb + 'static>(
        parties: usize,
        corruptions: usize,
        connect: impl Fn(Net) -> Result<A> + Sync + 'static,
    ) -> Self {
        let connect: Box<Connect> = Box::new(move |net| Ok(Box::new(connect(net)?)));
        Self { parties, corruptions, connect }
    }

    /// Runs `program` and asserts what must hold under any attack: honest parties do not panic,
    /// learn only right values, and after a failure refuse every call and send nothing.
    fn run(&self, program: &Program, attack: &Attack, share_fault: Option<ShareFault>) -> Run<View> {
        let run = simulate(self.parties, attack, |net, probe| {
            let cheating = attack.corrupt.first() == Some(&net.me());
            self.play(net, probe, program, share_fault.filter(|_| cheating))
        });
        let opened: Opened = run.honest.iter().flat_map(|(_, view)| view.opened.clone()).collect();
        let wrong = program.first_wrong(&opened, &attack.corrupt);
        assert!(
            wrong.is_none(),
            "wrong value accepted for register {wrong:?} under {attack:?} {share_fault:?}"
        );
        let late = run
            .log
            .messages
            .iter()
            .find(|sent| sent.step == AFTER_FAILURE && !attack.corrupt.contains(&sent.from));
        assert!(late.is_none(), "{late:?} was sent after a failure under {attack:?} {share_fault:?}");
        run
    }

    /// [`run`](Self::run) with no cheater, which must not fail.
    fn run_honestly(&self, program: &Program) -> Run<View> {
        let run = self.run(program, &Attack::default(), None);
        let failures: Vec<_> =
            run.honest.iter().filter_map(|(party, view)| Some((party, view.failure.as_ref()?))).collect();
        assert!(failures.is_empty(), "an honest run failed (deadlock: {}): {failures:?}", run.log.deadlock);
        run
    }

    fn play(&self, net: Net, probe: &Probe, program: &Program, share_fault: Option<ShareFault>) -> View {
        let mut view = View::default();
        probe.step(CONNECTING);
        let mut abb = match (self.connect)(net) {
            Ok(abb) => abb,
            Err(error) => return View { failure: Some((CONNECTING, error.to_string())), ..view },
        };
        for (step, op) in program.ops.iter().enumerate() {
            probe.step(step);
            if let Some(ShareFault { register, plane, row, lane, .. }) =
                share_fault.filter(|fault| fault.step == step)
            {
                view.registers[register].planes_mut()[plane].row_mut(row)[lane / 64] ^= 1 << (lane % 64);
            }
            if let Err(error) = op.execute(&mut *abb, &mut view.registers, &mut view.opened) {
                probe.step(AFTER_FAILURE);
                assert_stays_failed(&mut *abb);
                return View { failure: Some((step, error.to_string())), ..view };
            }
        }
        view
    }
}

fn assert_stays_failed(abb: &mut dyn Abb) {
    let mut registers = vec![abb.constant(&BitMatrix::zero(1, 128))];
    let me = abb.net().me();
    for op in [
        Op::Random(1, 1),
        Op::Input(vec![(me, BitMatrix::zero(1, 1))]),
        Op::Mul(vec![(Field::Gf2, 0, 0)]),
        Op::Open(vec![0]),
        Op::OpenTo((me + 1) % abb.net().parties(), 0),
    ] {
        assert!(
            op.execute(abb, &mut registers, &mut Vec::new()).is_err(),
            "{op:?} succeeded after a failure"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clear::Clear;
    use tf_net::adversary::Fault;

    pub(super) fn clear(parties: usize, corruptions: usize) -> Backend {
        Backend::new(parties, corruptions, |net| Ok(Clear::new(net, [0; 32])))
    }

    #[test]
    fn a_share_fault_flips_one_bit_of_the_cheaters_share_before_its_step() {
        let value = BitMatrix::from_fn(2, 200, |row, _| row == 1);
        let mut program = Program::default();
        program.push(Op::Input(vec![(0, value.clone()); 2]));
        (0..3).for_each(|_| _ = program.push(Op::Open(vec![1])));
        for row in 0..2 {
            let fault = Some(ShareFault { step: 2, register: 1, plane: 0, row, lane: 131 });
            let run =
                simulate(1, &Attack::default(), |net, probe| clear(1, 0).play(net, probe, &program, fault));
            let flipped = BitMatrix::from_fn(2, 200, |r, lane| (r, lane) == (row, 131)) ^ &value;
            assert_eq!(run.honest[0].1.opened, [(1, value.clone()), (1, flipped.clone()), (1, flipped)]);
            // An honest party that made the change would open a wrong value.
            clear(3, 2).run(&program, &Attack { corrupt: vec![2, 1], fault: Fault::None }, fault);
        }
    }

    #[test]
    #[should_panic(expected = "an honest run failed")]
    fn a_failure_to_connect_counts() {
        let refuse = |_| Err::<Clear, _>(crate::Error::Refused("no"));
        Backend::new(2, 1, refuse).run_honestly(&Program::default());
    }
}

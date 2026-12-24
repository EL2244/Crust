import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Funs
/-! # The engine on seeds, as the crate yedoma calls it

The class `Engine` holds the calls that build a program, the calls on a party's run and those on the coordinator's relay. It leaves
their four types open, so each theorem on the translated code holds for all such calls, or names the laws that it needs. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace yedoma
open _root_.seed_engine (keys.Terms keys.Keys name.Salt name.Request Abort)
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open alloc.vec

/-- A digest, and a value or a refusal. -/
abbrev Digest := Array U8 64#usize
abbrev Outcome (α : Type) := core.result.Result α Abort

/-- The calls that leave the translated code. -/
class Engine where
  (Program Plan Run Relay : Type)
  program_run : keys.Terms → U32 → Bool → Bool → Result Program
  program_named : Program → Usize → Usize → Result Program
  program_tag : Program → U64 → Result Program
  program_early : Program → View → Dot → Wire → Usize → Result ((Early × Public) × Program)
  program_late : Program → Early → Usize → Result (Wire × Program)
  program_check : Program → Usize → Result (Check × Program)
  program_verdict : Program → Check → Result Usize
  program_grow : Program → Result ((Outcome Plan) × Program)
  program_new : keys.Terms → Parties → Result Program
  program_turn_to : Program → Usize → Result Program
  program_follow : Program → Result Program
  program_pack : Program → Bool → Result Program
  program_guard : Program → U32 → Bool → Result Program
  program_seal : Program → Bool → Result Program
  program_ready : Program → Wire → Result Usize
  program_ready_public : Program → Public → Result Usize
  program_count : Program → Wire → Result Usize
  program_output : Program → Wire → Result Program
  program_source : Program → Family → Ring → Usize → Result (Wire × Program)
  program_given : Program → Ring → Usize → Usize → U32 → Result (Wire × Program)
  program_of_set : Program → U32 → Usize → Usize → Result (Wire × Program)
  program_given_public : Program → Usize → Usize → Result (Public × Program)
  program_xor : Program → Wire → Wire → Result (Wire × Program)
  program_not : Program → Wire → Result (Wire × Program)
  program_and : Program → Wire → Public → Result (Wire × Program)
  program_concat : Program → Slice (Wire × Usize × Usize) → Result (Wire × Program)
  program_zeros : Program → Usize → Result (Wire × Program)
  program_picks : Program → Usize → Usize → Result (Picks × Program)
  program_pick : Program → Slice Wire → Picks → Result (Wire × Program)
  program_input : Program → Usize → Ring → Usize → Usize → Result (Wire × Program)
  program_keep : Program → Form → U32 → Usize → Result (Wire × Program)
  program_open : Program → Form → U32 → Usize → Result (Public × Program)
  program_keep_in : Program → Form → U32 → Usize → U32 → Result ((Vec Wire) × Program)
  program_open_parts : Program → Slice Wire → U32 → Usize → Result (Public × Program)
  program_keep_dot : Program → Dot → U32 → Usize → Result (Wire × Program)
  program_open_dot : Program → Dot → Option Wire → U32 → Usize → Result (Public × Program)
  program_sum : Program → U32 → Usize → Usize → Result ((Place × Public) × Program)
  program_tie : Program → Wire → Result (Tie × Program)
  program_tie_parts : Program → Slice Wire → Result (Tie × Program)
  program_numbers : Program → Usize → Slice (Wire × U32) → Factors → Result Program
  program_finish : Program → Result (Outcome Plan)
  plan_terms : Plan → Result keys.Terms
  plan_parties : Plan → Result Parties
  plan_count : Plan → Wire → Result Usize
  relay_new : Plan → Digest → Result Relay
  relay_open : Plan → Digest → Result Relay
  relay_grow : Relay → Plan → Result ((Outcome Unit) × Relay)
  relay_round : Relay → Slice (Vec U8) → Result ((Outcome (Vec (Vec U8))) × Relay)
  relay_ended : Relay → Result Bool
  relay_digest : Relay → Result Digest
  relay_public_bits : Relay → Public → Result (Slice U64)
  relay_public_residues : Relay → Public → Result (Slice U32)
  run_open : keys.Keys → Digest → Slice Digest → Plan → Result (Outcome Run)
  run_grow : Run → keys.Keys → Plan → Result ((Outcome Unit) × Run)
  run_start : keys.Keys → name.Salt → name.Request → Slice U8 → Plan → Result (Outcome (Run × (Vec U8)))
  run_rid : Run → Result Digest
  run_plan : Run → Result Plan
  run_done : Run → Result Usize
  run_take : Run → keys.Keys → Slice U8 → Result ((Outcome Unit) × Run)
  run_send : Run → keys.Keys → Result ((Outcome (Vec U8)) × Run)
  run_waits_for_verdict : Run → Result Bool
  run_finish : Run → Slice U8 → Result ((Outcome Digest) × Run)
  run_bits : Run → Wire → Result (Slice U64)
  run_residues : Run → Wire → Result (Slice U32)
  run_known_bits : Run → Wire → Result (Slice U64)
  run_known_residues : Run → Wire → Result (Slice U32)
  run_public_bits : Run → Public → Result (Slice U64)
  run_public_residues : Run → Public → Result (Slice U32)
  run_give_bits : Run → Wire → Vec U64 → Result Run
  run_give_residues : Run → Wire → Vec U32 → Result Run
  run_give_public : Run → Public → Vec U64 → Result Run
  run_give_picks : Run → Picks → Vec U32 → Result Run
  run_enter_bits : Run → Wire → Vec U64 → Result Run
  run_hand_residues : Run → Place → Vec U32 → Result Run

section
variable [X : Engine]
abbrev seed_engine.program.Program : Type := X.Program
abbrev seed_engine.program.Plan : Type := X.Plan
abbrev seed_engine.run.Run : Type := X.Run
abbrev seed_engine.relay.Relay : Type := X.Relay
def seed_engine.program.runs.Program.run := X.program_run
def seed_engine.program.runs.Program.named := X.program_named
def seed_engine.program.runs.Program.tag := X.program_tag
def seed_engine.program.runs.Program.early := X.program_early
def seed_engine.program.runs.Program.late := X.program_late
def seed_engine.program.runs.Program.check := X.program_check
def seed_engine.program.runs.Program.verdict := X.program_verdict
def seed_engine.program.runs.Program.grow := X.program_grow
def seed_engine.program.Program.new := X.program_new
def seed_engine.program.Program.turn_to := X.program_turn_to
def seed_engine.program.Program.follow := X.program_follow
def seed_engine.program.Program.pack := X.program_pack
def seed_engine.program.sealed.Program.guard := X.program_guard
def seed_engine.program.sealed.Program.seal := X.program_seal
def seed_engine.program.Program.ready := X.program_ready
def seed_engine.program.Program.ready_public := X.program_ready_public
def seed_engine.program.Program.count := X.program_count
def seed_engine.program.Program.output := X.program_output
def seed_engine.program.Program.source := X.program_source
def seed_engine.program.Program.given := X.program_given
def seed_engine.program.Program.of_set := X.program_of_set
def seed_engine.program.Program.given_public := X.program_given_public
def seed_engine.program.Program.xor := X.program_xor
def seed_engine.program.Program.not := X.program_not
def seed_engine.program.Program.and := X.program_and
def seed_engine.program.Program.concat := X.program_concat
def seed_engine.program.Program.zeros := X.program_zeros
def seed_engine.program.Program.picks := X.program_picks
def seed_engine.program.Program.pick := X.program_pick
def seed_engine.program.Program.input := X.program_input
def seed_engine.program.Program.keep := X.program_keep
def seed_engine.program.Program.«open» := X.program_open
def seed_engine.program.Program.keep_in := X.program_keep_in
def seed_engine.program.Program.open_parts := X.program_open_parts
def seed_engine.program.Program.keep_dot := X.program_keep_dot
def seed_engine.program.Program.open_dot := X.program_open_dot
def seed_engine.program.Program.sum := X.program_sum
def seed_engine.program.Program.tie := X.program_tie
def seed_engine.program.Program.tie_parts := X.program_tie_parts
def seed_engine.program.Program.numbers := X.program_numbers
def seed_engine.program.Program.finish := X.program_finish
def seed_engine.program.Plan.impl.terms := X.plan_terms
def seed_engine.program.Plan.impl.parties := X.plan_parties
def seed_engine.program.Plan.count := X.plan_count
def seed_engine.relay.Relay.new := X.relay_new
def seed_engine.relay.Relay.«open» := X.relay_open
def seed_engine.relay.Relay.grow := X.relay_grow
def seed_engine.relay.Relay.round := X.relay_round
def seed_engine.relay.Relay.ended := X.relay_ended
def seed_engine.relay.Relay.digest := X.relay_digest
def seed_engine.relay.Relay.public_bits := X.relay_public_bits
def seed_engine.relay.Relay.public_residues := X.relay_public_residues
def seed_engine.run.after.Run.«open» := X.run_open
def seed_engine.run.after.Run.grow := X.run_grow
def seed_engine.run.Run.start := X.run_start
def seed_engine.run.Run.impl.rid := X.run_rid
def seed_engine.run.Run.impl.plan := X.run_plan
def seed_engine.run.Run.impl.done := X.run_done
def seed_engine.run.Run.take := X.run_take
def seed_engine.run.Run.send := X.run_send
def seed_engine.run.Run.waits_for_verdict := X.run_waits_for_verdict
def seed_engine.run.Run.finish := X.run_finish
def seed_engine.run.Run.bits := X.run_bits
def seed_engine.run.Run.residues := X.run_residues
def seed_engine.run.Run.known_bits := X.run_known_bits
def seed_engine.run.Run.known_residues := X.run_known_residues
def seed_engine.run.Run.public_bits := X.run_public_bits
def seed_engine.run.Run.public_residues := X.run_public_residues
def seed_engine.run.Run.give_bits := X.run_give_bits
def seed_engine.run.Run.give_residues := X.run_give_residues
def seed_engine.run.Run.give_public := X.run_give_public
def seed_engine.run.Run.give_picks := X.run_give_picks
def seed_engine.run.Run.enter_bits := X.run_enter_bits
def seed_engine.run.Run.hand_residues := X.run_hand_residues
end
end yedoma

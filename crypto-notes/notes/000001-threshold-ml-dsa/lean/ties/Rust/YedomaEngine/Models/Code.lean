import Rust.SeedEngineProgram.Funs
import Rust.SeedEngineRun.Funs
import Rust.SeedEngineRelay.Funs
import Rust.YedomaEngine.Models
/-! # The engine's own code as the engine of yedoma

Each call of the class `Engine` is the translated call of the crate seed-engine, for a choice of the calls that leave this crate. -/
namespace yedoma
open _root_.seed_engine

@[reducible] instance Engine.code [_root_.seed_engine.Ext] : Engine where
  Program := program.Program
  Plan := program.Plan
  Run := run.Run
  Relay := relay.Relay
  program_run := program.runs.Program.run
  program_named := program.runs.Program.named
  program_tag := program.runs.Program.tag
  program_early := program.runs.Program.early
  program_late := program.runs.Program.late
  program_check := program.runs.Program.check
  program_verdict := program.runs.Program.verdict
  program_grow := program.runs.Program.grow
  program_new := program.Program.new
  program_turn_to := program.Program.turn_to
  program_follow := program.Program.follow
  program_pack := program.Program.pack
  program_guard := program.sealed.Program.guard
  program_seal := program.sealed.Program.seal
  program_ready := program.Program.ready
  program_ready_public := program.Program.ready_public
  program_count := program.Program.count
  program_output := program.Program.output
  program_source := program.Program.source
  program_given := program.Program.given
  program_of_set := program.Program.of_set
  program_given_public := program.Program.given_public
  program_xor := program.Program.xor
  program_not := program.Program.not
  program_and := program.Program.and
  program_concat := program.Program.concat
  program_zeros := program.Program.zeros
  program_picks := program.Program.picks
  program_pick := program.Program.pick
  program_input := program.Program.input
  program_keep := program.Program.keep
  program_open := program.Program.open
  program_keep_in := program.Program.keep_in
  program_open_parts := program.Program.open_parts
  program_keep_dot := program.Program.keep_dot
  program_open_dot := program.Program.open_dot
  program_sum := program.Program.sum
  program_tie := program.Program.tie
  program_tie_parts := program.Program.tie_parts
  program_numbers := program.Program.numbers
  program_finish := program.Program.finish
  plan_terms := program.Plan.impl.terms
  plan_parties := program.Plan.impl.parties
  plan_count := program.Plan.count
  relay_new := relay.Relay.new
  relay_open := relay.Relay.open
  relay_grow := relay.Relay.grow
  relay_round := relay.Relay.round
  relay_ended := relay.Relay.ended
  relay_digest := relay.Relay.digest
  relay_public_bits := relay.Relay.public_bits
  relay_public_residues := relay.Relay.public_residues
  run_open := run.after.Run.open
  run_grow := run.after.Run.grow
  run_rid := run.Run.impl.rid
  run_plan := run.Run.impl.plan
  run_done := run.Run.impl.done
  run_start := run.Run.start
  run_take := run.Run.take
  run_send := run.Run.send
  run_waits_for_verdict := run.Run.waits_for_verdict
  run_finish := run.Run.finish
  run_bits := run.Run.bits
  run_residues := run.Run.residues
  run_known_bits := run.Run.known_bits
  run_known_residues := run.Run.known_residues
  run_public_bits := run.Run.public_bits
  run_public_residues := run.Run.public_residues
  run_give_bits := run.Run.give_bits
  run_give_residues := run.Run.give_residues
  run_give_public := run.Run.give_public
  run_give_picks := run.Run.give_picks
  run_enter_bits := run.Run.enter_bits
  run_hand_residues := run.Run.hand_residues

end yedoma

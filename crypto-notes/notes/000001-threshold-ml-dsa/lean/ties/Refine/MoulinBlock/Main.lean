import Refine.MoulinBlock.Statement
import Refine.MoulinBlock.Proof.Block
import Refine.MoulinBlock.Proof.BoxesMet
import Refine.MoulinBlock.Proof.Bounds
import Refine.MoulinBlock.Proof.HonestMet
import Refine.MoulinBlock.Proof.Returns
import Refine.MoulinBlock.Proof.Sets
import Refine.MoulinBlock.Proof.PlayedKeys
import Refine.MoulinBlock.Proof.ShorterEngine
import Refine.MoulinBlock.Proof.SignStart
import Refine.MoulinBlock.Proof.Composed
import Refine.MoulinBlock.Proof.Engine.Join
import Refine.MoulinBlock.Proof.Engine.Model
import Refine.MoulinBlock.Proof.Engine.FirstDrawn
import Refine.MoulinUnaided.Proof.Engine.Tables
import Refine.MoulinBlock.Proof.Program.Model
import Refine.MoulinBlock.Proof.Program.Runs
import Refine.MoulinBlock.Witness.Delivers
import Refine.MoulinBlock.Witness.Engine
import Refine.MoulinBlock.Witness.Joint
import Refine.MoulinBlock.Witness.Premises
import Refine.MoulinBlock.Witness.Programs
import Refine.MoulinBlock.Witness.Runnable
import Refine.MoulinBlock.Witness.Shorter
import Refine.MoulinBlock.Witness.Startable
import Refine.MoulinUnaided.Witness.Playable
/-! # The Rust crate moulin-block computes unaided Moulin with blocks: top theorems -/
namespace Refine.MoulinBlock

theorem settled : Settled := ⟨sets, constants, fitting⟩
theorem maps_refine : Maps := ⟨mixes_hold, sums_hold⟩
theorem programs_refine : Staged := ⟨Prog.programs, Runs.meet⟩
theorem engine_refines : Lattice := ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.strings⟩
theorem steps_refine : Steps := ⟨lifting, openV, openCheck⟩
theorem sessions_refine : Sessions := ⟨blocks, signs, readsTask, lends, Witness.lent, apart⟩
theorem fitted : Fitted := ⟨Met.seats, ⟨Met.seated, Met.boxed, Met.able, Witness.startable⟩⟩
theorem joined_to_model : Joined := ⟨played, Prog.programsMet, Runs.outputs, Engine.on_draws, Engine.on_streams, Engine.on_path, Engine.first_drawn,
  MoulinUnaided.Engine.tables, MoulinUnaided.Engine.tells,
  Engine.runnable, Met.walked, Met.composed, Met.lanes, Met.handed, Honest.runs, Witness.joinable⟩
theorem key_sessions : KeySessions :=
  ⟨Shorter.programs, Shorter.parties, Shorter.on_path, Shorter.runnable, Shorter.placed, playedKeys, Witness.storable⟩
theorem same_games : Games := ⟨sameGame, sameWire, returns⟩
theorem bounds_carry : Bounds := ⟨carried, inNumbers, carriedOnWire⟩
theorem reaches : Delivers := delivers
theorem can_be_won : Forges := forges
theorem joined_bounds_carry : Jointly := ⟨Joint.sameLayout, Joint.sameGame, Joint.carried, Joint.playable⟩
theorem refines : Claim := ⟨settled, maps_refine, programs_refine, engine_refines, steps_refine, sessions_refine, fitted,
  joined_to_model, key_sessions, same_games, bounds_carry, MoulinUnaided.Witness.playable, reaches, can_be_won,
  joined_bounds_carry⟩
end Refine.MoulinBlock

import Refine.MoulinUnaided.Statement
import Refine.MoulinUnaided.Proof.GameOnline
import Refine.MoulinUnaided.Proof.SignStart
import Refine.MoulinUnaided.Proof.Prepares
import Refine.MoulinUnaided.Proof.KeyFile
import Refine.MoulinUnaided.Proof.Marks
import Refine.MoulinUnaided.Proof.Program.Model
import Refine.MoulinUnaided.Proof.Program.Runs
import Refine.MoulinUnaided.Proof.Program.Tested
import Refine.MoulinUnaided.Proof.Engine.Top
import Refine.MoulinUnaided.Proof.BoxesMet
import Refine.MoulinUnaided.Proof.Engine.Model
import Refine.MoulinUnaided.Proof.Engine.Join
import Refine.MoulinUnaided.Proof.Engine.FirstDrawn
import Refine.MoulinUnaided.Proof.Engine.Tables
import Refine.MoulinUnaided.Proof.Engine.Fields
import Refine.MoulinUnaided.Proof.Engine.Decode
import Refine.MoulinUnaided.Witness.Programs
import Refine.MoulinUnaided.Witness.Engine
import Refine.MoulinUnaided.Witness.Runnable
import Refine.MoulinUnaided.Proof.Played
import Refine.MoulinUnaided.Proof.Lent
import Refine.MoulinUnaided.Proof.Honest
import Refine.MoulinUnaided.Proof.HonestSign
import Refine.MoulinUnaided.Proof.HonestKeygen
import Refine.MoulinUnaided.Proof.Suite
import Refine.MoulinUnaided.Proof.HasSuite
import Refine.MoulinUnaided.Witness.Playable
import Refine.MoulinUnaided.Witness.Delivers
import Refine.MoulinUnaided.Proof.Keys
import Refine.MoulinUnaided.Proof.Fitting
import MoulinUnaided.Main
import Moulin.IdealSigner.Main
/-! # The Rust crates moulin-mpc and moulin-unaided compute unaided Moulin: top theorems -/
namespace Refine.MoulinUnaided

theorem macs_refine : Macs := ⟨combine, opens, shown, checkShare⟩
theorem rounds_refine : Rounds := ⟨openW, openV, openCheck, respond, assembles⟩
theorem loading_refines : Loading := ⟨loads, lifting⟩
theorem keying_refines : Keying := ⟨converts, sharings, keyEnd, Wire.weighs, Wire.deals, Wire.keys⟩
theorem sessions_refine : Sessions := ⟨Wire.channels, Wire.signs⟩
theorem preparing_refines : Preparing := ⟨Wire.prepares, Wire.keyFile⟩
theorem consenting : Consenting := ⟨Wire.marks, Wire.consents, Wire.admits, Wire.frames⟩
theorem programs_refine : Programs :=
  ⟨Prog.batch, Prog.keygen, Prog.reshare, Prog.dealingWeights, Prog.tosses, Runs.meet, Runs.dealing⟩
theorem lattice_refines : Lattice :=
  ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.pads, Engine.strings, Engine.keyed⟩
theorem fitted : Fitted := ⟨Met.seats, Engine.met, ⟨Met.seated, Met.boxed, Wire.lends⟩⟩
theorem founded : Founded :=
  ⟨Prog.met, Prog.withTest, Runs.outputs, Runs.sizes_eq, Runs.testing,
  Engine.challenges, Engine.on_draws, Engine.on_streams, Engine.on_path, Engine.first_drawn, Engine.tables, Engine.tells,
  Engine.runnable, Met.lanes, Met.handed, fitting⟩
theorem joined_to_model : Joined := ⟨Wire.inverts, Wire.padsCancel, Wire.honest, Wire.Run.honestRun,
  Wire.Run.honestPrep, Met.honest, Wire.plays, Wire.played, Wire.wired, Wire.hasSuite⟩
theorem same_game : SameGame := sameGame
theorem same_wire : SameWire := sameWire
theorem carries : Carried := carried_of (_root_.MoulinUnaided.composes _root_.Moulin.IdealSigner.secure_classical)
theorem playable : Playable := Witness.playable
theorem delivers : Delivers := Forced.delivers
theorem refines : Claim := ⟨macs_refine, rounds_refine, loading_refines, keying_refines, sessions_refine, preparing_refines,
  consenting, programs_refine, lattice_refines, fitted, founded, joined_to_model, same_game, same_wire, carries, playable, delivers⟩
end Refine.MoulinUnaided

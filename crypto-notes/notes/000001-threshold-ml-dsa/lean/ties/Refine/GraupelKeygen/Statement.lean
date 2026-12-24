import Refine.GraupelKeygen.Statement.Joined
import Refine.GraupelKeygen.Statement.Honest
import Refine.GraupelKeygen.Statement.Meaning
import Refine.GraupelKeygen.Statement.Met
import Refine.GraupelKeygen.Statement.Hash
/-! # The crate graupel-keygen refines its specification, and its tests give those of Graupel.Keygen.Checks

Statement/Table, Public, Late and Early write rounds 0 to 32 on bytes, over the channel, the coins and the MAC check of
Refine.MoulinUnaided. Layout and Program write the program of rounds 4 to 17, and Meaning says what it computes. Calls holds the
laws on the calls that leave the crate, and Reading the claims on the public calls. Met joins these to the lattice engine,
and Joined carries the bound of the checks K1 to K5 to the code. Honest says what the steps of honest parties give together.
Same joins the program to Graupel.Keygen.Program. No game of the whole key generation is carried to the code.

The laws leave free what ML-KEM, the rows of the main ring and the lock rows, their adjoint, the loading of the table and the trial
block compute. No claim here says that two parties derive one pair key, that the stored shares share ok, or that an honest
run passes its tests. None gives the laws by which the keys are drawn, the products of the program in the rings of the model,
or Moulin.Engine.Layout.Fits, which the engine's theorem asks of a layout. -/
namespace Refine.GraupelKeygen
open Aeneas.Std Refine.MoulinUnaided Refine.MoulinUnaided.Wire moulin_mpc

/-- The calls of a party and of the coordinator on the lattice engine, with the crate's own placement and program. -/
def Whole [graupel_keygen.Ext] : Prop := ∀ U, Lawful U → ∃ pl, graupel_keygen.layout.placement = .ok pl ∧
  ∀ (G : Moulin.Engine.Setup) (D : Moulin.Engine.Scene G) j σ, Met.Sits D j σ →
    ∃ B : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine pl.layout (Engine.lattice calls j D Met.opened Met.held) σ,
      (∀ c, Engine.Expanded calls c → Stocks c pl.layout σ.crs σ.signers → B.Ready c) ∧
      PartyCalls U pl B (Program.run Met.read) ∧ DeskCalls U pl B (Program.run Met.read)
/-- The calls, for any engine and program under the laws of Box and Runs. -/
def Claim : Prop := (∀ _ : graupel_keygen.Ext, Rounds ∧ Sessions) ∧ ByChance ∧ Admits
/-- The crate's placement and program, the lattice engine and the reference string meet these laws. -/
def Lattice : Prop := (∀ _ : graupel_keygen.Ext, Program.Meet ∧ Met.Boxed ∧ Whole ∧ Met.Lends) ∧ Met.Seats
end Refine.GraupelKeygen

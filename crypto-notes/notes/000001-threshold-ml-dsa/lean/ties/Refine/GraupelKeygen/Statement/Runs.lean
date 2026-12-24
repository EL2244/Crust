import Refine.MoulinUnaided.Statement.Sessions
import Rust.GraupelKeygen.Funs
/-! # What rounds 0 to 22 ask of the program -/
noncomputable section
namespace Refine.GraupelKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Refine.MoulinUnaided Refine.MoulinUnaided.Wire moulin_mpc

/-- What the program leaves at a party: the long row and the 16 small rows. -/
abbrev Kept := RowsOf 1 256974 × RowsOf 16 3
/-- The program, on a party's shares of fresh values and products with the flag of the least party, or on none at the
coordinator, and on the opened products. -/
abbrev Run (ω : Type) := Option (List Fp × List Fp × Bool) → List Fp → Steps (Kept × ω)
def Keeps (first : Bool) (y : mac.Rows × mac.Rows) (x : Kept) : Prop := Stores y.1 first x.1 ∧ Stores y.2 first x.2

variable [X : graupel_keygen.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat}
/-- The code's program follows run on any returned values. -/
def Runs (pl : graupel_keygen.placement.Placement) (B : Box I pl.layout En σ) (run : Run ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 3 ∧
  ∀ mine p y z o, Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o →
    program.Program.take_products p y z ⦃ p => graupel_keygen.program.Secrets.new p pl ⦃ r => match r.1 with
      | .Err a => run mine o = .done (.error a)
      | .Ok s => Walks graupel_keygen.program.Secrets.stage (fun s p x => B.Weighed p x.2 ∧
          (mine.isSome → graupel_keygen.program.Secrets.keep s p ⦃ y => Keeps (role mine).2 y x.1 ⦄)) (run mine o) s r.2 ⦄ ⦄
end Refine.GraupelKeygen

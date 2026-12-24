import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
import Graupel.Turns.Keys.Strong.Proof.Tokens.Packed
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: a packed list holds valid signatures with different commitments -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Function Common Common.Threshold
open Graupel.LastMessage (Does sideOk)
open Graupel.Proof.Sign.Low (gives_all trueMove trueCall trueOp yields_exact)
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
variable (v : Bytes → Out) (rho : Key) (A : Mat)
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}
theorem trueAsk_eq {D D₀ ρ : Type} :
    trueAsk (S := S) (D := D) (D₀ := D₀) (ρ := ρ) v rho A = sideOk (sideOk (Sign.Low.trueAsk v rho A)) := by
  funext x y; rcases x with (_ | _) | _ <;> rfl
variable (R : Rosters S) (N : Links S) (P : Sign.Output → Prop)
theorem exact_control (i) : Exact (Reductions.control R N C Sign.Output) (trueCall v rho A) (trueOp v rho A)
    (· = (i.1.toPublic, i.2)) i P fun y => P y.1 := by
  refine ⟨rfl, fun x s => ?_, fun _ _ u => u⟩
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
theorem exact_handed (i) : Exact (Reductions.toHanded R N C Sign.Output) (trueOp v rho A) (Sign.Low.trueAsk v rho A)
    (·.1.toPublic = i.1) i (fun y => P y.1) P := by
  refine ⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩, fun x s => ?_, fun _ _ u => u⟩
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem exact_silent (i) (pk) : Exact (Tamper.silent F T N C) (trueMove v F T N) (trueCall v i.1.rho A)
    (·.1.pk = ⟨i.1.rho, A, high i.1.T⟩) i (fun f => Sign.Low.Sound v pk (some (f.msg, f.sig))) (Sign.Low.Sound v pk) := by
  refine ⟨⟨trivial, fun M e => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ _ => ?_⟩⟩⟩, fun x s => ?_, fun f s u => ?_⟩
  · obtain rfl : M = A := e rfl
    rfl
  · cases x
    case oracle z => cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
    all_goals exact gives_all _ fun _ => trivial
  · show Sign.Low.Sound _ _ (if _ then _ else _)
    split_ifs; exacts [u, nofun]
attribute [local irreducible] Does Layer.run in
theorem packed : Packed := fun E F T N o C n B => by
  refine ⟨light_packing n B, fun v A i => ?_⟩
  have a (j P) (l : P none) : Exact (toHanded F T N o C) (sideOk (sideOk (trueOp v i.1.rho A)))
      (sideOk (sideOk (Sign.Low.trueAsk v i.1.rho A))) (fun y => ∃ x, x.1.toPublic = j.1 ∧ y = id x) j (fun y => P y.1) P := by
    unfold toHanded Tamper.toHanded
    refine Exact.staged (ρ' := Halves) (exact_handed ..) (fun x _ n => ?_) l
    cases x <;> first | exact (n rfl).elim | trivial
  have b (j P) (l : P none) : Exact (control F T N o C) (sideOk (sideOk (trueCall v i.1.rho A))) (sideOk (sideOk (trueOp v i.1.rho A)))
      (fun y => ∃ x, x = (j.1.toPublic, j.2) ∧ y = id x) j P fun y => P y.1 := by
    unfold control Tamper.control
    refine Exact.staged (ρ' := Halves) (exact_control ..) (fun x _ n => ?_) l
    cases x <;> first | exact (n rfl).elim | trivial
  have c (j pk) : Exact (toWide F T N o C) (sideOk (sideOk (trueMove v F T N))) (sideOk (sideOk (trueCall v j.1.rho A)))
      (fun y => ∃ x, x.1.pk = ⟨j.1.rho, A, high j.1.T⟩ ∧ y = IdealKeygen.hide x) j
      (fun f => Sign.Low.Sound v pk (some (f.msg, f.sig))) (Sign.Low.Sound v pk) := by
    unfold toWide Tamper.toWide
    refine Exact.staged (ρ' := Halves) (exact_silent ..) (fun x _ n => ?_) ?_
    · cases x <;> first | exact (n rfl).elim | trivial
    · nofun
  rw [trueAsk_eq]
  refine (a i _ nofun).run ?_
  rintro k ⟨j, e, w⟩
  obtain rfl : j = k := w.symm
  refine (b _ _ nofun).run ?_
  rintro _ ⟨_, rfl, rfl⟩
  have := c (j.1.toPublic, j.2) ⟨i.1.rho, A, high i.1.T⟩
  rw [← e] at this ⊢
  refine this.run ?_
  rintro _ ⟨y, e, rfl⟩
  rw [← e]
  exact sound_packing (fun P y => yields_exact (fun _ => Iff.rfl) P) n B (IdealKeygen.hide y)
end Graupel.Turns.Keys.Strong.Plain

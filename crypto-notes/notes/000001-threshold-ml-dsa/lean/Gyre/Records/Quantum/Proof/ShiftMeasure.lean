import Gyre.Records.Quantum.Proof.ShiftDefs
import Gyre.Keyed.Quantum.Proof.ShiftMeasure
/-! # A shift keeps the law of the tables

A shift of the tables reads each point at one other point, by an injective change of the index, and adds a constant to a
uniform value or leaves it. The values of the tables are drawn independently, so such a map keeps their joint law. The
uniform link keys keep their law under a shift in the same way. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function MeasureTheory ProbabilityTheory
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay whole_map_reindex)
open Gyre.Engine (Valid)
open scoped ENNReal
variable {p : Setup} {π : Primitives}

/-! ## The tables -/
instance tableSpace (y : Late.In (kinds p π) ⊕ Side p π) : MeasurableSpace (Two Late.In.Out (Side.Out (p := p) (π := π)) y) := ⊤
instance tableDiscrete (y : Late.In (kinds p π) ⊕ Side p π) :
    DiscreteMeasurableSpace (Two Late.In.Out (Side.Out (p := p) (π := π)) y) := ⟨fun _ => trivial⟩
instance tableCountable (y : Late.In (kinds p π) ⊕ Side p π) : Countable (Two Late.In.Out (Side.Out (p := p) (π := π)) y) := by
  rcases y with y | x | x | a
  · cases y <;> infer_instance
  · cases x <;> infer_instance
  · cases x <;> infer_instance
  · infer_instance

variable (δ : Shift p π) (z : Seeds p.N π)
/-- The point of the private table that the shifted run reads at `x`. -/
def Shift.movedIn : In p π → In p π
  | .mask b K ct sid i l κ => .mask b (K + δ.U z ct) ct sid i l κ
  | .give K ct sid V i l => .give (K + δ.U z ct) ct sid V i l
  | .kappa k sid i l => .kappa (k + δ.D sid i l) sid i l
  | .stream k sid i l => .stream (k + δ.D sid i l) sid i l
  | .half k sid i l => .half (k + δ.D sid i l) sid i l
  | .tagKey k sid i l => .tagKey (k + δ.D sid i l) sid i l
  | x => x
/-- The point of the tables that the shifted tables read at `y`. -/
def Shift.moved : Late.In (kinds p π) ⊕ Side p π → Late.In (kinds p π) ⊕ Side p π
  | .inr (.inr (.inl x)) => .inr (.inr (.inl (δ.movedIn z x)))
  | y => y
/-- How the shifted tables change the value that they read. -/
def Shift.fix : (y : Late.In (kinds p π) ⊕ Side p π) → Two Late.In.Out Side.Out (δ.moved z y) → Two Late.In.Out Side.Out y
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inr a)) => fun (v : Fin (p.T + 1) → Key) => v + δ.dk a + δ.dr a
  | .inr (.inr (.inl x)) => match x with
    | .mask _ _ _ sid i l _ => fun (v : Key) => v + δ.D sid i l
    | .half _ sid i l => fun (v : Key) => v + δ.dh (sid, i) l
    | .tagKey _ sid i l => fun (v : Key) => v + δ.dt (sid, i) l
    | .give .. => id
    | .kappa .. => id
    | .stream .. => id
    | .tag .. => id
    | .pad .. => id
    | .coin _ => id
    | .hash _ => id
    | .nonce .. => id

theorem Shift.movedIn_movedIn (x : In p π) : δ.movedIn z (δ.movedIn z x) = x := by
  cases x <;> simp [Shift.movedIn, key_add_add]
theorem Shift.moved_injective : Injective (δ.moved z) := by
  refine Function.Involutive.injective fun y => ?_
  rcases y with y | x | x | a
  · rfl
  · rfl
  · simp only [Shift.moved, δ.movedIn_movedIn z]
  · rfl
theorem Shift.table_eq (T : Table p π) : δ.table z T = fun y => δ.fix z y (T (δ.moved z y)) := by
  funext y
  rcases y with y | x | x | a
  · rfl
  · rfl
  · cases x <;> rfl
  · rfl
theorem Shift.law_fix (y : Late.In (kinds p π) ⊕ Side p π) : (law₂ (δ.moved z y)).map (δ.fix z y) = law₂ y := by
  rcases y with y | x | x | a
  · exact PMF.map_id _
  · exact PMF.map_id _
  · cases x with
    | mask b K ct sid i l κ => exact unif_map_equiv (Equiv.addRight (δ.D sid i l))
    | half k sid i l => exact unif_map_equiv (Equiv.addRight (δ.dh (sid, i) l))
    | tagKey k sid i l => exact unif_map_equiv (Equiv.addRight (δ.dt (sid, i) l))
    | _ => exact PMF.map_id _
  · exact unif_map_equiv ((Equiv.addRight (δ.dk a)).trans (Equiv.addRight (δ.dr a)))
theorem Shift.measurable_table : Measurable (δ.table z : Table p π → Table p π) := by
  rw [show (δ.table z : Table p π → Table p π) = fun T y => δ.fix z y (T (δ.moved z y)) from funext (δ.table_eq z)]
  exact Measurable.of_eval fun y => (Measurable.of_discrete (f := δ.fix z y)).comp (measurable_pi_apply _)
/-- The shift as a measurable equivalence of tables. -/
def Shift.tableEquiv : Table p π ≃ᵐ Table p π where
  toFun := δ.table z
  invFun := δ.table z
  left_inv := δ.table_table z
  right_inv := δ.table_table z
  measurable_toFun := δ.measurable_table z
  measurable_invFun := δ.measurable_table z
theorem Shift.map_whole : (whole law₂).map (δ.table z) = whole (law₂ (p := p) (π := π)) := by
  rw [show (δ.table z : Table p π → Table p π) = fun T y => δ.fix z y (T (δ.moved z y)) from funext (δ.table_eq z)]
  exact whole_map_reindex law₂ (δ.moved z) (δ.moved_injective z) (δ.fix z) (δ.law_fix z)
/-- The shift of the tables keeps the law of the tables. -/
theorem shift_lintegral (F : Table p π → ℝ≥0∞) : ∫⁻ T, F (δ.table z T) ∂whole law₂ = ∫⁻ T, F T ∂whole law₂ := by
  calc ∫⁻ T, F (δ.table z T) ∂whole law₂ = ∫⁻ T, F ((δ.tableEquiv z) T) ∂whole law₂ := rfl
    _ = ∫⁻ T, F T ∂(whole law₂).map (δ.tableEquiv z) := (lintegral_map_equiv F _).symm
    _ = ∫⁻ T, F T ∂whole law₂ := congrArg (fun μ => ∫⁻ T, F T ∂μ) (δ.map_whole z)
/-- The shift of the uniform link keys keeps their law. -/
theorem shift_mean_uni (F : LinkKeys π → ℝ≥0∞) : mean (unif _) (fun u => F (δ.uni u)) = mean (unif _) F := by
  rw [← mean_map, show (unif (LinkKeys π)).map δ.uni = unif _ from unif_map_equiv (Equiv.addRight δ.du)]
end Gyre.Records.Typed.Lifted

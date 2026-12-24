import Graupel.Adaptive.Whole.Proof.HopKeys
import Graupel.Adaptive.Whole.Proof.HopWait
import Graupel.Adaptive.Whole.Proof.MirrorCells
import Graupel.Resets.Proof.MirrorPlan
/-! # Graupel under copies: one family of tables for both sides of the simulation -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law pair part table_countable)
open Graupel.Falls.Mirror (fixed_route)
variable {α : Type}

/-- The tables of the games on single attempts and on the gate. -/
abbrev Joint := Table' ⊕ (Gate.Edge ⊕ Shifted.Point)
abbrev Joint.Ans : Joint → Type := Two Table'.Ans Shifted.Cell.Ans
abbrev Joint.law : (z : Joint) → PMF z.Ans := laws Table'.law Shifted.Cell.law
instance joint_countable : ∀ z : Joint, Countable z.Ans
  | .inl z => table_countable z
  | .inr (.inl _) => inferInstanceAs (Countable Key)
  | .inr (.inr _) => inferInstanceAs (Countable Opener)
/-- A name for a pair. The cells under these names hold the values at inputs that name another pair. -/
def label (h : Party × Party) : Key := fun n => if n = 0 then h.1.castLE (by decide) else h.2.castLE (by decide)
theorem label_inj : Injective label := fun _ _ e =>
  Prod.ext (Fin.castLE_injective (by decide : 128 ≤ 256) (congrFun e 0)) (Fin.castLE_injective (by decide : 128 ≤ 256) (congrFun e 1))
/-- A cell of the family, with the map that reads a value from it. -/
abbrev Spot (β : Type) := (y : Joint) × (y.Ans → β)
def seen : (z : Oracle) → Spot z.Ans
  | .H x => ⟨.inl (.top (.inl (.inl (.inl (.h x))))), id⟩
  | .expandA ρ => ⟨.inl (.top (.inr (.a ρ))), id⟩
  | .halvesSk seed => ⟨.inl (.top (.inr (.main seed))), id⟩
  | .halvesOk seed => ⟨.inl (.top (.inr (.sub seed))), id⟩
  | .coinCommit tid i o => ⟨.inl (.seal (.coin tid i, o)), fun y => (y.1, y.2.1)⟩
  | .coin tid L pieces => ⟨.inl (.coin (tid, L, pieces)), id⟩
  | .blockId coin b => ⟨.inl (.top (.inl (.inr (.name coin b)))), id⟩
  | .streams n => ⟨.inl (.top (.inl (.inr (.gen n)))), id⟩
  | .wCommit rid a i o => ⟨.inl (.seal (.w rid a i, o)), fun y => (y.1, y.2.2)⟩
  | .gate view i κ a => ⟨.inr (.inr (view, i, κ, a)), id⟩
  | .lockMatrix rid a ct tag => ⟨.inl (.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))), id⟩
  | .zMask rid a i uk => ⟨.inl (.top (.inl (.inl (.inl (.hide (rid, a) i uk))))), id⟩
def owned : (x : PrfInput) → Spot x.Ans
  | .pad i j k x => ⟨.inl (.pad ((k, x), i, j)), part k⟩
  | .gate i j d k => ⟨.inr (.inl ((i, j), d, k)), id⟩
  | .coins i s u x => ⟨.inl (.place ⟨i, s, u, x⟩), id⟩
def spot : (z : Cell) → Spot z.Ans
  | .inl z => seen z
  | .inr c => if c.1 = pair c.2 then owned c.2 else ⟨.inl (.prf (label c.1) c.2), id⟩
theorem spot_own {h x} (c : h = pair x) : spot (.inr (h, x)) = owned x := if_pos c
theorem spot_spare {h x} (c : ¬ h = pair x) : spot (.inr (h, x)) = ⟨.inl (.prf (label h) x), id⟩ := if_neg c
theorem spot_law (z : Cell) : (Joint.law (spot z).1).map (spot z).2 = Cell.dist z := by
  rcases z with z | ⟨h, x⟩
  · exact (by cases z <;> rfl : _ = _).trans ((Falls.Mirror.place_law (.inl z)).trans (by cases z <;> rfl))
  · by_cases c : h = pair x
    · rw [spot_own c]
      cases x
      exacts [Falls.Wide.part_law .., PMF.map_id _, PMF.map_id _]
    · rw [spot_spare c]; exact PMF.map_id _
theorem spot_inj : Injective fun z => (spot z).1 := by
  have one (a : Oracle) (c : PrfCall) : (seen a).1 ≠ (spot (.inr c)).1 := by
    obtain ⟨h, x⟩ := c
    simp only [spot]
    split_ifs
    · cases a <;> cases x <;> exact nofun
    · cases a <;> exact nofun
  rintro (a | ⟨h, x⟩) (b | ⟨h', x'⟩) e
  · cases a <;> cases b <;> cases e <;> rfl
  · exact (one _ _ e).elim
  · exact (one _ _ e.symm).elim
  · simp only [spot] at e
    split_ifs at e with c c' c'
    · subst c c'; cases x <;> cases x' <;> cases e <;> rfl
    · cases x <;> cases e
    · cases x' <;> cases e
    · injection e with e; injection e with e e'; rw [label_inj e, e']
/-- The values of a table on this family. -/
def data (G : (z : Joint) → z.Ans) : Data :=
  ⟨fun z => G (.inl z), fun e => G (.inr (.inl e)), fun z => G (.inr (.inr z)), fun c => G (.inl (.prf (label c.1) c.2))⟩
theorem spot_data (G : (z : Joint) → z.Ans) (z : Cell) : (spot z).2 (G (spot z).1) = (data G).cell z := by
  rcases z with z | ⟨h, x⟩
  · cases z <;> rfl
  · by_cases c : h = pair x
    · rw [spot_own c]; refine Eq.trans ?_ (if_pos c).symm; cases x <;> rfl
    · rw [spot_spare c]; exact (if_neg c).symm
def route (z : Cell) : Prog Joint Joint.Ans z.Ans := (spot z).2 <$> call (spot z).1
theorem fixed_left (G : (z : Joint) → z.Ans) (p : Prog Cell Cell.Ans α) : fixed G (p.via route) = fixed (data G).cell p :=
  fixed_route (fun z => by exact congrArg PMF.pure (spot_data G z)) p
theorem lazy_left (p : Prog Cell Cell.Ans α) : lazy Joint.law (p.via route) (fun _ => none) = lazy Cell.dist p fun _ => none :=
  (congrArg (lazy Joint.law · _) (Moment.via_renamed (fun z => (spot z).1) (fun z => (spot z).2) p)).trans
    (lazy_renamed spot_inj spot_law p _ _ fun _ => rfl)
end Graupel.Resets.Mirror

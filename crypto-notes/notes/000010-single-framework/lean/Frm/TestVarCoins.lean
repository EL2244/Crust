import Frm.TestBox
import Frm.DlNear
/-! Tests of the conditions on the coins of a dealer and on the records that a source creates. -/
namespace Frm.Test.Coins
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss Frm.Dl

/-- Committee 0 has one coin, which the sharing of 1 moves by 1. -/
def one : Par Nat Nat (Fin 2) := ⟨fun _ => 0, fun _ => [], fun _ _ => 0, fun _ _ _ => 0, fun c => 1 - c, fun c _ => if c = 0 then 1 else 0⟩
def coin (b : Fin 2) (j : Nat) : Fin 2 := if j < 1 then b else 0
private theorem shift_coin (x b) : shift (Fin 2) (one.dim 0) (fun j => Mod.smul (one.κ 0 j) x) (coin b) = coin (b + x) := by
  funext j; by_cases h : j < 1 <;> simp [shift, one, coin, h, Mod.smul, Fin.one_mul]

/-- A shift adds to the first n coins and keeps the others. -/
theorem shifts : [0, 1, 2].map (shift Int 2 (fun _ => (10 : Int)) fun j => j) = [10, 11, 2] := by decide

/-- A uniform coin keeps its distribution under each shift. A fixed coin keeps it only under the shift by 0. -/
theorem fair_near : Fair one (unif [coin 0, coin 1]) ∧ ¬ Fair one (.pure (coin 0)) ∧ Near one (.pure (coin 0)) 0 0 ∧
    ¬ Near one (.pure (coin 0)) (1 / 2) 1 := by
  have t : Test fun ρ : Nat → Fin 2 => ind (ρ 0 == 0) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  refine ⟨fun x G => ?_, fun h => ?_, fun g _ => ?_, fun h => ?_⟩
  · simp only [E, unif, List.map, lsum, List.length, shift_coin]
    match x with
    | 0 => rfl
    | 1 => show _ = _ * G (coin 1) + (_ * G (coin 0) + 0); grind
  · have := h 1 fun ρ => ind (ρ 0 == 0); rw [E_pure, E_pure, shift_coin] at this; revert this; decide +kernel
  · rw [E_map, E_pure, E_pure, shift_coin, Rat.add_zero]; exact Rat.le_refl
  · have := h _ t; rw [E_map, E_pure, E_pure, shift_coin] at this; revert this; decide +kernel

/-- From the state s a call creates record s, with the value s + 10, and moves the state by c. -/
def counter (c : Nat) : Born (Pt := Nat) (Pb := Nat) (X := Nat) (.pure 1) (fun s _ => .pure (none, s)) fun s (_ : Unit) => .pure (s, s + c) where
  entry _ _ := none
  val _ g := some (g + 10)
  Live _ _ := False
  born _ s := some s
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start _ _ _ := id
  read _ _ _ _ := ⟨none, rfl, nofun⟩
  keep _ _ _ _ _ _ := nofun
  live _ _ _ _ _ := nofun
  link _ _ _ := nofun
  stay _ _ _ _ _ _ := id
  fixed _ _ _ _ _ _ := rfl

/-- The states J must hold the first state and be kept by calls, and on them each new record has a small number and a value in V. -/
theorem bounded : Bounded (counter 0) 2 (· = 11) (· = 1) ∧ ¬ Bounded (counter 0) 1 (· = 11) (· = 1) ∧ ¬ Bounded (counter 0) 2 (· = 12) (· = 1) ∧
    ¬ Bounded (counter 0) 2 (· = 10) (· = 0) ∧ ¬ Bounded (counter 1) 2 (· = 11) (· = 1) := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  refine ⟨⟨fun _ h => supp_pure h, fun _ _ _ h e => ?_, fun _ _ _ _ _ h e a b => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases supp_pure h; exact e
  · cases supp_pure h; cases e; cases a; cases b; decide
  · exact absurd (h.born 1 () _ 1 11 (s _) rfl rfl rfl).1 (by decide)
  · exact absurd (h.born 1 () _ 1 11 (s _) rfl rfl rfl).2 (by decide)
  · exact absurd (h.init 1 (s _)) (by decide)
  · exact absurd (h.step 1 () _ (s _) rfl) (by decide)

end Frm.Test.Coins

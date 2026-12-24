import Pingo.Robust.Main
import Pingo.Robust.Witness.Design.Players
import Pingo.Robust.Witness.Design.Entries
import Pingo.Main
/-! # The test beside cheaters, and a win in the game with a late turn -/
noncomputable section
namespace Pingo.Robust.Witness
open Classical Common JointTest

theorem tuned : ∀ r ∈ Coin.rows, Relation.Tuned r := Relation.allTuned
/-- A score that the new equations allow meets the cheater's clause of the test at each challenge. The window on the sum is apart. -/
theorem allowed_passes {Γ : Family} (hr : Γ.row ∈ Coin.rows) (C : Finset (Party Γ)) (A : Team Γ) (e ω) (c : Challenge) (j n)
    (hv : ¬ Γ.tw.void (ω j)) (hn : n ∈ Robust.allowed Γ.row c (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)) (e j)) : Looped.Proves e ω c j n := by
  refine ((Pingo.closedEnds Γ C A e ω c hr).1 j n).2 ?_
  rw [provable, if_neg hv]
  exact sound.2 _ _ _ _ _ (tuned _ hr) hn
/-- Witness: the test of the design can pass beside any cheaters, at all exponents, since idle entries prove 0 at each own challenge. -/
theorem passes_beside (Γ : Family) (hr : Γ.row ∈ rows) (C : Finset (Party Γ)) (h some' k n) (A : (test Γ C h some' k n).Team)
    (ω : Party Γ → Γ.tw.W) (hv : ∀ j, ¬ Γ.tw.void (ω j)) (c : Chal) :
    (test Γ C h some' k n).passes A (fun _ => some (Entries.idle 0)) ω c Γ.row.v0 0 := by
  obtain ⟨row, -, v1, v2, -⟩ := Design.first_value _ hr
  refine ⟨fun j _ => allowed_passes row C A.1 _ ω _ j 0 (hv j) (Entries.zero_allowed _ hr _ _ _ 0), ?_⟩
  show Γ.row.InWindow (((Γ.row.v0 : ℤ) + ∑ j ∈ A.1.1 ∩ C, (0 : ℤ) : ℤ) : ZMod (2 ^ 13))
  simp only [Finset.sum_const_zero, add_zero, Int.cast_natCast, Coin.Row.InWindow, ZMod.val_natCast_of_lt (show Γ.row.v0 < 2 ^ 13 by omega)]
  exact ⟨le_rfl, v2⟩
/-- A player that signs under the key zero and names no attempt. -/
def zeroLate {T : JointTest.Test} {a : Turn T} (P : Naming a) : P.Player := fun _ => do
  let hash (y : Bytes) : Prog (Bytes ⊕ P.Call) (Two (fun _ => Out) P.Answer) Out := call (R := Two (fun _ => Out) P.Answer) (.inl y)
  let k : KeyOnly.Public ← call (R := Two (fun _ => Out) P.Answer) (.inr (.inl ()))
  let o ← hash ((← digest hash k.pk []) ++ w1Encode 0)
  pure ([], ⟨take 48 o, 0, fun _ => false⟩)
/-- Witness: the game with a late turn is won under the key zero. -/
theorem late_wins {T : JointTest.Test} {a : Turn T} (P : Naming a) (μ) (N : Test.Counts) (κ : T.Known) :
    P.forgery μ N (pure (κ, 0)) (zeroLate P) = 1 := ((late T a P μ N _).1 _).trans (Design.wins T a N κ).2
end Pingo.Robust.Witness

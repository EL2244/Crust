import MoulinProg.SJudgeA2
/-! The verdict as a number. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

def firstBad (l : List Place) : Nat := (l.head?.map (·.val)).getD 256
theorem firstBad_le (l : List Place) : firstBad l ≤ 256 := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons j l => exact Nat.le_of_lt j.isLt
noncomputable def verdictOf (A B T : Prop) (l : List Place) : Nat :=
  if A then (if firstBad l < 256 then (if B then 2 + firstBad l else 0) else bit T) else 0
theorem verdict_call (A B T : Prop) (l : List Place) (a b c d : Nat) (ha : a = bit A) (hb : b = firstBad l) (hc : c = bit T) (hd : d = bit B) :
    j_verdict.Does O [a, b, c, d] [] fun r _ => r = verdictOf A B T l := by
  subst ha hb hc hd
  refine (j_verdict.spec O _ _ _ _ ⟨bit_le, firstBad_le l, bit_le, bit_le⟩).mono fun r _ h => h.trans ?_
  simp only [verdictOf, bit_eq_one]
theorem verdict_cases {U : Setup} {r : Res} {A B T S : Prop} {_ : Decidable B} {l : List Place} (h0 : ¬ A → Stops U r .quiet)
    (h1 : A → (∀ j, l.head? = some j → Stops U r (if B then .complaint j else .quiet)) ∧ (l = [] → ¬ T → Stops U r .quiet) ∧ (l = [] → T → S)) :
    (2 ≤ verdictOf A B T l → ∃ j : Place, verdictOf A B T l = 2 + j.val ∧ Stops U r (.complaint j)) ∧
    (verdictOf A B T l = 0 → Stops U r .quiet) ∧ (verdictOf A B T l = 1 → S) := by
  unfold verdictOf
  by_cases a : A
  · obtain ⟨b1, b2, b3⟩ := h1 a
    rw [if_pos a]
    cases l with
    | nil =>
      rw [if_neg (show ¬ firstBad [] < 256 from Nat.lt_irrefl _)]
      by_cases t : T
      · rw [bit_pos t]; exact ⟨fun h => absurd h (by decide), nofun, fun _ => b3 rfl t⟩
      · rw [bit_neg t]; exact ⟨fun h => absurd h (by decide), fun _ => b2 rfl t, nofun⟩
    | cons j l =>
      have s := b1 j rfl
      rw [show firstBad (j :: l) = j.val from rfl, if_pos j.isLt]
      by_cases b : B
      · rw [if_pos b] at s ⊢; exact ⟨fun _ => ⟨j, rfl, s⟩, fun h => by omega, fun h => by omega⟩
      · rw [if_neg b] at s ⊢; exact ⟨fun h => absurd h (by decide), fun _ => s, nofun⟩
  · rw [if_neg a]; exact ⟨fun h => absurd h (by decide), fun _ => h0 a, nofun⟩
theorem tells_eq {R : Par} {x : Nat} (h : x = kindOf R) :
    x % 2 ^ 1 ^^^ 1 = bit (R.kind = .batch) ∧ x % 2 ^^^ 1 = bit (R.kind = .batch) ∧ (x &&& 1) ^^^ 1 = bit (R.kind = .batch) := by
  subst h
  unfold kindOf
  cases R.kind
  · rw [bit_neg nofun]; dsimp only; decide
  · rw [bit_pos rfl]; dsimp only; split <;> decide
  · rw [bit_neg nofun]; dsimp only; decide
theorem and_bits {A B C D E : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C} {_ : Decidable D} {_ : Decidable E}
    (h : A ∧ B ∧ C ∧ D ↔ E) :
    bit A &&& bit B &&& bit C &&& bit D = bit E := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> simp [bit, ← h, a, b, c, d]
theorem word_call (hd : Vec) (x : Nat) (hs : x + 8 ≤ hd.size) (hb : Bnd hd 256) : load64.Does O [] [slice hd x 8] fun r _ => r = word hd x :=
  (load64.spec O _ (size_slice hs) hb.slice).mono fun _ _ h => h.1.trans (le_slice_zero (Nat.le_refl _))
theorem pxOf_splice {a b : Vec} (h : 104704 ≤ a.size) (hb : b.size = a.size - 104704) : pxOf (splice a 104704 b) = b := by
  rw [pxOf, size_splice]; exact slice_splice_same hb (by omega)
theorem sxOf_splice {a b : Vec} (h : 75048 ≤ a.size) (hb : b.size = a.size - 75048) : sxOf (splice a 75048 b) = b := by
  rw [sxOf, size_splice]; exact slice_splice_same hb (by omega)
end Threshold.JPf

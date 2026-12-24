import MoulinCores.Statement.Lift

/-! # Bits of a dealer, carries and chains -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical

theorem encodes : Encodes := by
  refine ⟨fun ξ => ?_, fun B => ⟨?_, ?_⟩⟩
  · have h : ξ.val < 8380417 := ZMod.val_lt ξ
    refine ⟨?_, fun B hB => ?_⟩
    · simp only [tie, larger]; omega
    · have := B.2
      simp only [tie] at hB
      show B.val ≤ min _ _
      omega
  · have := B.2; simp only [tie]; show _ < 8380417; omega
  · simp only [tie, upper]
    rw [Nat.cast_sub (Nat.div_le_self _ _)]; ring

namespace Lift

theorem ripple_eq (cuts : List ℕ) : ∀ m j c, c ≤ 1 → carryOut cuts m j c = (m % 2 ^ cuts.sum + j % 2 ^ cuts.sum + c) / 2 ^ cuts.sum := by
  induction cuts with
  | nil => intro m j c _; simp [carryOut, Nat.mod_one]
  | cons n rest ih =>
    intro m j c hc
    have hn : 0 < 2 ^ n := by positivity
    have hm := Nat.mod_lt m hn; have hj := Nat.mod_lt j hn
    have carry : (if 2 ^ n ≤ m % 2 ^ n + j % 2 ^ n then 1 else 0) + (if m % 2 ^ n + j % 2 ^ n + 1 = 2 ^ n then 1 else 0) * c =
        (m % 2 ^ n + j % 2 ^ n + c) / 2 ^ n := by
      symm
      split_ifs with a b b
      · omega
      · rw [zero_mul, add_zero]; exact (Nat.div_eq_iff hn).2 (by omega)
      · rw [zero_add, one_mul]; refine (Nat.div_eq_iff hn).2 ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega
      · rw [zero_mul, add_zero]; exact Nat.div_eq_of_lt (by omega)
    have le : (m % 2 ^ n + j % 2 ^ n + c) / 2 ^ n ≤ 1 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
    simp only [carryOut, List.sum_cons]
    rw [carry, ih _ _ _ le, pow_add, Nat.mod_mul, Nat.mod_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [show m % 2 ^ n + 2 ^ n * (m / 2 ^ n % 2 ^ rest.sum) + (j % 2 ^ n + 2 ^ n * (j / 2 ^ n % 2 ^ rest.sum)) + c =
      m % 2 ^ n + j % 2 ^ n + c + 2 ^ n * (m / 2 ^ n % 2 ^ rest.sum + j / 2 ^ n % 2 ^ rest.sum) by ring, Nat.add_mul_div_left _ _ hn]
    ring

/-! ## A chain commutes with maps of rings -/
theorem addUp_map {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (w : List R) (a : List (ℕ × ℤ)) : addUp (w.map φ) a = φ (addUp w a) := by
  simp only [addUp, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have : (w.map φ).getD t.1 0 = φ (w.getD t.1 0) := by rw [← List.getD_map w 0 φ, map_zero]
  simp only [comp, map_add, map_mul, map_intCast, this]
theorem words_map {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (inner : List (List (ℕ × ℤ))) : ∀ w : List R,
    inner.foldl (fun w a => w ++ [addUp w a]) (w.map φ) = (inner.foldl (fun w a => w ++ [addUp w a]) w).map φ := by
  induction inner with
  | nil => intro w; rfl
  | cons a rest ih => intro w; simp only [List.foldl_cons]; rw [← ih, List.map_append, addUp_map]; rfl
theorem line_map {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (e : Engine) (x : Fin e.dealers → R) (l) :
    e.line (fun p => φ (x p)) l = φ (e.line x l) := by
  rw [Engine.line, Engine.line, ← addUp_map, ← words_map, List.map_ofFn]; rfl

/-! ## A chain is affine -/
variable {D : ℕ}
/-- The map is a linear form plus a constant. -/
def Affine (g : (Fin D → ℤ) → ℤ) : Prop := ∃ (c : Fin D → ℤ) (k : ℤ), ∀ x, g x = ∑ p, c p * x p + k
theorem Affine.addUp {w : (Fin D → ℤ) → List ℤ} (h : ∀ i, Affine fun x => (w x).getD i 0) (a : List (ℕ × ℤ)) :
    Affine fun x => addUp (w x) a := by
  induction a with
  | nil => exact ⟨0, 0, fun x => by simp [MoulinCores.addUp]⟩
  | cons t rest ih =>
    obtain ⟨c, k, e⟩ := ih; obtain ⟨c', k', e'⟩ := h t.1
    refine ⟨fun p => t.2 * c' p + c p, t.2 * k' + min t.2 0 + k, fun x => ?_⟩
    have := e x
    simp only [MoulinCores.addUp, List.map_cons, List.sum_cons, Int.cast_id] at this ⊢
    rw [this, show (w x).getD t.1 0 = _ from e' x]
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]; ring
theorem affine_words (inner : List (List (ℕ × ℤ))) : ∀ (w : (Fin D → ℤ) → List ℤ) (n : ℕ), (∀ x, (w x).length = n) →
    (∀ i, Affine fun x => (w x).getD i 0) → ∀ i, Affine fun x => (inner.foldl (fun w a => w ++ [addUp w a]) (w x)).getD i 0 := by
  induction inner with
  | nil => intro w n _ h; exact h
  | cons a rest ih =>
    intro w n hn h
    refine ih (fun x => w x ++ [addUp (w x) a]) (n + 1) (fun x => by simp [hn]) fun i => ?_
    rcases lt_trichotomy i n with hi | rfl | hi
    · have (x : Fin D → ℤ) : (w x ++ [addUp (w x) a]).getD i 0 = (w x).getD i 0 := List.getD_append _ _ 0 i (by rw [hn]; exact hi)
      simpa only [this] using h i
    · have (x : Fin D → ℤ) : (w x ++ [addUp (w x) a]).getD i 0 = addUp (w x) a := by rw [List.getD_append_right _ _ _ _ (hn x).le]; simp [hn]
      simpa only [this] using Affine.addUp h a
    · exact ⟨0, 0, fun x => by beta_reduce; rw [List.getD_eq_default _ _ (by simp [hn]; omega)]; simp⟩
theorem line_eq (e : Engine) (x : Fin e.dealers → ℤ) (l) : e.line x l = ∑ p, e.matrix l p * x p - e.lost l := by
  obtain ⟨c, k, h⟩ : Affine fun x : Fin e.dealers → ℤ => e.line x l := by
    refine Affine.addUp (affine_words e.inner List.ofFn e.dealers (fun _ => List.length_ofFn) fun i => ?_) _
    by_cases hi : i < e.dealers
    · exact ⟨Pi.single ⟨i, hi⟩ 1, 0, fun x => by simp [List.getD_eq_getElem?_getD, hi, Pi.single_apply]⟩
    · exact ⟨0, 0, fun x => by beta_reduce; rw [List.getD_eq_default _ _ (by simpa using hi)]; simp⟩
  simp only [Engine.matrix, Engine.lost, h]
  simp [Pi.single_apply]

end Lift
end MoulinCores

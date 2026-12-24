import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Tauto
/-! # Two pairs of places at one distance: at most four such quadruples have the same places of odd multiplicity -/
namespace Graupel.Filter
open Finset

/-- A distance k and the first places i and j of two pairs. -/
abbrev Quad := Fin 256 × Fin 256 × Fin 256
def Quad.Ok (q : Quad) : Prop := 1 ≤ q.1.val ∧ q.1.val ≤ 127 ∧ q.2.1 ≠ q.2.2
def Quad.places (q : Quad) : List (Fin 256) := [q.2.1, q.2.1 + q.1, q.2.2, q.2.2 + q.1]
/-- The two pairs share a place. -/
def Quad.Path (q : Quad) : Prop := q.2.1 + q.1 = q.2.2 ∨ q.2.2 + q.1 = q.2.1
theorem carry (x k : Fin 256) : (x + k).val < 256 ∧ ((x + k).val = x + k ∨ (x + k).val + 256 = x + k) := by
  rw [Fin.val_add]; omega
theorem odd_count {q : Quad} (h : q.Ok) (p : Fin 256) : Odd (q.places.count p) ↔
    if q.2.1 + q.1 = q.2.2 then p = q.2.1 ∨ p = q.2.2 + q.1 else if q.2.2 + q.1 = q.2.1 then p = q.2.1 + q.1 ∨ p = q.2.2
    else p = q.2.1 ∨ p = q.2.1 + q.1 ∨ p = q.2.2 ∨ p = q.2.2 + q.1 := by
  obtain ⟨k, i, j⟩ := q
  have a := carry i k; have b := carry j k
  simp only [Quad.Ok, Quad.places, List.count_cons, List.count_nil, beq_iff_eq, Nat.odd_iff, ne_eq, Fin.ext_iff] at h ⊢
  generalize (i + k).val = x at *
  generalize (j + k).val = y at *
  split_ifs <;> first | omega | (simp only [true_or, or_true, iff_true, *] <;> omega) | (simp_all <;> omega)
theorem exists_odd {q : Quad} (h : q.Ok) : ∃ p, Odd (q.places.count p) := by
  by_cases a : q.2.1 + q.1 = q.2.2
  · exact ⟨q.2.1, by simp [odd_count h, a]⟩
  · exact ⟨q.2.2, by rw [odd_count h, if_neg a]; split_ifs <;> simp⟩
/-- The first pair and the first place of the second pair fix a quadruple. -/
def Quad.key (q : Quad) : Quad := (q.2.1, q.2.1 + q.1, q.2.2)
theorem key_inj : Function.Injective Quad.key := fun ⟨k, i, j⟩ ⟨k', i', j'⟩ h => by
  simp only [Quad.key, Prod.mk.injEq] at h
  obtain ⟨rfl, e, rfl⟩ := h
  rw [add_left_cancel e]
def partners (q : Quad) : List Quad :=
  let a := q.2.1; let b := q.2.1 + q.1; let c := q.2.2; let d := q.2.2 + q.1
  (a, b, c) :: (c, d, a) ::
    if b = c then [(d, c + 128, c + 128), (c + 128, a, d)]
    else if d = a then [(b, a + 128, a + 128), (a + 128, c, b)]
    else if a.val < c ∧ c.val < a + 128 ∨ c.val + 128 < a then [(a, c, b), (b, d, a)]
    else if c.val = a + 128 ∨ a.val = c + 128 then [(b, c, d), (d, a, b)]
    else [(c, a, d), (d, b, c)]
theorem length_partners (q : Quad) : (partners q).length = 4 := by simp only [partners]; split_ifs <;> rfl
/-- The place y lies k places after x. -/
def Step (k : ℕ) (x y : Fin 256) : Prop := y.val = x + k ∨ y.val + 256 = x + k
theorem paths {k k' : ℕ} {s m e s' m' e' x : Fin 256} (hk : 1 ≤ k ∧ k ≤ 127) (hk' : 1 ≤ k' ∧ k' ≤ 127) (a : Step k s m)
    (b : Step k m e) (a' : Step k' s' m') (b' : Step k' m' e') (c : Step 128 m x) (u : s' = s ∨ s' = e) (v : e' = s ∨ e' = e) :
    s' = s ∧ m' = m ∧ e' = e ∨ s' = e ∧ m' = x ∧ e' = s := by
  unfold Step at *
  rcases u with rfl | rfl <;> rcases v with rfl | rfl <;> simp only [Fin.ext_iff, true_and, and_true] <;> omega
theorem crowd {a b c d x y : Fin 256} (n : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c) (u : a = x ∨ a = y) (v : b = x ∨ b = y)
    (w : c = x ∨ c = y) : False := by omega
theorem squares4 {k k' : ℕ} {a b c d a' b' c' d' : Fin 256} (hk : 1 ≤ k ∧ k ≤ 127) (hk' : 1 ≤ k' ∧ k' ≤ 127) (s₁ : Step k a b)
    (s₂ : Step k c d) (s₃ : Step k' a' b') (s₄ : Step k' c' d') (n₁ : a' ≠ b') (n₂ : a' ≠ c') (n₃ : a' ≠ d') (n₄ : b' ≠ c')
    (n₅ : b' ≠ d') (n₆ : c' ≠ d') (u₁ : a' = a ∨ a' = b ∨ a' = c ∨ a' = d) (u₂ : b' = a ∨ b' = b ∨ b' = c ∨ b' = d)
    (u₃ : c' = a ∨ c' = b ∨ c' = c ∨ c' = d) (u₄ : d' = a ∨ d' = b ∨ d' = c ∨ d' = d) :
    (a', b', c') = (a, b, c) ∨ (a', b', c') = (c, d, a) ∨
    (a.val < c ∧ c.val < a + 128 ∨ c.val + 128 < a) ∧ ((a', b', c') = (a, c, b) ∨ (a', b', c') = (b, d, a)) ∨
    (c.val = a + 128 ∨ a.val = c + 128) ∧ ((a', b', c') = (b, c, d) ∨ (a', b', c') = (d, a, b)) ∨
    (c.val < a ∧ a.val < c + 128 ∨ a.val + 128 < c) ∧ ((a', b', c') = (c, a, d) ∨ (a', b', c') = (d, b, c)) := by
  unfold Step at *
  rcases u₁ with rfl | rfl | rfl | rfl <;> rcases u₂ with rfl | rfl | rfl | rfl <;> (try exact (n₁ rfl).elim) <;>
    rcases u₃ with rfl | rfl | rfl | rfl <;> (try exact (n₂ rfl).elim) <;> (try exact (n₄ rfl).elim) <;>
    rcases u₄ with rfl | rfl | rfl | rfl <;> (try exact (n₃ rfl).elim) <;> (try exact (n₅ rfl).elim) <;>
    (try exact (n₆ rfl).elim) <;> first
      | exact .inl rfl | exact .inr (.inl rfl) | (exfalso; omega)
      | exact .inr (.inr (.inl ⟨by omega, by simp⟩)) | exact .inr (.inr (.inr (.inl ⟨by omega, by simp⟩)))
      | exact .inr (.inr (.inr (.inr ⟨by omega, by simp⟩)))
theorem apart {q : Quad} (h : q.Ok) : q.2.1 ≠ q.2.1 + q.1 ∧ q.2.2 ≠ q.2.2 + q.1 ∧ q.2.1 + q.1 ≠ q.2.2 + q.1 := by
  have a := carry q.2.1 q.1; have b := carry q.2.2 q.1
  unfold Quad.Ok at h; omega
theorem mem_partners {q q' : Quad} (h : q.Ok) (h' : q'.Ok) (same : ∀ p, Odd (q.places.count p) ↔ Odd (q'.places.count p)) :
    q'.key ∈ partners q := by
  simp only [odd_count h, odd_count h'] at same
  have n := apart h; have n' := apart h'
  obtain ⟨k, i, j⟩ := q
  obtain ⟨k', i', j'⟩ := q'
  obtain ⟨k₁, k₂, ne⟩ := h
  obtain ⟨k₃, k₄, ne'⟩ := h'
  have c₁ : Step k i (i + k) := (carry i k).2
  have c₂ : Step k j (j + k) := (carry j k).2
  have c₃ : Step k' i' (i' + k') := (carry i' k').2
  have c₄ : Step k' j' (j' + k') := (carry j' k').2
  have c₅ : Step 128 i (i + 128) := (carry i 128).2
  have c₆ : Step 128 j (j + 128) := (carry j 128).2
  simp only [partners, Quad.key] at *
  generalize i + k = b at *
  generalize j + k = d at *
  generalize i' + k' = b' at *
  generalize j' + k' = d' at *
  by_cases p : b = j <;> by_cases p' : b' = j'
  all_goals simp only [p, p', if_true, if_false] at same ⊢
  · subst p p'
    rcases paths ⟨k₁, k₂⟩ ⟨k₃, k₄⟩ c₁ c₂ c₃ c₄ c₆ ((same i').2 (.inl rfl)) ((same d').2 (.inr rfl)) with e | e <;> simp [e]
  · subst p
    by_cases r' : d' = i' <;> simp only [r', if_true, if_false] at same
    · subst r'
      rcases paths ⟨k₁, k₂⟩ ⟨k₃, k₄⟩ c₁ c₂ c₄ c₃ c₆ ((same j').2 (.inr rfl)) ((same b').2 (.inl rfl)) with e | e <;> simp [e]
    · exact (crowd ⟨n'.1, ne', Ne.symm r', p'⟩ ((same i').2 (by simp)) ((same b').2 (by simp)) ((same j').2 (by simp))).elim
  · subst p'
    by_cases r : d = i <;> simp only [r, if_true, if_false] at same ⊢
    · subst r
      rcases paths ⟨k₁, k₂⟩ ⟨k₃, k₄⟩ c₂ c₁ c₃ c₄ c₅ ((same i').2 (.inl rfl)).symm ((same d').2 (.inr rfl)).symm with e | e <;> simp [e]
    · exact (crowd ⟨n.1, ne, Ne.symm r, p⟩ ((same i).1 (by simp)) ((same b).1 (by simp)) ((same j).1 (by simp))).elim
  · by_cases r : d = i <;> by_cases r' : d' = i' <;> simp only [r, r', if_true, if_false] at same ⊢
    · subst r r'
      rcases paths ⟨k₁, k₂⟩ ⟨k₃, k₄⟩ c₂ c₁ c₄ c₃ c₅ ((same j').2 (.inr rfl)).symm ((same b').2 (.inl rfl)).symm with e | e <;> simp [e]
    · exact (crowd ⟨n'.1, ne', Ne.symm r', p'⟩ ((same i').2 (by simp)) ((same b').2 (by simp)) ((same j').2 (by simp))).elim
    · exact (crowd ⟨n.1, ne, Ne.symm r, p⟩ ((same i).1 (by simp)) ((same b).1 (by simp)) ((same j).1 (by simp))).elim
    · rcases squares4 ⟨k₁, k₂⟩ ⟨k₃, k₄⟩ c₁ c₂ c₃ c₄ n'.1 ne' (Ne.symm r') p' n'.2.2 n'.2.1 ((same i').2 (by simp))
        ((same b').2 (by simp)) ((same j').2 (by simp)) ((same d').2 (by simp)) with e | e | ⟨u, e⟩ | ⟨u, e⟩ | ⟨u, e⟩
      · simp [e]
      · simp [e]
      · rw [if_pos u]; rcases e with e | e <;> simp [e]
      · rw [if_neg (by omega), if_pos u]; rcases e with e | e <;> simp [e]
      · rw [if_neg (by omega), if_neg (by omega)]; rcases e with e | e <;> simp [e]
end Graupel.Filter

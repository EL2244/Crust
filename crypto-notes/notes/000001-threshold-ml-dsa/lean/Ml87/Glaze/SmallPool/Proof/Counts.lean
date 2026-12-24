import Ml87.Glaze.SmallPool.Statement.Lemmas
-- At the constants of ML-DSA-87.
/-! # Counts, room and the small controls -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)

theorem counts : Counts := by unfold Counts; decide +kernel
theorem roundCounts : RoundCounts := by unfold RoundCounts; decide +kernel
theorem groups : Groups := by unfold Groups; decide +kernel
theorem gates_flags (n w) (x : Shape) : gates n w x = gates n w (flags x.c x.l x.h x.t) := rfl
theorem masks_flags (n w) (x : Shape) : masks n w x = masks n w (flags x.c x.l x.h x.t) := rfl
theorem length_pairs (r : Request) (x : Shape) : (x.pairs r).length = x.cts r + 5 * x.g₄ + 3 * x.g₃ + x.g₂ := by
  simp [Shape.pairs, Shape.count, List.length_flatMap, crosses, twos]; ring
/-- A coin has at least `2 n + 19` slots, or `2 n + 13`, and opens at most 8/11 of them under masks. -/
theorem slots_ge {n w} {x : Shape} (h₁ : 4 ≤ n) (h₂ : n ≤ 23) (h : ¬ (x.c ∧ x.t)) : 2 * n + 13 + 6 * w.toNat ≤ slots n w x ∧ 11 * (masks n w x + 1) ≤ 8 * slots n w x := by
  have : ∀ n ∈ Icc 4 23, ∀ w c l h t : Bool, ¬ (c ∧ t) → 2 * n + 13 + 6 * w.toNat ≤ slots n w (flags c l h t) ∧
    11 * (masks n w (flags c l h t) + 1) ≤ 8 * slots n w (flags c l h t) := by decide +kernel
  exact this n (mem_Icc.2 ⟨h₁, h₂⟩) w _ _ _ _ h
theorem depth_le {n} {x : Shape} (h : n ≤ 23) : depth n x ≤ 12 :=
  (by decide +kernel : ∀ n ∈ range 24, ∀ c l h t, depth n (flags c l h t) ≤ 12) n (mem_range.2 (by omega)) x.c x.l x.h x.t
theorem room : Room := by
  refine ⟨fun L hL G x ⟨_, h₁, h₂, h, hc, _⟩ => ?_, fun L hL G t h₀ h₁ => ?_, by decide +kernel, fun far t => ?_, fun far => ?_⟩
  · have a := (slots_ge (w := decide (L.comb ≠ 64)) h₁ h₂ h).1
    have b := (by decide +kernel : ∀ L ∈ lines, 35 ≤ 2 * L.chain + 13 + 6 * (decide (L.comb ≠ 64)).toNat) L hL
    have c := Nat.mul_le_mul_left (4 * G) (b.trans a)
    have d := (le_max_left _ _).trans hc
    simp only [Request.A] at d c
    omega
  · obtain ⟨a, b, c⟩ := (by decide +kernel : ∀ L ∈ lines, ∀ t, 4 ≤ L.chain ∧ L.chain ≤ 23 ∧ slots L.chain (L.comb ≠ 64) (flags false false false t) ≤ if t then 79 else 57) L hL t
    have d := Nat.mul_le_mul h₁ c
    have e : (flags false false false t).cts ⟨L.chain, G, L.far, L.comb ≠ 64⟩ ≤ 176 := by
      simp only [Shape.cts, Request.A]; simp only [flags] at *; cases t <;> simp at d ⊢ <;> omega
    exact ⟨h₀, a, b, by simp [flags], e, by rw [length_pairs]; simp only [flags] at *; omega, by simp [flags, Shape.u₄, Shape.u₃, Shape.u₂]⟩
  · have : ∀ t, slots 14 true (flags false false false t) ≤ 63 := by decide +kernel
    have e : (flags false false false t).cts ⟨14, 23, far, true⟩ = 1 := by
      have := this t; have := (slots_ge (n := 14) (w := true) (x := flags false false false t) (by omega) (by omega) (by simp [flags])).1
      simp only [Shape.cts, Request.A]; simp only [flags] at *; omega
    refine ⟨⟨by simp, by simp, by simp, by simp [flags], by omega, by rw [length_pairs, e]; simp [flags], by simp [flags, Shape.u₄, Shape.u₃, Shape.u₂]⟩, e, ?_⟩
    rw [Shape.pairs, e]; rfl
  · have s (a b c) : slots 14 true ⟨true, true, true, false, a, b, c⟩ = 47 := (by decide +kernel : slots 14 true (flags true true true false) = 47)
    simp only [Shape.Accepted, length_pairs, Shape.cts, Shape.u₄, Shape.u₃, Shape.u₂, Request.A, s]; decide
theorem chosen : Chosen := fun r t h₀ h₁ h₂ x hx => by
  obtain ⟨⟨c, l, h, g₄, g₃⟩, hm, e⟩ := List.mem_filterMap.1 hx
  dsimp only at e
  split_ifs at e with q
  cases e
  refine ⟨h₀, h₁, h₂, fun ⟨a, b⟩ => ?_, q.2.1, q.2.2, ?_⟩
  · simp only at a b; subst a b; simp at hm
  · have := q.1
    simp only [Shape.u₄, Shape.u₃, Shape.u₂] at this ⊢
    omega
theorem falseForm : FalseForm := fun m => by
  intro t e
  have two : (2 : Fp) ≠ 0 := by decide
  have : ln2 * ln2 = ln2 := by
    simp only [t] at e; field_simp at e; linear_combination e
  revert this; unfold ln2; decide
theorem unitsNeed : UnitsNeed := fun far => by
  have s : slots 14 true (flags false false true false) = 52 := by decide +kernel
  have e : (flags false false true false).cts ⟨14, 1, far, true⟩ = 1 := by simp only [Shape.cts, Request.A, s]; rfl
  exact ⟨e, by rw [Shape.pairs, e]; rfl, by show 18 < 21; omega, by show 16384 ≤ 16384; omega⟩

end Glaze.Game.Joined.OnEngine.Squares

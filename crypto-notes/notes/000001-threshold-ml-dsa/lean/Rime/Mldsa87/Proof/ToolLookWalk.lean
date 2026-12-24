import Quantum.Proof.RangeDepthCountGen
import Quantum.Proof.RangeDepthRotStart
import Quantum.Proof.RangeDepthWalkCore
import Rime.Mldsa87.Proof.ToolLookWalkTree
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Quantum.Deep.Walk
variable {C Y U A : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] {S : Regs}

theorem start (a : C → Y → A) (ha : Addr a) {ψ : S.Basis → ℂ} (h : mass ψ = 1) {β G r : ℝ} :
    On (Few (fun _ => ∅) ∅ 0) (real ∅ (flat (A := A) (C := C) (Y := Y) (U := U) ψ)) ∧
      owed (U := U) a ∅ β G r (real ∅ (flat ψ)) (first ψ) = √β + G * (√3 + 4) + r := by
  have e : real ∅ (flat (A := A) (C := C) (Y := Y) (U := U) ψ) = iota a *ᵥ first ψ := by
    have := sub_eq_zero.1 (Rot.len_zero (dist_first (U := U) a ψ rotBasic rotStart).le)
    rwa [comp, ← compl_empty] at this
  have empty (i : Real S.Basis C Y U A) (hi : (iota a *ᵥ first ψ) i ≠ 0) (x : C) : i.2.1 x = none := by
    rw [Count.iota_apply] at hi
    have : lift a i.2.1 i.2.2 = fun _ => none := by
      by_contra n; exact right_ne_zero_of_mul hi (if_neg n)
    exact (Count.lift_none _ _ x).1 (congrFun this x)
  have zero (K : DB C Y → Prop) (hK : ∀ D, K D → ∃ x u, D x = some u) : size K (iota (U := U) a *ᵥ first ψ) = 0 := by
    have : cut (fun i : Real S.Basis C Y U A => K i.2.1) (iota a *ᵥ first ψ) = 0 := by
      funext i
      unfold cut
      split_ifs with k
      · obtain ⟨x, u, hu⟩ := hK _ k
        by_contra n
        rw [empty i n x] at hu; cases hu
      · rfl
    rw [size, this]; simp [len]
  have l : len (first (C := C) (Y := Y) (U := U) ψ) = 1 := by rw [len_first, h, Real.sqrt_one]
  have p : len (iota (U := U) a *ᵥ first ψ) = 1 :=
    (iotaNorm _ C Y U A a _ ha fun j hj => (thin_first ψ j hj).1).trans l
  rw [e]
  refine ⟨fun i hi => ?_, ?_⟩
  · simp [Few, empty i hi]
  · rw [owed, weight, zero _ fun D ⟨c, _, u, _, _, k, _⟩ => ⟨c, u, k⟩, zero _ fun D ⟨c, _, u, _, _, _, k, _⟩ => ⟨c, u, k⟩,
      sub_self, l, p]
    simp [len]
theorem numbers (q d N M : ℝ) (hq : 0 ≤ q) (hN : 0 ≤ N) (hM : 0 < M) :
    2 * (√(N * ((12 * q + 4 * N) / M)) + Real.pi * √((q + N) / M) * √(d * q) * (√3 + 4) + N * (√M)⁻¹) ≤ look q d N M := by
  have m0 := Real.sqrt_pos.2 hM
  have h1 : √(N * (12 * q + 4 * N)) ≤ 7 / 2 * √(q * N) + 2 * N := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := Real.sq_sqrt (mul_nonneg hq hN)
    nlinarith [mul_nonneg hq hN, mul_nonneg (Real.sqrt_nonneg (q * N)) hN]⟩
  have h2 : √3 ≤ (1.74 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : Real.pi * (√3 + 4) ≤ 37 / 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.sqrt_nonneg 3]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ((q + N) * d * q))
  have e : √((q + N) * d * q) = √(q + N) * √(d * q) := by rw [mul_assoc, Real.sqrt_mul (by positivity)]
  rw [look, ← mul_div_assoc, Real.sqrt_div' _ hM.le, Real.sqrt_div' _ hM.le, le_div_iff₀ m0, e]
  rw [e] at h4
  have : 2 * (√(N * (12 * q + 4 * N)) / √M + Real.pi * (√(q + N) / √M) * √(d * q) * (√3 + 4) + N * (√M)⁻¹) * √M =
      2 * (√(N * (12 * q + 4 * N)) + Real.pi * (√3 + 4) * (√(q + N) * √(d * q)) + N) := by field_simp
  rw [this]; linarith
theorem core (hQ : Quiet) (hT : Turn) (hE : Error) (hC : Clashes) (hL : Layer) : Core := by
  intro C Y U A A' α _ _ _ _ _ _ _ a a' S t enc q d N ψ E ha ha' c h
  have := walk (E := E) (s₀ := q) (s₁ := N) ha ha' (by positivity) (by positivity) (by positivity) hQ hT hE hC hL rfl rfl rfl
    enc t c 0 0 ∅ (flat ψ) (flat ψ) (first ψ) (by omega) (by omega) (by simp) (thin_first ψ)
    (start (β := 0) (G := 0) (r := 0) a ha h).1 (start (β := 0) (G := 0) (r := 0) a' ha' h).1
  rw [(start a ha h).2, (start a' ha' h).2, ← chance_eq a ψ E c h, ← chance_eq a' ψ E c h] at this
  have n := numbers q d N (Fintype.card Y) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast Fintype.card_pos)
  push_cast at this
  rw [Near, add_zero]
  linarith
end Quantum.Deep.Looks

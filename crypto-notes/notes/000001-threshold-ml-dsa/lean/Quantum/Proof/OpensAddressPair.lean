import Quantum.Proof.OpensAddressMean
/-! # One step on a pair of states -/
noncomputable section
namespace Quantum.Opened.Addr
open Classical Finset Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

variable [Nonempty K] {j : J} {b s : ℝ} {O : Maps J K Y B B'} {O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)}
/-- The norms of the blocks of O between the states that do not read the key and those with mean zero. -/
structure Blocks (j : J) (b : ℝ) (O : Maps J K Y B B') (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) : Prop where
  pos : 0 ≤ b
  one : ∀ f, nm (ap O f) ≤ nm f
  one₀ : ∀ f : Vc J K Y B, nm (ap (fun _ => O₀) f) ≤ nm f
  eq : ∀ v, E j v = 0 → nm (E j (ap O v)) ≤ b * nm v
  qe : ∀ u, Inv j u → nm (ap O u - E j (ap O u)) ≤ b * nm u
  ee : ∀ u, Inv j u → nm (E j (ap O u) - ap (fun _ => O₀) u) ≤ b ^ 2 / 2 * nm u
theorem blocks {c : Ctx J K Y C} {n : ℕ} (h : Reads c j n O O₀) : Blocks j (2 * √(n / Fintype.card K : ℝ)) O O₀ := by
  obtain ⟨hO, h₀, ⟨A, hA, hD⟩, -⟩ := h
  have k := card_pos' (K := K)
  have r0 : (0 : ℝ) ≤ A.card / Fintype.card K := by positivity
  have r1 : (A.card / Fintype.card K : ℝ) ≤ n / Fintype.card K := div_le_div_of_nonneg_right (by exact_mod_cast hA) k.le
  have b2 : (2 * √(n / Fintype.card K : ℝ)) ^ 2 = 4 * (n / Fintype.card K) := by
    rw [mul_pow, Real.sq_sqrt (r0.trans r1)]; norm_num
  generalize (n / Fintype.card K : ℝ) = r at r1 b2
  let D : Vc J K Y B → Vc J K Y B' := fun f => ap O f - ap (fun _ => O₀) f
  have off (f) (w : (J → K) × Y) (a : w.1 j ∉ A) : D f w = 0 := by simp [D, ap, hD w a]
  have all (f) : sq (D f) ≤ 4 * sq f := by
    rw [sq, sq, mul_sum]; exact sum_le_sum fun w _ => shrinks_sub (hO w) h₀ _
  have inv (u) (hu : Inv j u) : sq (D u) ≤ 4 * r * sq u := by
    have : sq (D u) ≤ 4 * ∑ w : (J → K) × Y, if w.1 j ∈ A then ∑ b, ‖u w b‖ ^ 2 else 0 := by
      rw [sq, mul_sum]
      refine sum_le_sum fun w _ => ?_
      split_ifs with a
      · exact shrinks_sub (hO w) h₀ _
      · simp [off u w a]
    rw [sq_on hu] at this
    nlinarith [mul_le_mul_of_nonneg_right r1 (sq_nonneg' u)]
  have part (f) : sq (E j (D f)) ≤ r * sq (D f) := (sq_E_on (off f)).trans (mul_le_mul_of_nonneg_right r1 (sq_nonneg' _))
  have r2 := r0.trans r1
  refine ⟨by positivity, nm_ap hO, nm_ap fun _ => h₀, fun v hv => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have e : E j (ap O v) = E j (D v) := by rw [E_sub, E_ap, hv, ap_zero, sub_zero]
    refine nm_le_of_sq (by positivity) ?_
    rw [e, b2]; nlinarith [part v, mul_le_mul_of_nonneg_left (all v) r2]
  · have e : ap O u - E j (ap O u) = D u - E j (D u) := by rw [E_sub, E_of_inv (inv_ap O₀ hu)]; simp [D]
    rw [e]
    refine (nm_rest j _).trans (nm_le_of_sq (by positivity) ?_)
    rw [b2]; exact inv u hu
  · have e : E j (ap O u) - ap (fun _ => O₀) u = E j (D u) := by rw [E_sub, E_of_inv (inv_ap O₀ hu)]
    refine nm_le_of_sq (by positivity) ?_
    rw [e, b2]; nlinarith [part u, mul_le_mul_of_nonneg_left (inv u hu) r2]

variable (H : Blocks j b O O₀) {u v u' v' : Vc J K Y B}
include H
theorem pair_real (hu : Inv j u) (hv : E j v = 0) :
    sq (E j (ap O u + ap O v)) + sq (ap O u + ap O v - E j (ap O u + ap O v)) ≤ sq u + sq v := by
  rw [← sq_E, ← ap_add, ← sq_pair hu hv, ← nm_sq, ← nm_sq]
  exact pow_le_pow_left₀ (nm_nonneg _) (H.one _) 2
theorem pair_rest (hu : Inv j u) : nm (ap O u + ap O v - E j (ap O u + ap O v)) ≤ nm v + b * nm u := by
  rw [E_add, add_sub_add_comm]
  linarith [nm_add (ap O u - E j (ap O u)) (ap O v - E j (ap O v)), H.qe u hu, nm_rest j (ap O v), H.one v]
omit H in
theorem scale (hs : s = (1 + b ^ 2 / 2)⁻¹) : 0 ≤ s ∧ s ≤ 1 ∧ s * (1 + b ^ 2 / 2) = 1 ∧ 1 - s ≤ b ^ 2 / 2 := by
  have p : 0 < 1 + b ^ 2 / 2 := by positivity
  have e : s * (1 + b ^ 2 / 2) = 1 := hs ▸ inv_mul_cancel₀ p.ne'
  have z : 0 ≤ s := hs ▸ (inv_pos.2 p).le
  have o : s ≤ 1 := by nlinarith [mul_nonneg z (sq_nonneg b)]
  exact ⟨z, o, e, by nlinarith [mul_nonneg (sub_nonneg.2 o) (sq_nonneg b)]⟩
omit H in
theorem nm_left (hu : Inv j u) (hv : E j v = 0) : nm u ≤ nm (u + v) :=
  nm_mono (by rw [sq_pair hu hv]; linarith [sq_nonneg' v])
omit H in
theorem split_smul (s : ℝ) (x : Vc J K Y B) : x = (s : ℂ) • x + ((1 - s : ℝ) : ℂ) • x := by
  rw [← add_smul]; push_cast; simp
variable (hs : s = (1 + b ^ 2 / 2)⁻¹) {P : Vc J K Y B' → Vc J K Y B'}
include hs
theorem pair_ideal (hu : Inv j u') (hv : E j v' = 0) (add : ∀ f g, P (f + g) = P f + P g) (le : ∀ f, sq (P f) ≤ sq f)
    (fix : P (ap (fun _ => O₀) u') = ap (fun _ => O₀) u') :
    sq ((s : ℂ) • (ap (fun _ => O₀) u' + P (E j (ap O v')))) +
      sq ((s : ℂ) • (ap O u' + ap O v' - E j (ap O u' + ap O v'))) ≤ sq u' + sq v' := by
  obtain ⟨z, -, e, -⟩ := scale hs
  have a : sq (ap (fun _ => O₀) u' + P (E j (ap O v'))) ≤ sq (ap (fun _ => O₀) u' + E j (ap O v')) := by
    rw [← fix, ← add, fix]; exact le _
  have i : Inv j (ap (fun _ => O₀) u' + E j (ap O v')) := (inv_ap O₀ hu).add (inv_E j _)
  have p := sq_pair i (E_rest j (ap O u' + ap O v'))
  have q : ap (fun _ => O₀) u' + E j (ap O v') + (ap O u' + ap O v' - E j (ap O u' + ap O v')) =
      ap O (u' + v') - (E j (ap O u') - ap (fun _ => O₀) u') := by rw [E_add, ap_add]; abel
  have r : nm (ap O (u' + v') - (E j (ap O u') - ap (fun _ => O₀) u')) ≤ (1 + b ^ 2 / 2) * nm (u' + v') := by
    have := mul_le_mul_of_nonneg_left (nm_left hu hv) (show 0 ≤ b ^ 2 / 2 by positivity)
    linarith [nm_sub (ap O (u' + v')) (E j (ap O u') - ap (fun _ => O₀) u'), H.one (u' + v'), H.ee u' hu]
  have r2 := sq_le_of_nm r
  rw [← q, p, mul_pow, nm_sq, sq_pair hu hv] at r2
  have m (x : Vc J K Y B') : sq ((s : ℂ) • x) = s ^ 2 * sq x := by rw [← nm_sq, nm_smul s z, mul_pow, nm_sq]
  rw [m, m]
  calc _ ≤ s ^ 2 * ((1 + b ^ 2 / 2) ^ 2 * (sq u' + sq v')) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    _ = _ := by rw [← mul_assoc, ← mul_pow, e, one_pow, one_mul]
theorem pair_one (hv : E j v = 0) (hu' : Inv j u') :
    nm (E j (ap O u + ap O v) - (s : ℂ) • ap (fun _ => O₀) u') ≤ nm (u - u') + b ^ 2 * nm u' + b * nm v := by
  obtain ⟨z, o, -, l⟩ := scale hs
  have q : E j (ap O u + ap O v) - (s : ℂ) • ap (fun _ => O₀) u' = E j (ap O (u - u')) + E j (ap O v) +
      ((E j (ap O u') - ap (fun _ => O₀) u') + ((1 - s : ℝ) : ℂ) • ap (fun _ => O₀) u') := by
    rw [E_add, ap_sub, E_sub]; push_cast; rw [sub_smul, one_smul]; abel
  have a := nm_add (E j (ap O (u - u')) + E j (ap O v))
    ((E j (ap O u') - ap (fun _ => O₀) u') + ((1 - s : ℝ) : ℂ) • ap (fun _ => O₀) u')
  have a1 := nm_add (E j (ap O (u - u'))) (E j (ap O v))
  have a2 := nm_add (E j (ap O u') - ap (fun _ => O₀) u') (((1 - s : ℝ) : ℂ) • ap (fun _ => O₀) u')
  rw [nm_smul _ (sub_nonneg.2 o)] at a2
  have a3 := mul_le_mul l (H.one₀ u') (nm_nonneg _) (by positivity)
  rw [q]
  linarith [nm_E j (ap O (u - u')), H.one (u - u'), H.eq v hv, H.ee u' hu']
theorem pair_both (hu : Inv j u) (hv : E j v = 0) (hu' : Inv j u') (hv' : E j v' = 0) (le : ∀ f, nm (f - P f) ≤ nm f)
    (inv : Inv j (P (E j (ap O v')))) :
    √(sq (E j (ap O u + ap O v) - (s : ℂ) • (ap (fun _ => O₀) u' + P (E j (ap O v')))) +
      sq (ap O u + ap O v - E j (ap O u + ap O v) - (s : ℂ) • (ap O u' + ap O v' - E j (ap O u' + ap O v')))) ≤
      √(sq (u - u') + sq (v - v')) + b ^ 2 * √(sq u' + sq v') + b * nm v' := by
  obtain ⟨z, o, -, l⟩ := scale hs
  rw [← sq_pair ((inv_E j _).sub (((inv_ap O₀ hu').add inv).smul _)) (by rw [E_sub, E_smul, E_rest, E_rest, smul_zero, sub_zero]),
    ← sq_pair (hu.sub hu') (by rw [E_sub, hv, hv', sub_zero]), ← sq_pair hu' hv']
  have q : E j (ap O u + ap O v) - (s : ℂ) • (ap (fun _ => O₀) u' + P (E j (ap O v'))) +
      (ap O u + ap O v - E j (ap O u + ap O v) - (s : ℂ) • (ap O u' + ap O v' - E j (ap O u' + ap O v'))) =
      ap O (u - u' + (v - v')) + ((1 - s : ℝ) : ℂ) • ap O (u' + v') +
      (s : ℂ) • ((E j (ap O u') - ap (fun _ => O₀) u') + (E j (ap O v') - P (E j (ap O v')))) := by
    rw [E_add j (ap O u'), ap_add, ap_add, ap_sub, ap_sub]; push_cast
    simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
  rw [q]
  change nm _ ≤ nm _ + b ^ 2 * nm _ + _
  have a := nm_add (ap O (u - u' + (v - v')) + ((1 - s : ℝ) : ℂ) • ap O (u' + v'))
    ((s : ℂ) • ((E j (ap O u') - ap (fun _ => O₀) u') + (E j (ap O v') - P (E j (ap O v')))))
  have a1 := nm_add (ap O (u - u' + (v - v'))) (((1 - s : ℝ) : ℂ) • ap O (u' + v'))
  have a2 := nm_add (E j (ap O u') - ap (fun _ => O₀) u') (E j (ap O v') - P (E j (ap O v')))
  rw [nm_smul _ z] at a
  rw [nm_smul _ (sub_nonneg.2 o)] at a1
  have a3 := mul_le_mul l (H.one (u' + v')) (nm_nonneg _) (by positivity)
  have a4 := mul_le_of_le_one_left
    (nm_nonneg ((E j (ap O u') - ap (fun _ => O₀) u') + (E j (ap O v') - P (E j (ap O v'))))) o
  have a5 := mul_le_mul_of_nonneg_left (nm_left hu' hv') (show 0 ≤ b ^ 2 / 2 by positivity)
  linarith [H.one (u - u' + (v - v')), H.eq v' hv', H.ee u' hu', le (E j (ap O v'))]
end Quantum.Opened.Addr

import ExactSeeds.Proof.ValuesTools
/-! # Passing parts in the middle run

At each place the passing values are an interval, of which 631 values are near, for each shift and cell. So among the vectors
that pass at all places, the set of near places has a product distribution that reads neither. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open scoped ENNReal

/-- Vectors with entries in the sets `T i`, counted by the set of places whose entry is marked. -/
theorem card_marked {ι β : Type} [Fintype ι] [DecidableEq ι] (T : ι → Finset β) (P : β → Prop) {a b : ℕ}
    (ha : ∀ i, #{x ∈ T i | P x} = a) (hb : ∀ i, #{x ∈ T i | ¬ P x} = b) (S : Finset ι) :
    #{w ∈ Fintype.piFinset T | ({i | P (w i)} : Finset ι) = S} = a ^ #S * b ^ (Fintype.card ι - #S) := by
  have e : {w ∈ Fintype.piFinset T | ({i | P (w i)} : Finset ι) = S} =
      Fintype.piFinset fun i => if i ∈ S then {x ∈ T i | P x} else {x ∈ T i | ¬ P x} := by
    ext w
    simp only [mem_filter, Fintype.mem_piFinset, Finset.ext_iff, mem_univ, true_and, ← forall_and]
    refine forall_congr' fun i => ?_
    split_ifs with h <;> simp [h]
  rw [e, Fintype.card_piFinset]
  simp only [apply_ite card, ha, hb]
  rw [prod_ite, prod_const, prod_const, filter_univ_mem, filter_not, filter_univ_mem, card_univ_sdiff]
/-- The same count, over all sets of places with a property. -/
theorem card_over {ι β : Type} [Fintype ι] [DecidableEq ι] (T : ι → Finset β) (P : β → Prop) {a b : ℕ}
    (ha : ∀ i, #{x ∈ T i | P x} = a) (hb : ∀ i, #{x ∈ T i | ¬ P x} = b) (O : Finset ι → Prop) :
    #{w ∈ Fintype.piFinset T | O {i | P (w i)}} = ∑ S with O S, a ^ #S * b ^ (Fintype.card ι - #S) := by
  rw [card_eq_sum_card_fiberwise (f := fun w => ({i | P (w i)} : Finset ι)) (t := {S | O S})
    fun w hw => by simpa using (mem_filter.1 hw).2]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_marked T P ha hb S, filter_filter]
  exact congrArg card (filter_congr fun w _ => ⟨And.right, fun h => ⟨h ▸ (mem_filter.1 hS).2, h⟩⟩)
/-- A count by near and far places, as a chance of an overflow. -/
theorem sum_eq_rate {n : ℕ} (σ : Sorting n) {a b : ℕ} (h : 0 < a + b) :
    ((∑ S with σ.Over S, a ^ #S * b ^ (Fintype.card (Fin (n * 256)) - #S) : ℕ) : ℝ) =
      ((a + b : ℕ) : ℝ) ^ (n * 256) * σ.rate (a / (a + b : ℕ)) := by
  have h' : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [Sorting.rate, mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : #S ≤ n * 256 := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have e : (1 : ℝ) - a / (a + b : ℕ) = b / (a + b : ℕ) := by
    rw [eq_div_iff h', sub_mul, div_mul_cancel₀ _ h']; push_cast; ring
  have s : ((a + b : ℕ) : ℝ) ^ (n * 256) = ((a + b : ℕ) : ℝ) ^ #S * ((a + b : ℕ) : ℝ) ^ (n * 256 - #S) := by
    rw [← pow_add, Nat.add_sub_cancel' hS]
  rw [Fintype.card_fin, e, s, mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ h', mul_div_cancel₀ _ h']
  push_cast; rfl
/-- The vectors with entries in the sets `T i` whose marked places overflow. -/
theorem card_rate {n : ℕ} {β : Type} (σ : Sorting n) (T : Fin (n * 256) → Finset β) (P : β → Prop) {a b : ℕ} (h : 0 < a + b)
    (ha : ∀ i, #{x ∈ T i | P x} = a) (hb : ∀ i, #{x ∈ T i | ¬ P x} = b) (N : Vec n β → Finset (Fin (n * 256)))
    (hN : ∀ w i, i ∈ N w ↔ P (w i)) (W : Finset (Vec n β)) (hW : ∀ w, w ∈ W ↔ w ∈ Fintype.piFinset T ∧ σ.Over (N w)) :
    (#W : ℝ) = ((a + b : ℕ) : ℝ) ^ (n * 256) * σ.rate (a / (a + b : ℕ)) := by
  rw [← sum_eq_rate σ h, ← card_over T P ha hb σ.Over]
  refine congrArg _ (congrArg card (ext fun w => ?_))
  rw [hW, mem_filter]
  exact and_congr_right fun _ => Iff.of_eq (congrArg _ (ext fun i => by rw [hN, mem_filter, and_iff_right (mem_univ _)]))

/-! ## The low part -/

/-- The values of the cell `α` that pass under the shift `e`. -/
def passW (α : ZMod 16) (e : ℤ) : Finset Fq := {w | top w = α ∧ ¬ Refused (leakAt (kindW w) (distW w) e)}
theorem mem_passW {α : ZMod 16} {e : ℤ} {w : Fq} :
    w ∈ passW α e ↔ top w = α ∧ ¬ Refused (leakAt (kindW w) (distW w) e) := mem_filter.trans (and_iff_right (mem_univ _))
theorem card_of_kappa (α : ZMod 16) (T : Finset Fq) (S : Finset ℤ) (hS : ∀ k ∈ S, 0 ≤ k ∧ k < 523776)
    (h : ∀ w, w ∈ T ↔ top w = α ∧ kappa w ∈ S) : #T = #S := by
  rw [← card_kappa α S fun k hk => .inl (hS k hk)]
  exact congrArg card (ext fun w => by rw [h, mem_filter, and_iff_right (mem_univ _)])
theorem card_passW (α : ZMod 16) {e : ℤ} (he : |e| ≤ 196) : #(passW α e) = 523383 := by
  have he' := abs_le.1 he
  rw [card_of_kappa α _ (Icc (197 - e) (523579 - e)) (fun k hk => by rw [mem_Icc] at hk; omega) fun w => by
    rw [mem_passW, passW_iff w he, mem_Icc]; exact and_congr_right fun _ => by omega, Int.card_Icc]
  omega
theorem card_passW_far (α : ZMod 16) {e : ℤ} (he : |e| ≤ 196) : #{w ∈ passW α e | ¬ kindW w ≠ .far} = 522752 := by
  have he' := abs_le.1 he
  rw [card_of_kappa α _ (Icc 512 523263) (fun k hk => by rw [mem_Icc] at hk; omega) fun w => by
    rw [mem_filter, mem_passW, passW_iff w he, mem_Icc, not_not, kindW_far, and_assoc]
    exact and_congr_right fun _ => by omega, Int.card_Icc]
  rfl
theorem card_passW_near (α : ZMod 16) {e : ℤ} (he : |e| ≤ 196) : #{w ∈ passW α e | kindW w ≠ .far} = 631 := by
  have := card_filter_add_card_filter_not (s := passW α e) fun w => kindW w ≠ .far
  rw [card_passW_far α he, card_passW α he] at this
  omega
theorem mem_pi_passW {a : Tops} {e : Vec 6 ℤ} {w : Vec 6 Fq} :
    w ∈ Fintype.piFinset (fun k => passW (a k) (e k)) ↔ tops w = a ∧ ∀ k, ¬ Refused (leakW w e k) := by
  simp only [Fintype.mem_piFinset, mem_passW, forall_and, funext_iff]; rfl
/-- The one vector with the high bits `a` and with `κ + e = u`, for passing values `u`. -/
theorem low_once (a : Tops) {e u : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (hu : ∀ k, 197 ≤ u k ∧ u k ≤ G - 197) (w : Vec 6 Fq) :
    (tops w = a ∧ (∀ k, ¬ Refused (leakW w e k)) ∧ ∀ k, kappa (w k) + e k = u k) ↔
      w = fun k => point (a k) (u k - e k) := by
  have v (k) : Valid (a k) (u k - e k) := .inl (by have := abs_le.1 (he k); have := hu k; simp only [G] at this; omega)
  simp only [funext_iff, eq_point_iff (v _), ← forall_and]
  refine forall_congr' fun k => and_congr_right fun _ => ?_
  have := hu k
  simp only [G] at this
  rw [leakW, passW_iff _ (he k)]
  omega
/-- The vectors with the high bits `a` that pass at all places. -/
theorem card_pass_low (a : Tops) {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) :
    #{w : Vec 6 Fq | tops w = a ∧ ∀ k, ¬ Refused (leakW w e k)} = 523383 ^ 1536 := by
  have : ({w : Vec 6 Fq | tops w = a ∧ ∀ k, ¬ Refused (leakW w e k)} : Finset _) =
      Fintype.piFinset fun k => passW (a k) (e k) :=
    ext fun w => (mem_filter.trans (and_iff_right (mem_univ _))).trans mem_pi_passW.symm
  rw [this, Fintype.card_piFinset, prod_congr rfl fun k _ => card_passW (a k) (he k), prod_const, card_univ, Fintype.card_fin]

theorem middleLow : MiddleLow := by
  intro σ a e he
  refine ⟨fun u hu => card_eq_one.2 ⟨fun k => point (a k) (u k - e k), ext fun w => ?_⟩, ?_⟩
  · exact (mem_filter.trans (and_iff_right (mem_univ _))).trans ((low_once a he hu w).trans mem_singleton.symm)
  · refine (card_rate σ (fun k => passW (a k) (e k)) (fun w => kindW w ≠ .far) (a := 631) (b := 522752) (by norm_num)
      (fun k => by convert card_passW_near (a k) (he k)) (fun k => by convert card_passW_far (a k) (he k))
      (fun w => near (leakW w e)) (fun w k => by simp only [mem_near, leakW, leakAt]) _ fun w => ?_).trans ?_
    · rw [mem_filter, mem_pi_passW, and_iff_right (mem_univ _), and_assoc]
    · rw [show 6 * 256 = 1536 from rfl, show 631 + 522752 = 523383 from rfl, Nat.cast_ofNat, Nat.cast_ofNat]

/-! ## The nonce -/

/-- The chance of an event of the nonce is a count in its range. -/
theorem nonce_measure {n : ℕ} (E : Set (Vec n ℤ)) (T : Finset (Vec n ℤ))
    (h : ∀ y, y ∈ T ↔ (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧ y ∈ E) :
    (nonce n).toOuterMeasure E = #T * (1048576 : ℝ≥0∞)⁻¹ ^ (n * 256) := by
  rw [PMF.toOuterMeasure_apply_eq_of_inter_support_eq (t := T), PMF.toOuterMeasure_apply_finset,
    sum_congr rfl fun y hy => (nonce_apply y).trans (if_pos ((h y).1 hy).1), sum_const, nsmul_eq_mul]
  ext y
  exact and_congr_left fun hy => by rw [mem_coe, h, and_iff_right (nonce_range hy)]
/-- The values in the range of the nonce that pass under the shift `e`. -/
def passY (e : ℤ) : Finset ℤ := Icc (-524091 - e) (524091 - e)
theorem mem_passY {e : ℤ} (he : |e| ≤ 196) {y : ℤ} :
    y ∈ passY e ↔ (-524287 ≤ y ∧ y ≤ 524288) ∧ ¬ Refused (leakAt (kindY y) (distY y) e) := by
  have he' := abs_le.1 he
  rw [passY, mem_Icc]
  by_cases r : -524287 ≤ y ∧ y ≤ 524288
  · rw [passY_iff r.1 r.2 he]; omega
  · exact iff_of_false (by omega) fun h => r h.1
theorem card_passY (e : ℤ) : #(passY e) = 1048183 := by
  rw [passY, Int.card_Icc]; omega
theorem card_passY_far {e : ℤ} (he : |e| ≤ 196) : #{y ∈ passY e | ¬ kindY y ≠ .far} = 1047552 := by
  have he' := abs_le.1 he
  have : {y ∈ passY e | ¬ kindY y ≠ .far} = Icc (-523775) 523776 := ext fun y => by
    rw [mem_filter, passY, mem_Icc, mem_Icc, not_not]
    by_cases r : -524287 ≤ y ∧ y ≤ 524288
    · rw [kindY_far r.1 r.2]; omega
    · exact iff_of_false (fun h => r (by omega)) (by omega)
  rw [this, Int.card_Icc]; rfl
theorem card_passY_near {e : ℤ} (he : |e| ≤ 196) : #{y ∈ passY e | kindY y ≠ .far} = 631 := by
  have := card_filter_add_card_filter_not (s := passY e) fun y => kindY y ≠ .far
  rw [card_passY_far he, card_passY] at this
  omega
theorem mem_pi_passY {n : ℕ} {e : Vec n ℤ} (he : ∀ i, |e i| ≤ 196) {y : Vec n ℤ} :
    y ∈ Fintype.piFinset (fun i => passY (e i)) ↔ (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧ ∀ i, ¬ Refused (leakY y e i) := by
  rw [Fintype.mem_piFinset, ← forall_and]
  exact forall_congr' fun i => mem_passY (he i)
/-- The chance that all places of a part of the nonce pass. -/
theorem nonce_pass {n : ℕ} {e : Vec n ℤ} (he : ∀ i, |e i| ≤ 196) :
    (nonce n).toOuterMeasure {y | ∀ i, ¬ Refused (leakY y e i)} = (1048183 / 1048576) ^ (n * 256) := by
  rw [nonce_measure {y | ∀ i, ¬ Refused (leakY y e i)} (Fintype.piFinset fun i => passY (e i)) fun y => mem_pi_passY he,
    Fintype.card_piFinset, prod_congr rfl fun i _ => card_passY (e i), prod_const, card_univ, Fintype.card_fin,
    div_eq_mul_inv, mul_pow]
  norm_num

theorem middleNonce : MiddleNonce := fun n σ e he => by
  rw [nonce_measure _ {y ∈ Fintype.piFinset fun i => passY (e i) | σ.Over (near (leakY y e))} fun y => by
    rw [mem_filter, mem_pi_passY he, and_assoc]; rfl, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    card_rate σ (fun i => passY (e i)) (fun y => kindY y ≠ .far) (a := 631) (b := 1047552) (by norm_num)
      (fun i => by convert card_passY_near (he i)) (fun i => by convert card_passY_far (he i))
      (fun y => near (leakY y e)) (fun y i => mem_near _ i) _ fun y => mem_filter, div_pow]
  norm_num
  rw [one_div, inv_pow]; ring
end ExactSeeds.Proof

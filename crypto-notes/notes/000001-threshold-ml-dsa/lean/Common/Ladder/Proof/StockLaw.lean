import Common.Ladder.Statement.Stock
import Common.Tools.Mean
import Common.Tools.Ring
import Common.Tools.Rounding
import Common.Tools.Norm
import Common.Regularity.Main
import Common.Regularity.Proof.CellsPieces
/-! # One attempt of the stock signer: accepted responses, and the mass of `w₁` -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Regularity
open scoped ENNReal BigOperators

attribute [local irreducible] span
/-- The range of the nonce. -/
@[irreducible] def nonces : Finset (Vec 5 Fq) := Fintype.piFinset fun _ => span (-524287) 1048576
theorem mem_nonces {y : Vec 5 Fq} : y ∈ nonces ↔ ∀ i, y i ∈ span (-524287) 1048576 := by
  unfold nonces; exact Fintype.mem_piFinset
theorem mean_pi {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (lo : ℤ) (hm : m + 1 ≤ q) (g : (ι → Fq) → ℝ≥0∞) :
    ∑ v : ι → Fin (m + 1), g (fun i => ((lo + (v i).val : ℤ) : Fq)) = ∑ y ∈ Fintype.piFinset fun _ => span lo (m + 1), g y := by
  refine sum_bij (fun v _ i => ((lo + (v i).val : ℤ) : Fq)) (fun v _ => ?_) (fun v _ w _ e => ?_) (fun y hy => ?_) fun _ _ => rfl
  · exact Fintype.mem_piFinset.2 fun i => mem_span.2 ⟨_, by omega, by have := (v i).2; omega, rfl⟩
  · exact funext fun i => Fin.ext (span_injOn lo hm (by simpa using (v i).2) (by simpa using (w i).2) (congrFun e i))
  · choose j h0 h1 e using fun i => mem_span.1 (Fintype.mem_piFinset.1 hy i)
    refine ⟨fun i => ⟨(j i - lo).toNat, by have := h0 i; have := h1 i; omega⟩, mem_univ _, funext fun i => ?_⟩
    rw [e i]; congr 1; have := h0 i; simp only; omega
theorem mean_box (n : ℕ) {m : ℕ} (lo : ℤ) (hm : m + 1 ≤ q) (g : Vec n Fq → ℝ≥0∞) :
    mean (modq <$> boxInt n lo m) g = (∑ y ∈ Fintype.piFinset fun _ => span lo (m + 1), g y) / ((m + 1) ^ (n * 256) : ℕ) := by
  rw [boxInt, mean_map', mean_map', mean_unif, ← mean_pi lo hm g, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl
/-- The number of nonces. -/
@[irreducible] def count : ℕ := (1048575 + 1) ^ (5 * 256)
theorem mean_nonce (g : Vec 5 Fq → ℝ≥0∞) : mean nonce g = (∑ y ∈ nonces, g y) / count := by
  unfold nonce nonces count; exact mean_box 5 (m := 1048575) _ (by norm_num [q]) g
theorem sub_mem_nonces {z d : Vec 5 Fq} (hz : size (centred z) < 524288 - 196) (hd : ∀ i, Small (d i) 196) :
    z - d ∈ nonces := by
  refine mem_nonces.2 fun i => ?_
  obtain ⟨m, hm, hb⟩ := hd i
  have : (z i).valMinAbs.natAbs < 524288 - 196 := (natAbs_le_size (centred z) i).trans_lt hz
  obtain ⟨lo, hi⟩ := abs_le.1 hb
  exact mem_span.2 ⟨(z i).valMinAbs - m, by omega, by omega, by rw [Pi.sub_apply, hm]; simp⟩
theorem sum_shift {α : Type} [AddCommGroup α] (S : Finset α) (d : α) (φ : α → ℝ≥0∞)
    (h : ∀ z, φ z ≠ 0 → z ∈ S ∧ z - d ∈ S) : ∑ y ∈ S, φ (y + d) = ∑ z ∈ S, φ z :=
  sum_bij_ne_zero (fun y _ _ => y + d) (fun y _ hy => (h _ hy).1) (fun _ _ _ _ _ _ e => add_right_cancel e)
    (fun z _ hz => ⟨z - d, (h z hz).2, by rwa [sub_add_cancel], sub_add_cancel _ _⟩) fun _ _ _ => rfl
theorem rest_eq (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (y : Vec 5 Fq) :
    A.app (y + scale c (modq s.1)) - scale c (image A s) = A.app y - scale c (modq s.2) := by
  rw [Common.app_add, app_scale, image, Common.scale_add]; abel
theorem high_rest {w : Vec 6 Fq} {e : Vec 6 Fq} (he : ∀ k, Small (e k) 196) (h : size (lowBits (w - e)) < 261888 - 196) :
    highBits (w - e) = highBits w := funext fun k => by
  obtain ⟨m, hm, hb⟩ := he k
  have h1 : (lowBits (w - e) k).natAbs < 261888 - 196 := (natAbs_le_size _ k).trans_lt h
  have := hi_add (v := (w - e) k) (s := m) (by rw [lowBits_apply] at h1; rw [abs_lt]; omega) (abs_le.1 hb).1 (abs_le.1 hb).2
  rw [highBits_apply, highBits_apply, ← this, Pi.sub_apply, hm, sub_add_cancel]
/-- Accepted attempts have one distribution, whether the nonce or the response is drawn first. -/
theorem accepted_law (A : Mat) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (o : Out) (ct0 : Vec 6 Fq)
    (g : Vec 5 Fq → Vec 6 (ZMod 16) → ℝ≥0∞) :
    mean nonce (fun y => ind (Accepted (y + scale (sampleInBall o) (modq s.1))
        (A.app y - scale (sampleInBall o) (modq s.2)) ct0) * g (y + scale (sampleInBall o) (modq s.1)) (highBits (A.app y))) =
    mean nonce fun z => ind (Accepted z (A.app z - scale (sampleInBall o) (image A s)) ct0) *
        g z (highBits (A.app z - scale (sampleInBall o) (image A s))) := by
  rw [mean_nonce, mean_nonce, ← sum_shift nonces (scale (sampleInBall o) (modq s.1)) (fun z =>
    ind (Accepted z (A.app z - scale (sampleInBall o) (image A s)) ct0) *
      g z (highBits (A.app z - scale (sampleInBall o) (image A s)))) fun z hz => ?_]
  · refine congrArg (· / (count : ℝ≥0∞)) (sum_congr rfl fun y _ => ?_)
    simp only [rest_eq]
    by_cases h : Accepted (y + scale (sampleInBall o) (modq s.1)) (A.app y - scale (sampleInBall o) (modq s.2)) ct0
    · rw [high_rest (small_key o hs.2) h.2.1]
    · rw [ind_neg h, zero_mul, zero_mul]
  · have h : Accepted z (A.app z - scale (sampleInBall o) (image A s)) ct0 := by
      by_contra h; exact hz (by rw [ind_neg h, zero_mul])
    exact ⟨sub_zero z ▸ sub_mem_nonces (d := 0) h.1 fun _ => small_zero, sub_mem_nonces h.1 (small_key o hs.1)⟩
/-- The hint of an accepted attempt leads back to the high bits of `r`. -/
theorem hint_back {z : Vec 5 Fq} {r ct0 : Vec 6 Fq} (h : Accepted z r ct0) :
    (fun i => useHint (makeHint (-ct0) (r + ct0) i) ((r + ct0) i)) = highBits r := by
  rw [useHint_makeHint_vec (by rw [Common.size_neg]; exact h.2.2.1), add_neg_cancel_right]

/-! ## The mass of one value of `w₁` -/
theorem norm_hat_le {β : Type} [Fintype β] {psi : Fq → ℝ} {S : Finset Fq} {mark : Fq → β} (h : Envelope psi S mark)
    (x : Fq) : ‖hat S x‖ ≤ #S * psi x := by
  refine le_trans ?_ (h x)
  rw [hat, ← sum_fiberwise_of_maps_to (g := mark) (t := univ) fun _ _ => mem_univ _]
  exact norm_sum_le _ _
theorem cell_card {S : Finset Fq} {a : ZMod 16} (hS : ∀ s, s ∈ S ↔ hi s = a) : #S ≤ 523777 := by
  have hl := least_cases a
  obtain rfl : S = span (523776 * a.val + least a) (261889 - least a).toNat :=
    Finset.ext fun s => (hS s).trans (cell_iff a s)
  rw [card_span _ (by unfold q; omega)]
  omega
theorem terms_le {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℝ} (hc : 0 < c) {Q : ℝ} (hQ : 0 < Q) {x ψ : ι → ℝ}
    {y n χ : κ → ℝ} (x0 : ∀ i, 0 ≤ x i) (y0 : ∀ k, 0 ≤ y k) (hx : ∀ i, x i ≤ c * ψ i) (hy : ∀ k, y k ≤ n k * χ k) :
    (∏ k, y k / Q) * ∏ i, x i / c ≤ (∏ k, n k / Q) * ((∏ k, χ k) * ∏ i, ψ i) := by
  have h (k : κ) : y k / Q ≤ n k / Q * χ k := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hy k) hQ.le
  rw [← mul_assoc, ← prod_mul_distrib]
  exact mul_le_mul (prod_le_prod₀ (fun k _ => div_nonneg (y0 k) hQ.le) fun k _ => h k)
    (prod_le_prod₀ (fun i _ => div_nonneg (x0 i) hc.le) fun i _ => (div_le_iff₀' hc).2 (hx i))
    (prod_nonneg fun i _ => div_nonneg (x0 i) hc.le) (prod_nonneg fun k _ => (div_nonneg (y0 k) hQ.le).trans (h k))
theorem mass_le (A : Mat) (Y : Finset Fq) (hY : Y.Nonempty) (env : Envelope psiY Y (zMark 0)) (a : Vec 6 (ZMod 16))
    (W : Vec 6 (Finset Fq)) (hW : ∀ k s, s ∈ W k ↔ hi s = a k) :
    (#{y ∈ Fintype.piFinset fun _ => Y | ∀ k, A.app y k ∈ W k} : ℝ) / (∏ _i : Fin (5 * 256), (#Y : ℝ)) ≤
      (∏ k, (#(W k) / q : ℝ)) * (1 + fine A) := by
  have h := (abs_le.1 (oneMatrix A (fun _ => Y) W fun _ => hY)).2
  have hq : (0 : ℝ) < q := by norm_num [q]
  have hc : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  rw [mul_add, mul_one, ← sub_le_iff_le_add', fine, bound]
  generalize univ.erase (0 : Vec 6 Fq) = U at h ⊢
  refine h.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun v _ => terms_le hc hq (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i => norm_hat_le env _) fun k => norm_hat_le (low_envelope envF (e' := 0) (hW k) small_zero ⟨0, by simp, by simp⟩) _
theorem share_nat : 523777 ^ 1536 * 2 ^ 6143 ≤ 8380417 ^ 1536 := by decide +kernel
theorem share_le (W : Vec 6 (Finset Fq)) (hW : ∀ k, #(W k) ≤ 523777) : ∏ k, (#(W k) / q : ℝ) ≤ 1 / 2 ^ 6143 := by
  have hq : (0 : ℝ) < q := by norm_num [q]
  refine (prod_le_prod₀ (g := fun _ => (523777 / q : ℝ)) (fun _ _ => div_nonneg (Nat.cast_nonneg _) hq.le)
    fun k _ => div_le_div_of_nonneg_right (by exact_mod_cast hW k) hq.le).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, div_pow, div_le_div_iff₀ (pow_pos hq _) (pow_pos two_pos _), one_mul]
  have := (Nat.cast_le (α := ℝ)).2 share_nat
  rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at this
theorem sum_ind {α : Type} (S : Finset α) (p p' : α → Prop) [DecidablePred p'] (h : ∀ y, p y ↔ p' y) :
    ∑ y ∈ S, ind (p y) = (#{y ∈ S | p' y} : ℕ) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ind_congr (h y), ind]
  split_ifs <;> simp
theorem halve {x f D : ℝ} (hD : 0 < D) (hx : x ≤ 1 / (D * 2)) (f0 : 0 ≤ f) (f1 : f ≤ 1) : x * (1 + f) ≤ D⁻¹ :=
  (mul_le_mul hx (show 1 + f ≤ 2 by linarith) (by linarith) (by positivity)).trans_eq (by field_simp)
theorem of_real {N c k : ℕ} (hc : 0 < c) (h : (N : ℝ) / c ≤ (2 ^ k)⁻¹) : (N : ℝ≥0∞) / c ≤ (2 ^ k)⁻¹ := by
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_div_of_pos (by exact_mod_cast hc), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at this
theorem cells_mass {A : Mat} (hA : fine A ≤ 1) (x : Vec 6 (ZMod 16)) (W : Vec 6 (Finset Fq)) (hW : ∀ k s, s ∈ W k ↔ hi s = x k) :
    mean nonce (fun y => ind (highBits (A.app y) = x)) ≤ (2 ^ 6142)⁻¹ := by
  have hY : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have h := mass_le A _ hY (z_envelope envY small_zero) x W hW
  have c : ∏ _i : Fin (5 * 256), (#(span (-524287) 1048576) : ℝ) = count := by
    rw [card_span _ (by norm_num [q]), prod_const, card_univ, Fintype.card_fin]
    unfold count; exact (Nat.cast_pow _ _).symm
  rw [c] at h
  rw [mean_nonce, sum_ind nonces (fun y => highBits (A.app y) = x) (fun y => ∀ k, A.app y k ∈ W k) fun y => funext_iff.trans (forall_congr' fun k => by rw [highBits_form]; exact (hW k _).symm)]
  refine of_real (by unfold count; exact pow_pos (Nat.succ_pos _) _) ?_
  unfold nonces
  exact h.trans (halve (pow_pos two_pos _) ((share_le W fun k => cell_card (hW k)).trans_eq (by rw [← pow_succ]))
    (Main.meanFine.1 A) hA)
theorem w1_mass {A : Mat} (hA : fine A ≤ 1) (x : Vec 6 (ZMod 16)) :
    mean nonce (fun y => ind (highBits (A.app y) = x)) ≤ (2 ^ 6142)⁻¹ :=
  have : ∀ a : ZMod 16, ∃ S : Finset Fq, ∀ s, s ∈ S ↔ hi s = a := fun a => ⟨_, mem_cell hi a⟩
  cells_mass hA x (fun k => (this (x k)).choose) fun k => (this (x k)).choose_spec
theorem mean_ind_lt {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) :
    mean (unif α) (fun a => ind (1 < f a)) ≤ .ofReal (𝔼 a, f a) := by
  rw [mean_unif, expect_eq_sum_div_card, card_univ, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a]
  gcongr with a
  by_cases h : 1 < f a
  · rw [ind_pos h]; exact ENNReal.one_le_ofReal.2 h.le
  · rw [ind_neg h]; exact zero_le
theorem irregular : mean (unif Mat) (fun A => ind (1 < fine A)) ≤ (2 ^ 395)⁻¹ := by
  refine (mean_ind_lt fine Main.meanFine.1).trans ((ENNReal.ofReal_le_ofReal Main.meanFine.2).trans_eq ?_)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
end Common.Ladder

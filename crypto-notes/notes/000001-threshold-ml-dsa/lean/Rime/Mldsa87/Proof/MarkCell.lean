import Rime.Mldsa87.Proof.MarkPlan
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Matrix
variable {E : Type} [Fintype E]

theorem cell_real {a b p q ε s s' : ℝ} (ha : a ^ 2 ≤ 1 + ε) (hb : b ^ 2 ≤ ε) (hs : 0 < s) (h : s < s') (h1 : s' ≤ 1) :
    (a * p + b * q) ^ 2 + (1 / s' - 1) * (b * p + a * q) ^ 2 ≤ (1 + ε / (s' - s)) * (p ^ 2 + (1 / s - 1) * q ^ 2) := by
  have he : 0 ≤ ε := (sq_nonneg b).trans hb
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ s' = s + δ := ⟨s' - s, by linarith, by ring⟩
  rw [add_sub_cancel_left, ← sub_nonneg]
  have key : (1 + ε / δ) * (p ^ 2 + (1 / s - 1) * q ^ 2) -
      ((a * p + b * q) ^ 2 + (1 / (s + δ) - 1) * (b * p + a * q) ^ 2) =
      (1 + ε - a ^ 2) * (p ^ 2 + (1 - s) / s * q ^ 2) + (ε - b ^ 2) * (q ^ 2 + (1 - δ) / δ * p ^ 2) +
      (s * b * p - δ * a * q) ^ 2 / (s * δ * (s + δ)) + ε * (1 - (s + δ)) / (s * δ) * q ^ 2 := by
    field_simp
    ring
  have u1 : 0 ≤ 1 + ε - a ^ 2 := by linarith
  have u2 : 0 ≤ ε - b ^ 2 := by linarith
  have u3 : 0 ≤ 1 - s := by linarith
  have u4 : 0 ≤ 1 - δ := by linarith
  have u5 : 0 ≤ 1 - (s + δ) := by linarith
  rw [key]
  positivity
theorem cell : Cell := by
  intro α β ε ha hb s s' hs h h1 u
  have e0 : (rot α β *ᵥ u) false = α * u false - β * u true := by simp [rot, mulVec, dotProduct]; ring
  have e1 : (rot α β *ᵥ u) true = β * u false + α * u true := by simp [rot, mulVec, dotProduct]; ring
  have n0 : ‖α * u false - β * u true‖ ≤ ‖α‖ * ‖u false‖ + ‖β‖ * ‖u true‖ := by
    simpa only [norm_mul] using norm_sub_le (α * u false) (β * u true)
  have n1 : ‖β * u false + α * u true‖ ≤ ‖β‖ * ‖u false‖ + ‖α‖ * ‖u true‖ := by
    simpa only [norm_mul] using norm_add_le (β * u false) (α * u true)
  have y : 0 ≤ price s' := sub_nonneg.2 (one_le_one_div (hs.trans h) h1)
  rw [e0, e1]
  refine le_trans ?_ (cell_real ha hb hs h h1)
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) n0 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n1 2) y)

theorem tens_mul (M M' : E → Turn) : tens M * tens M' = tens fun x => M x * M' x := by
  ext b b'
  simp only [tens, mul_apply, of_apply, ← prod_mul_distrib]
  rw [prod_univ_sum]
  exact sum_congr Fintype.piFinset_univ.symm fun _ _ => rfl
theorem tens_one (u : (E → Bool) → ℂ) : tens (fun _ => 1) *ᵥ u = u := by
  funext b
  simp only [tens, mulVec, dotProduct, of_apply]
  rw [sum_eq_single b]
  · simp
  · intro b' _ hb
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
    rw [prod_eq_zero (f := fun x => (1 : Turn) (b x) (b' x)) (mem_univ x) (one_apply_ne hx.symm), zero_mul]
  · simp
theorem tensor : Tens := fun _ _ M M' => ⟨tens_mul M M', by
  ext b b'
  simp only [tens, conjTranspose_apply, of_apply, star_prod], tens_one⟩

theorem turns_one (x : E) (Θ : Turn) (w : (E → Bool) → ℂ) (b : E → Bool) :
    (turns {x} Θ *ᵥ w) b = (Θ *ᵥ fun c => w (Function.update b x c)) (b x) := by
  have entry (c : Bool) : turns {x} Θ b (Function.update b x c) = Θ (b x) c := by
    simp only [turns, tens, of_apply]
    rw [prod_eq_single x]
    · simp
    · intro y _ hy; rw [Function.update_of_ne hy, if_neg (by simpa using hy), one_apply_eq]
    · simp
  simp only [mulVec, dotProduct, Fintype.sum_bool]
  rw [Fintype.sum_eq_add (Function.update b x true) (Function.update b x false), entry, entry]
  · intro e; simpa using congrFun e x
  · intro b' hb
    have : ∃ y, y ≠ x ∧ b y ≠ b' y := by
      by_contra n
      push Not at n
      have e : b' = Function.update b x (b' x) := by
        funext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy, n y hy]
      cases h : b' x
      · exact hb.2 (h ▸ e)
      · exact hb.1 (h ▸ e)
    obtain ⟨y, hy, ne⟩ := this
    simp only [turns, tens, of_apply]
    rw [prod_eq_zero (mem_univ y) (by rw [if_neg (by simpa using hy)]; exact one_apply_ne ne), zero_mul]
theorem sum_pairs (x : E) (G : (E → Bool) → ℝ) :
    ∑ b, (G (Function.update b x false) + G (Function.update b x true)) = 2 * ∑ b, G b := by
  let e : Equiv.Perm (E → Bool) := Function.Involutive.toPerm (fun b => Function.update b x (!b x)) fun b => by simp
  rw [two_mul]
  nth_rw 2 [← Equiv.sum_comp e G]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  show _ = G b + G (Function.update b x (!b x))
  cases h : b x
  · rw [← h, Function.update_eq_self, h]; rfl
  · rw [← h, Function.update_eq_self, h, add_comm]; rfl
theorem wt_one {x : E} {Θ : Turn} {Y : E → ℝ} {y κ : ℝ} (hY : ∀ z, 0 ≤ Y z) (h : Lifts Θ y (Y x) κ) (w : (E → Bool) → ℂ) :
    wt Y (turns {x} Θ *ᵥ w) ≤ κ * wt (Function.update Y x y) w := by
  have split (Z : E → ℝ) (hZ : ∀ z, z ≠ x → Z z = Y z) (b : E → Bool) (c : Bool) :
      (∏ z, if Function.update b x c z then Z z else 1) =
        (if c then Z x else 1) * ∏ z ∈ univ.erase x, if b z then Y z else 1 := by
    rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
    congr 1
    refine prod_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hz), hZ z (ne_of_mem_erase hz)]
  refine le_of_mul_le_mul_left ?_ two_pos
  unfold wt
  rw [mul_left_comm, ← sum_pairs x, ← sum_pairs x, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have pos : 0 ≤ ∏ z ∈ univ.erase x, if b z then Y z else 1 := prod_nonneg fun z _ => by
    split
    · exact hY z
    · exact zero_le_one
  have := mul_le_mul_of_nonneg_left (h fun c => w (Function.update b x c)) pos
  simp only [split Y fun _ _ => rfl, split (Function.update Y x y) fun _ hz => Function.update_of_ne hz _ _, turns_one,
    Function.update_idem, Function.update_self]
  simp only [Bool.false_eq_true, if_false, if_true]
  linarith
theorem wt_mono {Y Y' : E → ℝ} (h0 : ∀ x, 0 ≤ Y' x) (h : ∀ x, Y' x ≤ Y x) (u : (E → Bool) → ℂ) : wt Y' u ≤ wt Y u :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun x _ => by
    split
    · exact h0 x
    · exact zero_le_one) fun x _ => by
    split
    · exact h x
    · exact le_rfl) (sq_nonneg _)
theorem weighted : Weighted := by
  intro E _ T Θ Y Y' κ u hκ h0 hT hN
  induction T using Finset.induction_on generalizing Y' with
  | empty =>
    have : turns (∅ : Finset E) Θ *ᵥ u = u := by simpa [turns] using tens_one u
    rw [this, card_empty, pow_zero, one_mul]
    exact wt_mono (fun x => (h0 x).2) (fun x => hN x (notMem_empty x)) u
  | insert x T hx ih =>
    have e : turns (insert x T) Θ = turns {x} Θ * turns T Θ := by
      unfold turns
      rw [tens_mul]
      congr 1
      funext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]
    rw [e, ← mulVec_mulVec, card_insert_of_notMem hx, pow_succ', mul_assoc]
    refine (wt_one (fun z => (h0 z).2) (hT x (mem_insert_self x T)) _).trans (mul_le_mul_of_nonneg_left (ih _ ?_ ?_ ?_) hκ)
    · intro z
      by_cases hz : z = x
      · subst hz; simpa using (h0 z).1
      · simpa [hz] using h0 z
    · intro z hz
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hx)]
      exact hT z (mem_insert_of_mem hz)
    · intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]; exact hN z (by simp [hz, hzx])
end Rime.Lemmas.OneRound.Mark

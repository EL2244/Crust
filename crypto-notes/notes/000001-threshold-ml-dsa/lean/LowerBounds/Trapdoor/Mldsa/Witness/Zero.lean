import LowerBounds.Trapdoor.Mldsa.Main
import Common.Tools.Mean
/-! # The signer can meet the premise on giving up

Under the zero matrix an attempt passes whenever its nonce keeps away from the edge of its range, for every hash
function, key and message. So 1,024 attempts all fail with chance at most `2^-60`. Such keys are not secure. The
witnesses use them only to show that the premises can hold together at the sizes of ML-DSA-65. -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa.Witness
open Classical Function Common
open scoped ENNReal

theorem firstSome_none {α : Type} (p : Prog Empty (fun _ => Unit) (Option α)) :
    ∀ n : ℕ, distr (firstSome p n) none ≤ distr p none ^ n
  | 0 => (PMF.coe_le_one _ _).trans (pow_zero _).ge
  | n + 1 => by
    have : firstSome p (n + 1) = p.bind fun o => o.elim (firstSome p n) fun b => .ret (some b) := rfl
    have ih := firstSome_none p n
    rw [this, distr_bind, bind_apply_ex, pow_succ]
    generalize distr p none ^ n = d at ih ⊢
    rw [apply_eq_ex (distr p), ← ex_mul_left]
    refine ex_mono _ fun o => ?_
    cases o with
    | none => rw [if_pos rfl, mul_one]; exact ih
    | some b => simp [distr_ret, PMF.pure_apply]

theorem passes (H : Bytes → Out) {s : Pair} (hs : s ∈ Stock.key.support) (μ : Bytes) {y : Vec 5 ℤ} (hy : size y ≤ 523895) :
    outcome H 0 s μ (modq y) ≠ none := by
  obtain ⟨h1, h2⟩ := Stock.key_short hs
  have w : Mat.app 0 (modq y) = 0 := by funext i; simp [Mat.app, ringMul]
  unfold outcome
  dsimp only
  rw [w]
  generalize H (take 48 (H (μ ++ w1Encode (highBits 0)))) = o
  have a1 := size_scale_challenge o ((size_centred_modq _).trans h1)
  have a2 := size_scale_challenge o ((size_centred_modq _).trans h2)
  have a3 := size_challenge_low o (image 0 s)
  have a4 := size_add (modq y) (scale (sampleInBall o) (modq s.1))
  have a5 := size_centred_modq y
  generalize scale (sampleInBall o) (modq s.2) = r at a2 ⊢
  generalize scale (sampleInBall o) (modq (low (image 0 s))) = t at a3 ⊢
  have l0 : lowBits 0 = 0 := by funext i; simp [lowBits_form, decompose_form, modpm, q]
  have b1 : size (lowBits (0 - r)) ≤ 196 := by
    rw [sub_eq_add_neg, lowBits_stable (by rw [l0, size_zero, size_neg]; omega), l0, zero_add, size_neg]; omega
  have b2 : makeHint (-t) (0 - r + t) = fun _ => false := by
    funext i
    simp only [makeHint_form, add_neg_cancel_right, highBits_stable (w := 0 - r) (s := t) (by omega), ne_eq, not_true, decide_false]
  rw [if_pos (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by rw [b2]; simp [weight]))))]
  exact Option.some_ne_none _

theorem edge_le : (ex (boxInt 5 (-524287) 1048575) fun y => ind (¬ size y ≤ 523895)) ≤ 24 / 25 := by
  have b : boxInt 5 (-524287) 1048575 = (unif (Vec 5 (Fin (1048575 + 1)))).map fun v i => (-524287 : ℤ) + (v i).val := rfl
  let bad : Set (Fin (1048575 + 1)) := {v | v.val < 392 ∨ 1048183 ≤ v.val}
  have c : bad.encard ≤ (785 : ℕ) := by
    let f : Fin 785 → Fin (1048575 + 1) := fun j => if j.val < 392 then ⟨j.val, by omega⟩ else ⟨j.val + 1047791, by omega⟩
    have : bad ⊆ f '' Set.univ := fun v hv => by
      have := v.isLt
      rcases hv with h | h
      · exact ⟨⟨v.val, by omega⟩, trivial, by simp [f, h]⟩
      · exact ⟨⟨v.val - 1047791, by omega⟩, trivial, by
          simp only [f]; rw [if_neg (by omega)]; exact Fin.ext (by simp only; omega)⟩
    refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have one := mean_unif_set bad 785 c
  rw [b, ex_map, unif_pi]
  calc _ ≤ ex (each (5 * 256) fun _ => unif (Fin (1048575 + 1))) fun v => ∑ i, ind (v i ∈ bad) := ex_mono _ fun v => by
        refine le_trans (ind_mono fun h => ?_) (ind_exists_mem_le Finset.univ fun i => v i ∈ bad)
        by_contra n
        refine h (size_le_iff.2 fun i => ?_)
        have : ¬ ((v i).val < 392 ∨ 1048183 ≤ (v i).val) := fun e => n ⟨i, Finset.mem_univ i, e⟩
        omega
    _ = ∑ i : Fin (5 * 256), ex (unif (Fin (1048575 + 1))) fun v => ind (v ∈ bad) := by
        rw [ex_sum]; exact Finset.sum_congr rfl fun i _ => ex_each_at _ _ i fun v => ind (v ∈ bad)
    _ ≤ ∑ _i : Fin (5 * 256), ((785 : ℕ) : ℝ≥0∞) / (1048576 : ℕ) :=
        Finset.sum_le_sum fun _ _ => one.trans (by rw [Fintype.card_fin])
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
          ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
        simp; norm_num

/-- **Witness.** Under the zero matrix a call gives up with chance at most `(24/25)^L`, for every hash function. -/
theorem givesUp (H : Bytes → Out) (L : ℕ) : GivesUp H (fun _ => 0) L ((24 / 25) ^ L) := fun rho s hs m => by
  have : distr ((mldsa H (fun _ => 0) true L).sign ((rho, 0), s) m) none ≤ (24 / 25) ^ L := by
    rw [sign_eq]
    refine (firstSome_none _ L).trans (pow_le_pow_left' (le_trans ?_ edge_le) L)
    rw [distr_draw, bind_apply_ex]
    refine ex_mono _ fun y => ?_
    by_cases h : size y ≤ 523895
    · rw [distr_ret, PMF.pure_apply, if_neg (passes H hs _ h).symm]; exact zero_le
    · exact (PMF.coe_le_one _ _).trans (ind_pos h).ge
  simpa using ENNReal.toReal_mono (by finiteness) this
theorem givesUp_1024 (H : Bytes → Out) : GivesUp H (fun _ => 0) 1024 (1 / 2 ^ 60) := fun rho s hs m => by
  refine (givesUp H 1024 rho s hs m).trans ?_
  calc ((24 : ℝ) / 25) ^ 1024 ≤ (24 / 25) ^ (17 * 60) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (1 / 2) ^ 60 := by rw [pow_mul]; gcongr; norm_num
    _ = _ := by norm_num

end LowerBounds.Trapdoor.Mldsa.Witness

import Common.LowBits.Proof.AttemptLaw
import Common.LowBits.Proof.Prog
import Common.Regularity.Main
import Common.Tools.Encoding
/-! # The commitment of an attempt seldom meets a given small set -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal

theorem cell_span (a : ZMod 16) : ∃ S : Finset Fq, (∀ w, hi w = a → w ∈ S) ∧ (#S : ℝ) ≤ 1 / 2 * Fintype.card Fq := by
  have hl := least_cases a
  refine ⟨_, fun w => (cell_iff a w).1, ?_⟩
  rw [card_span _ (by unfold q; omega), ZMod.card]
  refine ((Nat.cast_le (α := ℝ)).2 (show (261889 - least a).toNat ≤ 523777 by omega)).trans ?_
  norm_num [q]

theorem expect_ind_eq {ι F κ : Type} [Fintype ι] [DecidableEq ι] [Fintype F] [Nonempty F] (cell : F → κ) (a : ι → κ)
    {r : ℝ} (h : ∀ b, ∃ S : Finset F, (∀ w, cell w = b → w ∈ S) ∧ (#S : ℝ) ≤ r * Fintype.card F) :
    𝔼 w : ι → F, ind ((fun k => cell (w k)) = a) ≤ r ^ Fintype.card ι := by
  choose S mem small using h
  have pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (g := fun w => if w ∈ Fintype.piFinset fun k => S (a k) then 1 else 0) fun w _ => ?_) ?_
  · unfold ind
    split_ifs with c d d
    exacts [le_rfl, absurd (Fintype.mem_piFinset.2 fun k => mem _ _ (congrFun c k)) d, zero_le_one, le_rfl]
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_pow,
      ← mul_pow, ← card_univ (α := ι), ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun k _ => small _

theorem cells_hit (A : Mat) (B : Finset (Vec 6 (ZMod 16))) :
    𝔼 y ∈ nonce, ind (highBits (A.app y) ∈ B) ≤ #B / 2 ^ 400 + fine A / 2 := by
  have ne : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have key := Main.pieces _ _ _ A _ hi (fun _ _ => zMark 0) (fun _ _ => lowMark 0 0) psiY psiF (fun x => ind (x.1 ∈ B)) ne
    (fun a k => z_envelope Main.envY small_zero)
    (fun a k => low_envelope Main.envF (mem_cell hi (a k)) small_zero ⟨0, by simp, by norm_num⟩) fun _ => ind_range _
  have one (a : Vec 6 (ZMod 16)) : 𝔼 w : Vec 6 Fq, ind ((fun k => hi (w k)) = a) ≤ 1 / 2 ^ 400 := by
    refine (expect_ind_eq hi a cell_span).trans ?_
    rw [Fintype.card_fin, ← one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have ideal : 𝔼 w : Vec 6 Fq, ind ((fun k => hi (w k)) ∈ B) ≤ #B / 2 ^ 400 := by
    refine le_trans (expect_le_expect (g := fun w => ∑ a ∈ B, ind ((fun k => hi (w k)) = a)) fun w _ => ?_) ?_
    · by_cases c : (fun k => hi (w k)) ∈ B
      · exact (ind_mono fun _ => rfl).trans (single_le_sum (f := fun a => ind ((fun k => hi (w k)) = a))
          (fun _ _ => (ind_range _).1) c)
      · rw [ind, if_neg c]
        exact sum_nonneg fun _ _ => (ind_range _).1
    · rw [expect_sum_comm]
      refine (sum_le_sum fun a _ => one a).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, mul_one_div]
  have h := (abs_le.1 key).2
  simp only [view] at h
  rw [expect_const (Fintype.piFinset_nonempty.2 fun _ => ne), show bound psiY psiF A = fine A from rfl] at h
  have e : 𝔼 y ∈ nonce, ind (highBits (A.app y) ∈ B) =
    𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576, ind ((fun k => hi (A.app y k)) ∈ B) := rfl
  linarith

/-- A chance over the signer's nonce is a mean over its range. -/
theorem chance_nonce (E : Vec 5 Fq → Prop) :
    chance (boxInt 5 (-524287) 1048575) (fun y => E (modq y)) = 𝔼 y ∈ nonce, ind (E y) := by
  have e : boxInt 5 (-524287) 1048575 =
      (unif (Vec 5 (Fin (1048575 + 1)))).map fun v i => (-524287 : ℤ) + (v i).val := rfl
  rw [e, chance_map, chance_unif]
  refine expect_pi (φ := fun j : Fin (1048575 + 1) => ((-524287 + j.val : ℤ) : Fq)) (fun i j h => ?_) (fun x => ?_)
    fun y => ind (E y)
  · exact Fin.ext (span_injOn (-524287) (n := 1048576) (by norm_num [q]) (mem_range.2 i.2) (mem_range.2 j.2) h)
  · simp only [span, mem_image, mem_range]
    exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j, j.2, e⟩⟩

theorem commitment_hit (A : Mat) (mu : Bytes) (D : Finset Bytes) :
    chance (boxInt 5 (-524287) 1048575) (fun y => mu ++ w1Encode (highBits (A.app (modq y))) ∈ D) ≤
      #D / 2 ^ 400 + fine A / 2 := by
  have inj : Function.Injective fun a => mu ++ w1Encode a := fun a b h => w1Encode_injective (List.append_cancel_left h)
  have := cells_hit A (D.preimage _ inj.injOn)
  rw [← chance_nonce fun y => highBits (A.app y) ∈ D.preimage _ inj.injOn] at this
  simp only [mem_preimage] at this
  refine this.trans ?_
  gcongr
  exact card_le_card_of_injOn _ (fun a ha => mem_preimage.1 ha) inj.injOn
end Common.LowBits

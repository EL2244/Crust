import Common.Tools.Norm
import Common.Tools.Ring
import LowerBounds.Nonce.Grid.Proof.Rate
/-! # The challenges of ML-DSA-65 -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Nonce.Grid
open Common Common.Negacyclic Classical Finset Function
open scoped ENNReal

theorem trit {c : Fin 256 → ℤ} (hc : c ∈ Ball) (k) : c k = -1 ∨ c k = 0 ∨ c k = 1 := by
  simpa using Fintype.mem_piFinset.1 (mem_filter.1 hc).1 k

theorem odd_sum {c : Fin 256 → ℤ} (hc : c ∈ Ball) : Odd (∑ k, c k) := by
  have : ((∑ k, c k : ℤ) : ZMod 2) = (#{k | c k ≠ 0} : ℕ) := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun k _ => by rcases trit hc k with e | e | e <;> simp [e] <;> rfl
  rw [(mem_filter.1 hc).2] at this
  exact ZMod.intCast_eq_one_iff_odd.1 this

/-- Modulo a power of two, a challenge is 1 plus a nilpotent element. -/
theorem isUnit_challenge {c : Fin 256 → ℤ} (hc : c ∈ Ball) (e : ℕ) :
    IsUnit (ev fun k => (c k : ZMod (2 ^ e))) := by
  have two : (2 : Rg (ZMod (2 ^ e))) ∈ nilradical _ := ⟨e, by
    have := congrArg (AdjoinRoot.of _ : _ →+* Rg (ZMod (2 ^ e))) (ZMod.natCast_self (2 ^ e))
    rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this⟩
  have root : (ρ - 1 : Rg (ZMod (2 ^ e))) ∈ nilradical _ := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_two (ρ : Rg (ZMod (2 ^ e))) (-1) 8
    refine Ideal.mem_radical_of_pow_mem (m := 2 ^ 8) ?_
    rw [sub_eq_add_neg, hr, show 2 ^ 8 = 256 from rfl, ρ_pow, Even.neg_one_pow (by decide), neg_add_cancel, zero_add]
    simp only [mul_assoc]
    exact Ideal.mul_mem_right _ _ two
  obtain ⟨t, ht⟩ := odd_sum hc
  have : ev (fun k => (c k : ZMod (2 ^ e))) = 1 + (2 * (t : Rg (ZMod (2 ^ e))) + ∑ k, (c k : Rg _) * (ρ ^ (k : ℕ) - 1)) := by
    have := congrArg (Int.cast : ℤ → Rg (ZMod (2 ^ e))) ht
    push_cast at this
    simp only [ev, map_intCast, mul_sub, sum_sub_distrib, mul_one, this]; ring
  rw [this]
  refine IsNilpotent.isUnit_one_add (mem_nilradical.1 (add_mem (Ideal.mul_mem_right _ _ two)
    (sum_mem fun k _ => Ideal.mul_mem_left _ _ ?_)))
  exact Ideal.mem_of_dvd _ (by simpa using sub_dvd_pow_sub_pow (ρ : Rg (ZMod (2 ^ e))) 1 k) root

theorem scale_surjective {c : Fin 256 → ℤ} (hc : c ∈ Ball) (e : ℕ) : Surjective (scale (S := ZMod (2 ^ e)) (n := 5) c) :=
  Finite.injective_iff_surjective.1 fun v w h => ext_ev fun j =>
    (isUnit_challenge hc e).mul_left_cancel (by rw [← ev_scale, ← ev_scale, h])

theorem sum_reaches {ι : Type} (A : Finset ι) (x : ℤ) (h : x.natAbs ≤ 4 * #A) :
    ∃ t : ι → ℤ, (∀ e, (t e).natAbs ≤ 4) ∧ ∑ e ∈ A, t e = x := by
  induction A using Finset.induction generalizing x with
  | empty => exact ⟨0, by simp, by simp at h; simp [h]⟩
  | insert a A ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨t, h1, h2⟩ := ih (x - max (-4) (min 4 x)) (by omega)
    refine ⟨update t a (max (-4) (min 4 x)), fun e => ?_, ?_⟩
    · by_cases c : e = a
      · rw [c, update_self]; omega
      · rw [update_of_ne c]; exact h1 e
    · rw [sum_insert ha, update_self, sum_congr rfl fun e he => update_of_ne (ne_of_mem_of_not_mem he ha) _ _, h2]; ring

theorem challengesFit : ChallengesFit := fun T M e _ c hc X hX => by
  constructor
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨v, rfl⟩ := scale_surjective hc e w
    have : v = ∑ i, (v i).val • (Pi.single i 1 : Vec 5 (ZMod (2 ^ e))) := by
      conv_lhs => rw [← univ_sum_single v]
      exact sum_congr rfl fun i _ => by rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [this, scale_sum]
    refine sum_mem fun i _ => ?_
    rw [show scale c ((v i).val • (Pi.single i 1 : Vec 5 (ZMod (2 ^ e)))) = (v i).val • scale c (Pi.single i 1) from
      map_nsmul (scaleLin _ 5 c) _ _]
    refine nsmul_mem (AddSubgroup.subset_closure ?_) _
    refine ⟨⟨Pi.single i 1, size_le_iff.2 fun k => ?_⟩, ⟨0, size_le_iff.2 fun _ => by simp⟩, funext fun k => ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> simp
    · rw [hX, hX, scale_zero, Pi.zero_apply, sub_zero, cast_scale]
      congr 1; funext l; simp [Pi.single_apply]
  · intro i x hx
    let a : Fin 256 → ℤ := fun l => if l ≤ i.modNat then c (i.modNat - l) else -c (i.modNat - l)
    have card : #{l | c (i.modNat - l) ≠ 0} = 49 := by
      rw [← (mem_filter.1 hc).2]
      exact card_equiv (Equiv.subLeft i.modNat) (by simp)
    obtain ⟨t, h1, h2⟩ := sum_reaches {l | c (i.modNat - l) ≠ 0} x (by omega)
    have sq : ∀ l, a l * a l = if c (i.modNat - l) ≠ 0 then 1 else 0 := fun l => by
      simp only [a]; rcases trit hc (i.modNat - l) with e | e | e <;> by_cases d : l ≤ i.modNat <;> simp [e, d]
    refine ⟨⟨fun l => a l.modNat * t l.modNat, size_le_iff.2 fun l => ?_⟩, ?_⟩
    · have := h1 l.modNat
      have : (a l.modNat).natAbs ≤ 1 := by
        simp only [a]; rcases trit hc (i.modNat - l.modNat) with e | e | e <;> simp [e] <;> split_ifs <;> simp
      rw [Int.natAbs_mul]; exact (Nat.mul_le_mul this ‹_›).trans (by norm_num)
    · rw [hX, ← h2, sum_filter]
      simp only [scale, ringMul, Int.cast_id, modNat_pair]
      exact sum_congr rfl fun l _ => by rw [← mul_assoc, sq]; split_ifs <;> simp

theorem rows : ∀ r ∈ ([(2, 11, 33), (3, 12, 33), (5, 13, 33), (9, 14, 33), (17, 15, 33), (67, 17, 33),
    (2, 9, 5), (3, 10, 5), (5, 11, 5), (9, 12, 5), (17, 13, 5), (67, 15, 5)] : List (ℕ × ℕ × ℕ)), 2 ≤ r.1 ∧ ∀ m < r.2.1,
      2 ^ m * 2 ^ (20 - m) = 2 ^ 20 ∧
      (2 ^ 20 - (r.1 - 1) * (2 ^ (20 - m) - 1) - 2 * 196) ^ (5 * 256) * 100 < r.2.2 * (2 ^ 20) ^ (5 * 256) := by
  decide +kernel

theorem within_all {Key : Type} {n T M u : ℕ} [NeZero M] [NeZero u] (X : Attempt Key n T M u) (hT : 2 ≤ T) (hG : X.Generates)
    (hE : X.Exact) {β : ℕ} (hS : X.Spans β) : X.Within (M * u) := ⟨0, fun j y k hp i => by
  have := in_strip X ⟨0, by omega⟩ hG hE hS hp i
  exact mem_Ico.2 (by omega)⟩

theorem mldsa65 : Mldsa65 := fun r hr m hm c hc X hX hE k => by
  obtain ⟨hT, h⟩ := rows r hr
  obtain ⟨e, h⟩ := h m hm
  obtain ⟨hG, hS⟩ := challengesFit _ _ _ c hc X hX
  refine (rateBound _ _ _ _ _ X 196 _ hT hG hE hS (within_all X hT hG hE hS) k).trans_lt ?_
  rw [e, min_eq_left (by omega)]
  generalize 2 ^ 20 - (r.1 - 1) * (2 ^ (20 - m) - 1) - 2 * 196 = a at h
  generalize 5 * 256 = N at h
  have p : 0 < 2 ^ 20 := by norm_num
  generalize 2 ^ 20 = W at h p
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl (by positivity)) (.inl (by simp)),
    mul_comm, ← mul_div_assoc, ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by simp)), mul_comm (_ ^ N)]
  exact_mod_cast (mul_comm _ 100 ▸ mul_comm r.2.2 _ ▸ h : 100 * a ^ N < W ^ N * r.2.2)

end LowerBounds.Nonce.Grid

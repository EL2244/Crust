import Mathlib
import KeyBinding
open Finset
namespace BroadcastKeyShift

/-- the bound δ_A of Theorem 1(b), for q = 2^κ -/
def deltaA (κ γ be nb n' : ℕ) : ℚ :=
  ∑ i ∈ range γ, (4 * be / 2 ^ i + 1) ^ (nb + n') * ((2 : ℚ) ^ i / 2 ^ κ) ^ nb

/-- a matrix modulo q, read as integers in [0, q) -/
def lift {nb n' q : ℕ} (A : Matrix (Fin nb) (Fin n') (ZMod q)) : Matrix (Fin nb) (Fin n') ℤ := A.map fun x => x.val

/-- If 2^(i+1) does not divide s j, a fraction at most 2^i / q of all rows have a given product with s. -/
lemma row_count {κ i n' : ℕ} (hi : i < κ) (s : Fin n' → ℤ) (j : Fin n') (hj : ¬ (2 : ℤ) ^ (i + 1) ∣ s j)
    (t : ZMod (2 ^ κ)) :
    #{a : Fin n' → ZMod (2 ^ κ) | ∑ k, a k * (s k : ZMod (2 ^ κ)) = t} * 2 ^ (κ - i) ≤ (2 ^ κ) ^ n' := by
  classical
  let φ : (Fin n' → ZMod (2 ^ κ)) →+ ZMod (2 ^ κ) :=
    { toFun := fun a => ∑ k, a k * (s k : ZMod (2 ^ κ)), map_zero' := by simp,
      map_add' := fun a b => by simp [add_mul, sum_add_distrib] }
  have hr : 2 ^ (κ - i) ≤ Nat.card φ.range := by
    have d : Nat.card φ.range ∣ 2 ^ κ := by simpa using AddSubgroup.card_addSubgroup_dvd_card φ.range
    obtain ⟨e, he, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
    have m : (s j : ZMod (2 ^ κ)) ∈ φ.range := ⟨Pi.single j 1, by simp [φ, Pi.single_apply]⟩
    have z : Nat.card φ.range • (⟨_, m⟩ : φ.range) = 0 := card_nsmul_eq_zero'
    have z' : ((2 ^ e * s j : ℤ) : ZMod (2 ^ κ)) = 0 := by
      have := congrArg Subtype.val z
      rw [hc] at this; simpa using this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z'
    rw [hc]; apply Nat.pow_le_pow_right two_pos
    by_contra c
    apply hj
    have : (2 : ℤ) ^ e * 2 ^ (i + 1) ∣ 2 ^ e * s j := by
      refine Dvd.dvd.trans ?_ (by exact_mod_cast z')
      rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    exact (mul_dvd_mul_iff_left (by positivity)).1 this
  have hk : Nat.card φ.ker * Nat.card φ.range = (2 ^ κ) ^ n' := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]; simp
  have hf : #{a | φ a = t} ≤ Nat.card φ.ker := by
    by_cases h : t ∈ Set.range φ
    · rw [AddMonoidHom.card_fiber_eq_of_mem_range φ h ⟨0, map_zero φ⟩, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp
    · rw [filter_eq_empty_iff.2 fun a _ c => h ⟨a, c⟩]; simp
  exact hk ▸ Nat.mul_le_mul hf hr

/-- multiples of 2^i in [-2 be, 2 be] -/
def box (be i : ℕ) : Finset ℤ := {v ∈ Icc (-(2 * be : ℤ)) (2 * be) | (2 : ℤ) ^ i ∣ v}

lemma box_card (be i : ℕ) : (#(box be i) : ℚ) ≤ 4 * be / 2 ^ i + 1 := by
  have p : (0 : ℤ) < 2 ^ i := by positivity
  have sub : box be i ⊆ (Icc (-((2 * be / 2 ^ i : ℕ) : ℤ)) (2 * be / 2 ^ i : ℕ)).image (2 ^ i * ·) := by
    intro v hv
    obtain ⟨hv, w, rfl⟩ := mem_filter.1 hv
    obtain ⟨h1, h2⟩ := mem_Icc.1 hv
    refine mem_image.2 ⟨w, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rw [neg_le]; push_cast; exact Int.le_ediv_of_mul_le p (by linarith)
    · push_cast; exact Int.le_ediv_of_mul_le p (by linarith)
  have c : #(box be i) ≤ 2 * (2 * be / 2 ^ i) + 1 := by
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [Int.card_Icc]; omega
  have d : ((2 * be / 2 ^ i : ℕ) : ℚ) ≤ 2 * be / 2 ^ i := by
    simpa using Nat.cast_div_le (α := ℚ) (m := 2 * be) (n := 2 ^ i)
  have c' : (#(box be i) : ℚ) ≤ 2 * ((2 * be / 2 ^ i : ℕ) : ℚ) + 1 := by exact_mod_cast c
  have e : (4 * be / 2 ^ i : ℚ) = 2 * (2 * be / 2 ^ i) := by ring
  linarith

open Classical in
/-- Theorem 1(b), the count: at most a fraction δ_A of all matrices have a bad pair. -/
theorem few_bad (κ γ be nb n' : ℕ) (hγ : 2 * be < 2 ^ γ) (hκ : γ ≤ κ) :
    (#{A : Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ)) | ¬ NoShort (lift A) (2 ^ κ) be} : ℚ)
      ≤ deltaA κ γ be nb n' * Fintype.card (Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ))) := by
  let S (i : ℕ) : Finset (Fin n' → ℤ) := {s ∈ Fintype.piFinset fun _ => box be i | ∃ j, ¬ (2 : ℤ) ^ (i + 1) ∣ s j}
  let F (i : ℕ) : Finset (Fin nb → ℤ) := Fintype.piFinset fun _ => box be i
  let H (s : Fin n' → ℤ) (f : Fin nb → ℤ) : Finset (Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ))) :=
    Fintype.piFinset fun r => {a : Fin n' → ZMod (2 ^ κ) | ∑ k, a k * (s k : ZMod (2 ^ κ)) = -(f r : ZMod (2 ^ κ))}
  have cover : ({A | ¬ NoShort (lift A) (2 ^ κ) be} : Finset (Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ)))) ⊆
      (range γ).biUnion fun i => (S i ×ˢ F i).biUnion fun z => H z.1 z.2 := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and, NoShort, not_forall] at hA
    obtain ⟨s, f, hs, hf, hd, hne⟩ := hA
    have top : ¬ ∀ j, (2 : ℤ) ^ γ ∣ s j := fun c => hne (funext fun j =>
      Int.eq_zero_of_abs_lt_dvd (c j) ((hs j).trans_lt (by exact_mod_cast hγ)))
    have ex : ∃ i, ¬ ∀ j, (2 : ℤ) ^ i ∣ s j := ⟨γ, top⟩
    have pos : Nat.find ex ≠ 0 := fun c => Nat.find_spec ex (by rw [c]; simp)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have le : Nat.find ex ≤ γ := Nat.find_min' ex top
    have all : ∀ j, (2 : ℤ) ^ i ∣ s j := not_not.1 (Nat.find_min ex (by omega))
    have no := Nat.find_spec ex
    rw [hi, not_forall] at no
    refine mem_biUnion.2 ⟨i, mem_range.2 (by omega), mem_biUnion.2 ⟨(s, f), mem_product.2 ⟨?_, ?_⟩, ?_⟩⟩
    · exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_Icc.2 (abs_le.1 (hs j)), all j⟩, no⟩
    · refine Fintype.mem_piFinset.2 fun r => mem_filter.2 ⟨mem_Icc.2 (abs_le.1 (hf r)), ?_⟩
      have a : (2 : ℤ) ^ i ∣ (lift A).mulVec s r := by
        unfold Matrix.mulVec dotProduct; exact dvd_sum fun k _ => (all k).mul_left _
      exact (dvd_add_right a).1 ((pow_dvd_pow _ (by omega)).trans (hd r))
    · refine Fintype.mem_piFinset.2 fun r => mem_filter.2 ⟨mem_univ _, ?_⟩
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ κ)).2 (by exact_mod_cast hd r)
      rw [eq_neg_iff_add_eq_zero]
      simpa [lift, Matrix.mulVec, dotProduct] using z
  have all : (Fintype.card (Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ))) : ℚ) = ((2 ^ κ) ^ n') ^ nb := by
    have : Fintype.card (Matrix (Fin nb) (Fin n') (ZMod (2 ^ κ))) = ((2 ^ κ) ^ n') ^ nb := by
      rw [← Nat.card_eq_fintype_card]
      show Nat.card (Fin nb → Fin n' → ZMod (2 ^ κ)) = _
      simp [Nat.card_fun]
    exact_mod_cast this
  refine (Nat.cast_le.2 ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [deltaA, sum_mul, Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  have hi : i < κ := by have := mem_range.1 hi; omega
  have one : ∀ z ∈ S i ×ˢ F i, (#(H z.1 z.2) : ℚ) ≤ ((2 : ℚ) ^ i / 2 ^ κ) ^ nb * ((2 ^ κ) ^ n') ^ nb := by
    intro z hz
    obtain ⟨j, hj⟩ := (mem_filter.1 (mem_product.1 hz).1).2
    have hc : #(H z.1 z.2) = _ := Fintype.card_piFinset _
    rw [hc, Nat.cast_prod, ← mul_pow]
    refine (prod_le_prod₀ (g := fun _ => (2 : ℚ) ^ i / 2 ^ κ * (2 ^ κ) ^ n') (fun _ _ => by positivity)
      fun r _ => ?_).trans (by simp)
    have := row_count hi z.1 j hj (-(z.2 r : ZMod (2 ^ κ)))
    have q : (2 : ℚ) ^ κ = 2 ^ i * 2 ^ (κ - i) := by rw [← pow_add]; congr 1; omega
    have t : ((_ : ℕ) : ℚ) ≤ _ := Nat.cast_le.2 this
    push_cast at t
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have key : ∀ x y w : ℚ, w = 2 ^ i * 2 ^ (κ - i) → x * 2 ^ (κ - i) ≤ y → x * w ≤ 2 ^ i * y := fun x y w hw h => by
      rw [hw, mul_left_comm]; gcongr
    exact key _ _ _ q t
  have cnt : (#(S i ×ˢ F i) : ℚ) ≤ (4 * be / 2 ^ i + 1) ^ (nb + n') := by
    have s1 : #(S i) ≤ #(box be i) ^ n' := (card_filter_le _ _).trans (by simp)
    have f1 : #(F i) = #(box be i) ^ nb := by simp [F]
    have : #(S i ×ˢ F i) ≤ #(box be i) ^ (nb + n') := by
      rw [card_product, f1, pow_add, mul_comm]; exact Nat.mul_le_mul_left _ s1
    refine (Nat.cast_le.2 this).trans ?_
    push_cast; exact pow_le_pow_left₀ (by positivity) (box_card be i) _
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  rw [Nat.cast_sum, all, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ one).trans ?_
  rw [nsmul_eq_mul]; gcongr
end BroadcastKeyShift
#print axioms BroadcastKeyShift.few_bad

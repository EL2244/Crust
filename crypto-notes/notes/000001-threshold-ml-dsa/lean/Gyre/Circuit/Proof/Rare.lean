import Gyre.Circuit.Proof.Run
/-! # Shares of finite sets, and a union bound on many bad entries -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {T D X ι : Type}

/-- The number of members of `I` that meet `P`. -/
def tally (I : Finset ι) (P : ι → Prop) : ℕ := #(I.filter P)
theorem tally_eq {I S : Finset ι} {P : ι → Prop} (h : ∀ x, x ∈ S ↔ x ∈ I ∧ P x) : tally I P = #S :=
  congrArg card (Finset.ext fun x => by rw [mem_filter, h])
theorem tally_mono {I : Finset ι} {P P' : ι → Prop} (h : ∀ x ∈ I, P x → P' x) : tally I P ≤ tally I P' :=
  card_le_card (monotone_filter_right _ h)
theorem tally_le {I S : Finset ι} {P : ι → Prop} (h : ∀ x ∈ I, P x → x ∈ S) : tally I P ≤ #S :=
  card_le_card fun x hx => h x (mem_filter.1 hx).1 (mem_filter.1 hx).2
theorem tally_or (I : Finset ι) (P P' : ι → Prop) : tally I (fun x => P x ∨ P' x) ≤ tally I P + tally I P' := by
  rw [tally_eq (S := I.filter P ∪ I.filter P') fun x => by simp only [mem_union, mem_filter, and_or_left]]
  exact card_union_le _ _
theorem tally_not (I : Finset ι) (P : ι → Prop) : tally I P + tally I (fun x => ¬ P x) = #I := by
  rw [tally_eq (P := fun x => ¬ P x) (S := I.filter fun x => ¬ P x) fun x => mem_filter]
  exact card_filter_add_card_filter_not P

variable [Fintype T] [Fintype D] [Fintype X] [Fintype ι]
/-- The share of the values that meet `P`. -/
def share (P : T → Prop) : ℝ := tally univ P / Fintype.card T
theorem share_eq {P : T → Prop} (S : Finset T) (h : ∀ x, x ∈ S ↔ P x) : share P = #S / Fintype.card T := by
  rw [share, tally_eq (S := S) fun x => by simp [h]]
theorem share_nonneg (P : T → Prop) : 0 ≤ share P := by unfold share; positivity
theorem share_mono {P P' : T → Prop} (h : ∀ x, P x → P' x) : share P ≤ share P' := by
  unfold share
  gcongr
  exact tally_mono fun x _ => h x
theorem share_or (P P' : T → Prop) : share (fun x => P x ∨ P' x) ≤ share P + share P' := by
  unfold share
  rw [← add_div]
  gcongr
  exact_mod_cast tally_or _ _ _
theorem share_equiv (e : T ≃ D) (P : D → Prop) : share (fun x => P (e x)) = share P := by
  rw [share_eq ((univ.filter P).map e.symm.toEmbedding) fun x => by simp, card_map, Fintype.card_congr e]; rfl
theorem share_fst [Nonempty D] (P : T → Prop) : share (fun x : T × D => P x.1) = share P := by
  have : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [share_eq (univ.filter P ×ˢ univ) fun x => by simp, card_product, card_univ, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_right _ _ this]; rfl
theorem share_snd [Nonempty T] (P : D → Prop) : share (fun x : T × D => P x.2) = share P :=
  (share_equiv (Equiv.prodComm D T) fun x : T × D => P x.2).symm.trans (share_fst P)
theorem measure_le [Nonempty T] {P : T → Prop} {k : ℕ} (h : share P ≤ 1 / 2 ^ k) :
    (unif T).toOuterMeasure {x | P x} ≤ 1 / 2 ^ k := by
  have h0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have e : (unif T).toOuterMeasure {x | P x} = .ofReal (share P) := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, share, ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, Fintype.card_ofFinset]
    rfl
  rw [e]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- Among uniform entries, `k` or more bad ones inside `I` are as rare as the union bound says. -/
theorem share_many [DecidableEq ι] [Nonempty X] (bad : X → Prop) (I : Finset ι) (k : ℕ) :
    share (fun ω : ι → X => k ≤ tally I fun i => bad (ω i)) ≤ (#I).choose k * share bad ^ k := by
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  let S (K : Finset ι) : Finset (ι → X) := Fintype.piFinset fun i => if i ∈ K then univ.filter bad else univ
  have hsub : tally univ (fun ω : ι → X => k ≤ tally I fun i => bad (ω i)) ≤ #((powersetCard k I).biUnion S) := by
    refine tally_le fun ω _ hω => ?_
    obtain ⟨K, hK, hk⟩ := exists_subset_card_eq hω
    refine mem_biUnion.2 ⟨K, mem_powersetCard.2 ⟨hK.trans (filter_subset _ _), hk⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with hi
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (hK hi)).2⟩
    · exact mem_univ _
  have hS (K : Finset ι) (hK : K ∈ powersetCard k I) : (#(S K) : ℝ) = share bad ^ k * Fintype.card (ι → X) := by
    have hk := (mem_powersetCard.1 hK).2
    have hle : k ≤ Fintype.card ι := hk ▸ card_le_univ K
    rw [Fintype.card_piFinset]
    simp only [apply_ite card, card_univ]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
      card_univ_sdiff, hk, Fintype.card_fun, share, tally, div_pow]
    push_cast
    rw [pow_sub₀ _ hc.ne' hle]
    field_simp
  have h1 : (tally univ (fun ω : ι → X => k ≤ tally I fun i => bad (ω i)) : ℝ) ≤ ∑ K ∈ powersetCard k I, (#(S K) : ℝ) := by
    exact_mod_cast hsub.trans card_biUnion_le
  rw [sum_congr rfl hS, sum_const, card_powersetCard, nsmul_eq_mul] at h1
  have hN : (0 : ℝ) < Fintype.card (ι → X) := by exact_mod_cast Fintype.card_pos
  rw [share, div_le_iff₀ hN, mul_assoc]
  exact h1
/-- The same for `n` consecutive entries of a vector. -/
theorem share_run [Nonempty X] [Zero X] (bad : X → Prop) {N off n : ℕ} (hN : off + n ≤ N) (k : ℕ) :
    share (fun τ : Fin N → X => k ≤ tally (range n) fun i => bad (nth τ (off + i))) ≤ n.choose k * share bad ^ k := by
  let I : Finset (Fin N) := univ.filter fun j => off ≤ j.val ∧ j.val < off + n
  have mem (j : Fin N) : j ∈ I ↔ off ≤ j.val ∧ j.val < off + n := by simp [I]
  have hI : #I ≤ n := by
    rw [← card_range n]
    refine card_le_card_of_injOn (fun j => j.val - off) (fun j hj => ?_) fun j hj j' hj' e => Fin.ext ?_
    · have := (mem j).1 hj
      exact mem_coe.2 (mem_range.2 (show j.val - off < n by omega))
    · have := (mem j).1 hj; have := (mem j').1 hj'
      have e : j.val - off = j'.val - off := e
      omega
  have hτ (τ : Fin N → X) : tally (range n) (fun i => bad (nth τ (off + i))) ≤ tally I fun j => bad (τ j) := by
    refine card_le_card_of_surjOn (fun j => j.val - off) fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
    have := mem_range.1 h1
    have hlt : off + i < N := by omega
    rw [nth_lt τ hlt] at h2
    exact ⟨⟨off + i, hlt⟩, mem_coe.2 (mem_filter.2 ⟨(mem _).2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left this _⟩, h2⟩),
      Nat.add_sub_cancel_left ..⟩
  refine ((share_mono fun τ h => h.trans (hτ τ)).trans (share_many bad I k)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hI) (pow_nonneg (share_nonneg bad) k)
/-- Too few places pass only if many fail. -/
theorem places_none {n m : ℕ} {P : ℕ → Prop} (hm : m ≤ n) (h : places n m P = none) :
    n - m + 1 ≤ tally (range n) fun i => ¬ P i := by
  have e : ((List.range n).filter fun i => decide (P i)).length = tally (range n) P := rfl
  have h' : ¬ m ≤ ((List.range n).filter fun i => decide (P i)).length := fun hle => by
    rw [places, if_pos hle] at h; cases h
  have := tally_not (range n) P
  rw [card_range] at this
  omega
theorem share_zero : share (fun x : Fq => x = 0) = 1 / q := by
  rw [share_eq {0} fun x => mem_singleton, card_singleton, ZMod.card, Nat.cast_one]
/-- Too few entries other than 0 among `n` uniform ones. -/
theorem zeros_rare {N off n m : ℕ} (hN : off + n ≤ N) (hm : m ≤ n) {P : Fq → Prop} (hP : ∀ x, x ≠ 0 → P x) :
    share (fun τ : Fin N → Fq => places n m (fun i => P (nth τ (off + i))) = none) ≤
      n.choose (n - m + 1) * (1 / q) ^ (n - m + 1) := by
  rw [← share_zero]
  refine (share_mono fun τ h => ?_).trans (share_run (· = 0) hN _)
  exact (places_none hm h).trans (tally_mono fun i _ hi => not_not.1 fun h0 => hi (hP _ h0))
end Gyre.Circuit

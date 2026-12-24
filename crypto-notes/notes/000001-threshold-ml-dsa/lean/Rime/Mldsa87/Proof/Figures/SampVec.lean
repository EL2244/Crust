import Rime.Mldsa87.Proof.Figures.SampCount
import Rime.Proof.Lemmas.Sampler.JointVec

open scoped BigOperators
open Finset

namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler Rime.Mldsa87.Samp.Pool

def TieBound (b1 b2 : Blk) : Prop :=
  (((Finset.univ : Finset (Fin (strBits b1 b2) → Bool)).filter fun ω =>
      4 ≤ ties (extB ω) b1 b2).card : ℝ) / 2 ^ strBits b1 b2 ≤ (Nat.choose 60 4 : ℝ) / 2 ^ 144

def VecLe (b1 b2 : Blk) : Prop :=
  (∀ x : List ℤ,
    ((((Finset.univ : Finset (Fin 64 → Fin (strBits b1 b2) → Bool)).filter fun ω =>
        sampleVec (strs ω) b1 b2 = (x, false)).card : ℝ) / 2 ^ (64 * strBits b1 b2))
      ≤ ∏ k ∈ Finset.range 3840, PV (if k / 256 < 7 then b1 else b2) (x.getD k 0)) ∧
  ((((Finset.univ : Finset (Fin 64 → Fin (strBits b1 b2) → Bool)).filter fun ω =>
        (sampleVec (strs ω) b1 b2).2 = true).card : ℝ) / 2 ^ (64 * strBits b1 b2))
      ≤ 64 * (Nat.choose 60 4 : ℝ) / 2 ^ 144

variable (b1 b2 : Blk)

set_option maxRecDepth 40000 in
theorem tie_own (g : Fin 60) :
    (univ.filter fun a : Own b1 b2 g => tieF b1 b2 g a = true).card * 2 ^ 36 ≤ Fintype.card (Own b1 b2 g) := by
  let f : Own b1 b2 g → (Fin 8 → Bool) × Bool × (Fin (Bg b1 b2 g).m.sum → Bool) := fun a => (a.1, a.2.1, a.2.2.2)
  have hinj : Set.InjOn f (univ.filter fun a : Own b1 b2 g => tieF b1 b2 g a = true) := by
    rintro ⟨ib, s, hb, lb⟩ ha ⟨ib', s', hb', lb'⟩ ha' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, tieF, decide_eq_true_eq] at ha ha'
    have : numL 36 (extB hb) = numL 36 (extB hb') := by exact_mod_cast ha.trans ha'.symm
    rw [numL_extB_inj 36 this]
  have hle := Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ (f a)) hinj
  rw [Finset.card_univ] at hle
  rw [card_own]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  calc (univ.filter fun a : Own b1 b2 g => tieF b1 b2 g a = true).card * 2 ^ 36
      ≤ 2 ^ 8 * (2 * 2 ^ (Bg b1 b2 g).m.sum) * 2 ^ 36 := Nat.mul_le_mul_right _ hle
    _ = 2 ^ (45 + (Bg b1 b2 g).m.sum) := by rw [show 45 = 8 + 1 + 36 by rfl]; ring

set_option maxRecDepth 40000 in
theorem tie_set (S : Finset (Fin 60)) :
    (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => S ⊆ tset b1 b2 a).card * 2 ^ (36 * S.card) ≤
      Fintype.card (∀ g : Fin 60, Own b1 b2 g) := by
  classical
  let F : ∀ g : Fin 60, Finset (Own b1 b2 g) := fun g =>
    if g ∈ S then univ.filter fun a => tieF b1 b2 g a = true else univ
  have hset : (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => S ⊆ tset b1 b2 a) = Fintype.piFinset F := by
    ext a
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h g
      by_cases hg : g ∈ S
      · have := h.2 hg
        simp only [F, if_pos hg]
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 this).2⟩
      · simp only [F, if_neg hg]; exact mem_univ _
    · intro h
      refine ⟨mem_univ _, fun g hg => ?_⟩
      have := h g
      simp only [F, if_pos hg] at this
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 this).2⟩
  rw [hset, Fintype.card_piFinset, Fintype.card_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun g => g ∈ S),
    ← Finset.prod_filter_mul_prod_filter_not (s := univ) (f := fun g => Fintype.card (Own b1 b2 g)) (fun g => g ∈ S)]
  have hS : (univ.filter fun g => g ∈ S) = S := by ext g; simp
  rw [hS]
  have h1 : (∏ g ∈ S, (F g).card) * 2 ^ (36 * S.card) ≤ ∏ g ∈ S, Fintype.card (Own b1 b2 g) := by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun g hg => ?_
    simp only [F, if_pos hg]
    exact tie_own b1 b2 g
  have h2 : ∏ g ∈ univ.filter (fun g => g ∉ S), (F g).card =
      ∏ g ∈ univ.filter (fun g => g ∉ S), Fintype.card (Own b1 b2 g) := by
    refine Finset.prod_congr rfl fun g hg => ?_
    simp only [F, if_neg (mem_filter.1 hg).2, card_univ]
  rw [h2]
  calc (∏ g ∈ S, (F g).card) * (∏ g ∈ univ.filter (fun g => g ∉ S), Fintype.card (Own b1 b2 g)) * 2 ^ (36 * S.card)
      = ((∏ g ∈ S, (F g).card) * 2 ^ (36 * S.card)) *
          (∏ g ∈ univ.filter (fun g => g ∉ S), Fintype.card (Own b1 b2 g)) := by ring
    _ ≤ (∏ g ∈ S, Fintype.card (Own b1 b2 g)) *
          (∏ g ∈ univ.filter (fun g => g ∉ S), Fintype.card (Own b1 b2 g)) := Nat.mul_le_mul_right _ h1

set_option maxRecDepth 40000 in
theorem tie_bound : TieBound b1 b2 := by
  classical
  unfold TieBound
  have hsplit : (univ.filter fun ω : Fin (strBits b1 b2) → Bool => 4 ≤ ties (extB ω) b1 b2).card =
      (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => 4 ≤ (tset b1 b2 a).card).card * 2 ^ 357 := by
    have e1 : (univ.filter fun ω : Fin (strBits b1 b2) → Bool => 4 ≤ ties (extB ω) b1 b2).card =
        (univ.filter fun z : (∀ g : Fin 60, Own b1 b2 g) × (Fin 357 → Bool) => 4 ≤ (tset b1 b2 z.1).card).card := by
      apply Finset.card_equiv (splitEquiv b1 b2)
      intro ω
      simp only [mem_filter, mem_univ, true_and, splitEquiv, Equiv.ofBijective_apply, ties_split]
    rw [e1, ← sum_card_filter (fun a (_ : Fin 357 → Bool) => 4 ≤ (tset b1 b2 a).card)]
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [Finset.filter_true_of_mem (fun _ _ => h), card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, one_mul]
    · rw [Finset.filter_false_of_mem (fun _ _ => h), card_empty, zero_mul]
  have hcover : (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => 4 ≤ (tset b1 b2 a).card) ⊆
      (powersetCard 4 (univ : Finset (Fin 60))).biUnion fun S =>
        univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => S ⊆ tset b1 b2 a := by
    intro a ha
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (mem_filter.1 ha).2
    exact mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hcard⟩, mem_filter.2 ⟨mem_univ _, hS⟩⟩
  have hbig : (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => 4 ≤ (tset b1 b2 a).card).card * 2 ^ 144 ≤
      Nat.choose 60 4 * Fintype.card (∀ g : Fin 60, Own b1 b2 g) := by
    calc (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => 4 ≤ (tset b1 b2 a).card).card * 2 ^ 144
        ≤ (∑ S ∈ powersetCard 4 (univ : Finset (Fin 60)),
            (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => S ⊆ tset b1 b2 a).card) * 2 ^ 144 :=
          Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
      _ = ∑ S ∈ powersetCard 4 (univ : Finset (Fin 60)),
            (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => S ⊆ tset b1 b2 a).card * 2 ^ (36 * S.card) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(mem_powersetCard.1 hS).2]
      _ ≤ ∑ S ∈ powersetCard 4 (univ : Finset (Fin 60)), Fintype.card (∀ g : Fin 60, Own b1 b2 g) :=
          Finset.sum_le_sum fun S _ => tie_set b1 b2 S
      _ = Nat.choose 60 4 * Fintype.card (∀ g : Fin 60, Own b1 b2 g) := by
          rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsplit]
  rw [card_allOwn] at hbig
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  generalize (univ.filter fun a : ∀ g : Fin 60, Own b1 b2 g => 4 ≤ (tset b1 b2 a).card).card = q at hbig ⊢
  have key : q * 2 ^ 357 * 2 ^ 144 ≤ Nat.choose 60 4 * 2 ^ strBits b1 b2 := by
    calc q * 2 ^ 357 * 2 ^ 144 = (q * 2 ^ 144) * 2 ^ 357 := by ring
      _ ≤ (Nat.choose 60 4 * 2 ^ (2700 + 28 * b1.m.sum + 32 * b2.m.sum)) * 2 ^ 357 := Nat.mul_le_mul_right _ hbig
      _ = Nat.choose 60 4 * 2 ^ strBits b1 b2 := by
          rw [mul_assoc, ← pow_add, strBits]; congr 2; omega
  exact_mod_cast key

theorem getD_out (f : ℕ → ℤ) (k : ℕ) (hk : k < 3840) : ((List.range 3840).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

set_option maxRecDepth 40000 in
theorem vec_sub (x : List ℤ) :
    (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => sampleVec (strs ω) b1 b2 = (x, false)) ⊆
      Fintype.piFinset fun i : Fin 64 => univ.filter fun v : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 60, (value (extB v) b1 b2 g).1 = x.getD (kIdx i g) 0) ∧ ties (extB v) b1 b2 ≤ 3 := by
  intro ω hω
  have h := (mem_filter.1 hω).2
  simp only [sampleVec, Prod.mk.injEq] at h
  obtain ⟨hx, hv⟩ := h
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_filter]
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro g hg
    have hg44 := Finset.mem_range.1 hg
    have hk : kIdx i g < 3840 := by unfold kIdx; omega
    rw [← hx, getD_out _ _ hk]
    have e1 : kIdx i g % 256 % 64 = i := by unfold kIdx; omega
    have e2 : 4 * (kIdx i g / 256) + kIdx i g % 256 / 64 = g := by unfold kIdx; omega
    rw [e1, e2]
    simp only [strs, dif_pos i.isLt]
  · have := List.any_eq_false.1 hv i (List.mem_range.2 i.isLt)
    simp only [strs, dif_pos i.isLt, decide_eq_true_eq, Fin.eta] at this
    omega

set_option maxRecDepth 40000 in
theorem prod_reindex (x : List ℤ) :
    ∏ i : Fin 64, ∏ g ∈ Finset.range 60, PV (if g < 28 then b1 else b2) (x.getD (kIdx i g) 0) =
      ∏ k ∈ Finset.range 3840, PV (if k / 256 < 7 then b1 else b2) (x.getD k 0) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => ∏ g ∈ Finset.range 60, PV (if g < 28 then b1 else b2)
    (x.getD (kIdx i g) 0)) 64, ← Finset.prod_product']
  refine Finset.prod_nbij' (fun z => kIdx z.1 z.2) (fun k => (k % 256 % 64, 4 * (k / 256) + k % 256 / 64))
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_range] at hz
    simp only [Finset.mem_range, kIdx]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_range] at hz
    simp only [kIdx, Prod.ext_iff]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [kIdx]
    omega
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_range] at hz
    have : (kIdx z.1 z.2 / 256 < 7) = (z.2 < 28) := propext (by unfold kIdx; omega)
    simp only [this]

theorem card_one_coord (i : Fin 64) (P : (Fin (strBits b1 b2) → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => P (ω i)).card =
      (univ.filter P).card * (2 ^ strBits b1 b2) ^ 63 := by
  classical
  have hset : (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => P (ω i)) =
      Fintype.piFinset fun j => if j = i then univ.filter P else univ := by
    ext ω
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ j
      split_ifs with hj
      · subst hj; exact mem_filter.2 ⟨mem_univ _, h⟩
      · exact mem_univ _
    · intro h
      have := h i
      rw [if_pos rfl] at this
      exact ⟨mem_univ _, (mem_filter.1 this).2⟩
  rw [hset, Fintype.card_piFinset, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (by simpa using hj)]), Finset.prod_const,
    card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h63 : (univ \ {i} : Finset (Fin 64)).card = 63 := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [h63]

set_option maxRecDepth 40000 in
theorem vec_le : VecLe b1 b2 := by
  classical
  constructor
  · intro x
    let c : Fin 64 → ℕ := fun i => (univ.filter fun v : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 60, (value (extB v) b1 b2 g).1 = x.getD (kIdx i g) 0) ∧
          ties (extB v) b1 b2 ≤ 3).card
    let r : Fin 64 → ℝ := fun i =>
      ∏ g ∈ Finset.range 60, PV (if g < 28 then b1 else b2) (x.getD (kIdx i g) 0)
    have hc : (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool =>
        sampleVec (strs ω) b1 b2 = (x, false)).card ≤ ∏ i, c i := by
      have := card_le_card (vec_sub b1 b2 x)
      rwa [Fintype.card_piFinset] at this
    have hJ : ∀ i, (c i : ℝ) / 2 ^ strBits b1 b2 ≤ r i :=
      fun i => joint_le b1 b2 (fun g => x.getD (kIdx i g) 0)
    have hR : ∏ k ∈ Finset.range 3840, PV (if k / 256 < 7 then b1 else b2) (x.getD k 0) = ∏ i, r i :=
      (prod_reindex b1 b2 x).symm
    rw [hR]
    generalize (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool =>
        sampleVec (strs ω) b1 b2 = (x, false)).card = q at hc ⊢
    calc (q : ℝ) / 2 ^ (64 * strBits b1 b2)
        ≤ ((∏ i : Fin 64, c i : ℕ) : ℝ) / 2 ^ (64 * strBits b1 b2) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = ∏ i : Fin 64, ((c i : ℝ) / 2 ^ strBits b1 b2) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul,
            mul_comm (strBits b1 b2) 64, Nat.cast_prod]
      _ ≤ ∏ i : Fin 64, r i :=
          Finset.prod_le_prod₀ (fun i _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
            fun i _ => hJ i
  · have hsub : (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => (sampleVec (strs ω) b1 b2).2 = true) ⊆
        (univ : Finset (Fin 64)).biUnion fun i =>
          univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => 4 ≤ ties (extB (ω i)) b1 b2 := by
      intro ω hω
      have h := (mem_filter.1 hω).2
      simp only [sampleVec, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨i, hi, h4⟩ := h
      refine mem_biUnion.2 ⟨⟨i, hi⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      simpa [strs, hi] using h4
    have hc := (card_le_card hsub).trans card_biUnion_le
    rw [Finset.sum_congr rfl (fun i _ => card_one_coord b1 b2 i (fun v => 4 ≤ ties (extB v) b1 b2)),
      Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hc
    have htb := tie_bound b1 b2
    unfold TieBound at htb
    generalize (univ.filter fun v : Fin (strBits b1 b2) → Bool => 4 ≤ ties (extB v) b1 b2).card = t at hc htb
    generalize (univ.filter fun ω : Fin 64 → Fin (strBits b1 b2) → Bool => (sampleVec (strs ω) b1 b2).2 = true).card
      = q at hc ⊢
    have hN : (0 : ℝ) < 2 ^ strBits b1 b2 := by positivity
    calc (q : ℝ) / 2 ^ (64 * strBits b1 b2) ≤ ((64 * (t * (2 ^ strBits b1 b2) ^ 63) : ℕ) : ℝ) /
          2 ^ (64 * strBits b1 b2) := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = 64 * ((t : ℝ) / 2 ^ strBits b1 b2) := by
          rw [mul_comm 64 (strBits b1 b2), pow_mul]
          push_cast
          field_simp
      _ ≤ 64 * ((Nat.choose 60 4 : ℝ) / 2 ^ 144) := by gcongr
      _ = 64 * (Nat.choose 60 4 : ℝ) / 2 ^ 144 := by ring

theorem void_lt : 64 * (Nat.choose 60 4 : ℝ) / 2 ^ 144 < 1 / 2 ^ 119 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num [Nat.choose]

end Rime.Mldsa87.Samp

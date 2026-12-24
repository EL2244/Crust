import QuorumLock.Proof.Span.Codim
/-! # From a key in the span to a relation with small groups -/
open Finset
open scoped BigOperators

namespace QuorumLock

def beta {F : Type} [Field F] (D : ℕ) (y : F) : Fin D → F := fun i => y ^ (i : ℕ)

theorem beta_span {F : Type} [Field F] {α : Type} [DecidableEq α] (v : α → F) (R : Finset α)
    (hv : Set.InjOn v R) {D : ℕ} (hR : R.card = D) (u : Fin D → F) :
    ∃ μ : α → F, ∀ i : Fin D, ∑ a ∈ R, μ a * v a ^ (i : ℕ) = u i := by
  classical
  let b : R → (Fin D → F) := fun a => beta D (v a)
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have := Interp.vandermonde_indep (Z := R) (v := v) hv (D := D) hR.le (fun x => if h : x ∈ R then c ⟨x, h⟩ else 0)
      (fun i hi => by
        have h1 := congrFun hc ⟨i, hi⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, beta, Pi.zero_apply] at h1
        rw [← h1, ← Finset.sum_coe_sort R]
        exact Finset.sum_congr rfl fun x _ => by simp)
    have := this a a.2
    simpa using this
  have htop : Submodule.span F (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_coe, hR]
  have hu : u ∈ Submodule.span F (Set.range b) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
  refine ⟨fun x => if h : x ∈ R then c ⟨x, h⟩ else 0, fun i => ?_⟩
  rw [← hc, Finset.sum_apply, ← Finset.sum_coe_sort R]
  exact Finset.sum_congr rfl fun x _ => by simp [b, beta, mul_comm]

end QuorumLock

open Finset
open scoped BigOperators

namespace QuorumLock

theorem tensor_apply {F : Type} [Field F] {K D : ℕ} (η : Fin (K + 1) → F) (y : F) (k : Fin (K + 1)) (i : Fin D) :
    tensor (D := D) η y k i = η k * y ^ (i : ℕ) := rfl

theorem cut_group {F : Type} [Field F] {α : Type} [DecidableEq α] (v : α → F) (P : Finset α) (hv : Set.InjOn v P)
    (lam : α → F) (D : ℕ) :
    ∃ R ⊆ P, R.card ≤ D ∧ ∃ μ : α → F, (∀ i : Fin D, ∑ a ∈ R, μ a * v a ^ (i : ℕ) = ∑ a ∈ P, lam a * v a ^ (i : ℕ)) ∧
      (P.card ≤ D → R = P ∧ ∀ a ∈ R, μ a = lam a) := by
  by_cases hP : P.card ≤ D
  · exact ⟨P, subset_rfl, hP, lam, fun i => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · obtain ⟨R, hRP, hRc⟩ := Finset.exists_subset_card_eq (s := P) (n := D) (by omega)
    obtain ⟨μ, hμ⟩ := beta_span v R (hv.mono (by exact_mod_cast hRP)) hRc
      (fun i => ∑ a ∈ P, lam a * v a ^ (i : ℕ))
    exact ⟨R, hRP, hRc.le, μ, hμ, fun h => absurd h hP⟩

theorem reduce : Reduce := by
  intro F _ ι G _ _ _ _ x K D H vote hx h0 hD1 hev
  classical
  obtain ⟨t, ht, hspan⟩ := hev
  let fv : ι → (Fin (K + 1) → Fin D → F) := fun i =>
    match vote i with
    | some g => tensor (D := D) (mult (H g)) (x i)
    | none => 0
  have hsub : {v | ∃ i g, vote i = some g ∧ v = tensor (D := D) (mult (H g)) (x i)} ⊆ Set.range fv := by
    rintro v ⟨i, g, hi, rfl⟩; exact ⟨i, by simp [fv, hi]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (Submodule.span_mono hsub hspan)
  let gr : Option ι → G := fun a =>
    match a with
    | none => t
    | some i => (vote i).getD t
  let lam : Option ι → F := fun a =>
    match a with
    | none => 1
    | some i => if (vote i).isSome then -c i else 0
  have hinj := point_injOn x hx h0 (Set.univ : Set (Option ι))
  have hrel : ∀ (k : Fin (K + 1)) (i : Fin D), ∑ a : Option ι, lam a * mult (H (gr a)) k * point x a ^ (i : ℕ) = 0 := by
    intro k i
    have h1 := congrFun (congrFun hc k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_apply] at h1
    rw [Fintype.sum_option]
    have h2 : ∀ j, lam (some j) * mult (H (gr (some j))) k * point x (some j) ^ (i : ℕ) = -(c j * fv j k i) := by
      intro j
      cases hj : vote j with
      | none => simp [lam, fv, hj]
      | some g => simp [lam, gr, fv, hj, point, tensor_apply]; ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_neg_distrib, h1]
    simp [lam, gr, point]
  let Pts : G → Finset (Option ι) := fun g => univ.filter (fun a => gr a = g ∧ lam a ≠ 0)
  choose R hRP hRc μ hμ hμt using fun g => cut_group (point x) (Pts g) (hinj.mono (Set.subset_univ _)) lam D
  let μ' : Option ι → F := fun a => if a ∈ R (gr a) then μ (gr a) a else 0
  have hPt : (Pts t).card ≤ D := by
    have hsub' : Pts t ⊆ insert none ((univ.filter (fun i => vote i = some t)).image some) := by
      intro a ha
      simp only [Pts, mem_filter, mem_univ, true_and] at ha
      cases a with
      | none => exact Finset.mem_insert_self _ _
      | some i =>
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        cases hv : vote i with
        | none => exact absurd (by simp [lam, hv]) ha.2
        | some g => simp [gr, hv] at ha; rw [ha.1]
    refine (Finset.card_le_card hsub').trans ((Finset.card_insert_le _ _).trans ?_)
    have := Finset.card_image_le (s := univ.filter (fun i => vote i = some t)) (f := some)
    omega
  have hfib : ∀ g a, gr a = g → (a ∈ R (gr a) ↔ a ∈ R g) := fun g a h => by rw [h]
  have hnew : ∀ (k : Fin (K + 1)) (i : Fin D), ∑ a : Option ι, μ' a * mult (H (gr a)) k * point x a ^ (i : ℕ) = 0 := by
    intro k i
    rw [← Finset.sum_fiberwise univ gr, ← hrel k i, ← Finset.sum_fiberwise univ gr]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e1 : ∑ a ∈ univ.filter (fun a => gr a = g), μ' a * mult (H (gr a)) k * point x a ^ (i : ℕ) =
        mult (H g) k * ∑ a ∈ R g, μ g a * point x a ^ (i : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (univ.filter fun a => gr a = g) (fun a => a ∈ R g)]
      have hz : ∑ a ∈ (univ.filter fun a => gr a = g).filter (fun a => a ∉ R g),
          μ' a * mult (H (gr a)) k * point x a ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha
        simp [μ', ha.1, ha.2]
      rw [hz, add_zero]
      have hs : (univ.filter fun a => gr a = g).filter (fun a => a ∈ R g) = R g := by
        ext a; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; have := hRP g h; simp only [Pts, mem_filter, mem_univ, true_and] at this; exact ⟨this.1, h⟩
      rw [hs]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hga : gr a = g := by have := hRP g ha; simp only [Pts, mem_filter, mem_univ, true_and] at this; exact this.1
      simp only [μ', hga, if_pos ha]; ring
    have e2 : ∑ a ∈ univ.filter (fun a => gr a = g), lam a * mult (H (gr a)) k * point x a ^ (i : ℕ) =
        mult (H g) k * ∑ a ∈ Pts g, lam a * point x a ^ (i : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (univ.filter fun a => gr a = g) (fun a => lam a ≠ 0)]
      have hz : ∑ a ∈ (univ.filter fun a => gr a = g).filter (fun a => ¬ lam a ≠ 0),
          lam a * mult (H (gr a)) k * point x a ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and, not_not] at ha
        simp [ha.2]
      rw [hz, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.1 ha).2.1]; ring
    rw [e1, e2, hμ g i]
  let S : Finset (Option ι) := univ.filter (fun a => μ' a ≠ 0)
  let T : Finset G := S.image gr
  have hnone : μ' none = 1 := by
    have hmem : none ∈ Pts t := by simp [Pts, lam, gr]
    obtain ⟨hR, hμl⟩ := hμt t hPt
    have : none ∈ R (gr none) := by show none ∈ R t; rw [hR]; exact hmem
    simp only [μ', if_pos this]
    exact hμl none (by rw [hR]; exact hmem)
  have hnS : none ∈ S := by simp [S, hnone]
  have htT : t ∈ T := Finset.mem_image.2 ⟨none, hnS, rfl⟩
  let grp' : Option ι → T := fun a => if h : gr a ∈ T then ⟨gr a, h⟩ else ⟨t, htT⟩
  have hgrp' : ∀ a ∈ S, (grp' a : G) = gr a := fun a ha => by
    simp only [grp']; rw [dif_pos (Finset.mem_image_of_mem gr ha)]
  have hex : SmallRelation K D x (fun g : T => H g) := by
    refine ⟨S, grp', μ', hnS, fun a ha => (Finset.mem_filter.1 ha).2, ?_, ?_, ?_⟩
    · rintro ⟨g, hg⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨a, ha, Subtype.ext (hgrp' a ha)⟩
    · rintro ⟨g, hg⟩
      refine le_trans (Finset.card_le_card ?_) (hRc g)
      intro a ha
      simp only [mem_filter] at ha
      have hS := ha.1
      have hg' : gr a = g := by rw [← hgrp' a hS]; exact congrArg Subtype.val ha.2
      have hμa := (Finset.mem_filter.1 hS).2
      have : a ∈ R (gr a) := by by_contra h; exact hμa (by simp [μ', h])
      rwa [hg'] at this
    · funext k i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_apply, Pi.zero_apply]
      rw [← hnew k i]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun a ha => by rw [hgrp' a ha]; ring
      · intro a _ haS
        have : μ' a = 0 := by simpa [S] using haS
        simp [this]
  refine ⟨T, ?_, hex⟩
  by_contra hlt
  have hT1 : T.card = 1 := by
    have := Finset.card_pos.2 ⟨t, htT⟩; omega
  obtain ⟨g0, hg0⟩ := Finset.card_eq_one.1 hT1
  have hmem : ∀ a : T, (a : G) = g0 := fun a => Finset.mem_singleton.1 (hg0 ▸ a.2)
  haveI : Unique T := ⟨⟨⟨g0, by rw [hg0]; exact Finset.mem_singleton_self _⟩⟩, fun a => Subtype.ext (hmem a)⟩
  exact no_single_message F ι T x K D (fun g => H g) hx h0 hex

end QuorumLock

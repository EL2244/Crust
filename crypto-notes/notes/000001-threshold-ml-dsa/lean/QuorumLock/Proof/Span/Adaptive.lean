import QuorumLock.Proof.Span.Subsets
import QuorumLock.Proof.Hiding.Resample
/-! # The span event for messages chosen one after another -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock.Adaptive
open Shared.QueryTrees

theorem reduce_sub {F : Type} [Field F] {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    (x : ι → F) (K D : ℕ) (H : G → Fin K → F) (vote : ι → Option G) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (hD1 : 1 ≤ D) (t : G) (ht : (univ.filter (fun i => vote i = some t)).card < D)
    (hspan : tensor (D := D) (mult (H t)) 0 ∈
      Submodule.span F {v | ∃ i g, vote i = some g ∧ v = tensor (D := D) (mult (H g)) (x i)}) :
    ∃ T : Finset G, 2 ≤ T.card ∧ T ⊆ insert t (univ.filter (fun g => ∃ i, vote i = some g)) ∧
        SmallRelation K D x (fun g : T => H g) := by
  classical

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
  have hTsub : T ⊆ insert t (univ.filter (fun g => ∃ i, vote i = some g)) := by
    intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hg
    cases a with
    | none => exact Finset.mem_insert_self _ _
    | some i =>
      cases hv : vote i with
      | none => simp [gr, hv]
      | some g' => exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, by simp [gr, hv]⟩)
  refine ⟨T, ?_, hTsub, hex⟩
  by_contra hlt
  have hT1 : T.card = 1 := by
    have := Finset.card_pos.2 ⟨t, htT⟩; omega
  obtain ⟨g0, hg0⟩ := Finset.card_eq_one.1 hT1
  have hmem : ∀ a : T, (a : G) = g0 := fun a => Finset.mem_singleton.1 (hg0 ▸ a.2)
  haveI : Unique T := ⟨⟨⟨g0, by rw [hg0]; exact Finset.mem_singleton_self _⟩⟩, fun a => Subtype.ext (hmem a)⟩
  exact no_single_message F ι T x K D (fun g => H g) hx h0 hex

def RL {F : Type} [Field F] {ι : Type} (K D : ℕ) (x : ι → F) (l : List (Fin K → F)) : Prop :=
  SmallRelation K D x (fun j : Fin l.length => l.get j)

theorem RL_ofFn {F : Type} [Field F] {ι : Type} (K D : ℕ) (x : ι → F) {n : ℕ} (u : Fin n → Fin K → F) :
    RL K D x (List.ofFn u) ↔ SmallRelation K D x u := by
  unfold RL
  constructor
  · intro h
    have := smallRelation_equiv x _ (finCongr (List.length_ofFn (f := u))) h
    convert this using 2
    funext j; simp
  · intro h
    have := smallRelation_equiv x _ (finCongr (List.length_ofFn (f := u))).symm h
    convert this using 2
    funext j; simp; rfl

theorem span_adaptive (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι Msg : Type) [Fintype ι] [DecidableEq ι]
    [Fintype Msg] [DecidableEq Msg] (x : ι → F) (n f g K Q : ℕ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (hF : 3 ≤ Fintype.card F) (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hι : Fintype.card ι ≤ n - g)
    (t : Alg Msg (Fin K → F) (ι → Option Msg)) (ht : t.Bound (fun _ => True) Q) :
    Ex (unif (Msg → Fin K → F)) (fun H => ind ((∀ i g', t.run H i = some g' → g' ∈ t.asked H) ∧
      ∃ t0 ∈ t.asked H, (univ.filter (fun i => t.run H i = some t0)).card < n - f - g ∧
        tensor (D := n - f - g) (mult (H t0)) 0 ∈ Submodule.span F
          {v | ∃ i g', t.run H i = some g' ∧ v = tensor (D := n - f - g) (mult (H g')) (x i)})) ≤
      ∑ r ∈ Finset.Icc 2 Q, (Q.choose r : ℝ≥0∞) * ENNReal.ofReal (spanBound (Fintype.card F) K r n f g (n - f - g)) := by
  classical
  set D := n - f - g
  have hD : 1 ≤ D := by omega
  have hcov : ∀ H : Msg → Fin K → F, ((∀ i g', t.run H i = some g' → g' ∈ t.asked H) ∧
      ∃ t0 ∈ t.asked H, (univ.filter (fun i => t.run H i = some t0)).card < D ∧
        tensor (D := D) (mult (H t0)) 0 ∈ Submodule.span F
          {v | ∃ i g', t.run H i = some g' ∧ v = tensor (D := D) (mult (H g')) (x i)}) →
      ∃ r ∈ Finset.Icc 2 Q, Ev H t ∅ r (RL K D x) := by
    rintro H ⟨hvoted, t0, ht0, hlt, hsp⟩
    obtain ⟨T, hT2, hTsub, hrel⟩ := reduce_sub x K D H (t.run H) hx h0 hD t0 hlt hsp
    have hTa : ∀ a ∈ T, a ∈ t.asked H := by
      intro a ha
      have := hTsub ha
      rw [Finset.mem_insert, Finset.mem_filter] at this
      rcases this with rfl | ⟨_, i, hi⟩
      · exact ht0
      · exact hvoted i a hi
    have hTQ : T.card ≤ Q := by
      have h1 : T ⊆ (t.asked H).toFinset := fun a ha => List.mem_toFinset.2 (hTa a ha)
      exact (Finset.card_le_card h1).trans ((List.toFinset_card_le _).trans (asked_length t Q H ht))
    refine ⟨T.card, Finset.mem_Icc.2 ⟨hT2, hTQ⟩, subset_ev H t ∅ T (Finset.disjoint_empty_right _) hTa _ fun m e => ?_⟩
    rw [RL_ofFn]
    exact smallRelation_equiv x (fun g : T => H g) e.symm hrel
  refine le_trans (Ex_mono _ fun H => (ind_mono (hcov H)).trans (ind_exists_le _ _)) ?_
  rw [Ex_finset_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr2 := (Finset.mem_Icc.1 hr).1
  have hev := ev_bound t Q ht ∅ (fun _ => Classical.arbitrary _) r (RL K D x)
  have how : ∀ G : Msg → Fin K → F, ow ∅ (fun _ => Classical.arbitrary _) G = G := fun G => by funext i; simp [ow]
  simp only [how] at hev
  refine le_trans hev ?_
  gcongr
  unfold PrL
  simp only [RL_ofFn]
  have hs := small_relation_bound F ι (Fin r) x n f g K hx h0 hF hn hg hι (by simpa using hr2)
  rw [Fintype.card_fin] at hs
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hs)
  unfold tableProb
  rw [Ex_unif]
  have h1 : (∑ u : Fin r → Fin K → F, ind (SmallRelation K D x u)) =
      ((univ.filter (fun u : Fin r → Fin K → F => SmallRelation K D x u)).card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [ind]; split_ifs <;> simp
  rw [h1, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  have hpos : (0 : ℝ) < Nat.card (Fin r → Fin K → F) := by
    rw [← Fintype.card_eq_nat_card]; exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  first | (congr 3; ext u; simp; exact Iff.rfl) | (congr 3; ext u; exact Iff.rfl) | (congr 3) | rfl

end QuorumLock.Adaptive

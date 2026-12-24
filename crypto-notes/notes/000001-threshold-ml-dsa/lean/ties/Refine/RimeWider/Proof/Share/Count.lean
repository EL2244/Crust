import Refine.RimeWider.Proof.Share.Weights
import Refine.RimeWider.Proof.Sums.Shares
/-! # The count behind the weights of pieces -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range Icc powersetCard)
open Sums (holding_sum get_mem)

/-- The sets of s members of U with i among them and a further members in S. -/
theorem card_fiber {U S : Parties} {i s a : ℕ} (hU : i ∈ U) (hS : i ∈ S) (ha : a < s) :
    (((powersetCard s U).filter (i ∈ ·)).filter fun G => (G ∩ S).card - 1 = a).card =
      ((U ∩ S).card - 1).choose a * (U.card - (U ∩ S).card).choose (s - 1 - a) := by
  have e1 : ((U ∩ S).erase i).card = (U ∩ S).card - 1 := Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hU, hS⟩)
  have e2 : (U \ S).card = U.card - (U ∩ S).card := by have := Finset.card_sdiff_add_card_inter U S; omega
  rw [← e1, ← e2, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_nbij' (fun G => ((G ∩ S).erase i, G \ S)) (fun x => insert i (x.1 ∪ x.2)) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hG
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hG
    have m : i ∈ G ∩ S := Finset.mem_inter.2 ⟨h3, hS⟩
    have p := Finset.card_pos.2 ⟨i, m⟩
    have := Finset.card_sdiff_add_card_inter G S
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨⟨Finset.erase_subset_erase _ (Finset.inter_subset_inter_right h1), by rw [Finset.card_erase_of_mem m, h4]⟩,
      Finset.sdiff_subset_sdiff h1 le_rfl, by omega⟩
  · rintro ⟨P, Q⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have p1 : ∀ j ∈ P, j ≠ i ∧ j ∈ U ∧ j ∈ S := fun j hj => by simpa using h1 hj
    have q1 : ∀ j ∈ Q, j ∈ U ∧ j ∉ S := fun j hj => by simpa using h3 hj
    have ni : i ∉ P ∪ Q := fun h => (Finset.mem_union.1 h).elim (fun h => (p1 i h).1 rfl) fun h => (q1 i h).2 hS
    have dj : Disjoint P Q := Finset.disjoint_left.2 fun j hj hj' => (q1 j hj').2 (p1 j hj).2.2
    have inter : insert i (P ∪ Q) ∩ S = insert i P := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | h | h, h'⟩
        exacts [.inl rfl, .inr h, absurd h' (q1 j h).2]
      · rintro (rfl | h)
        exacts [⟨.inl rfl, hS⟩, ⟨.inr (.inl h), (p1 j h).2.2⟩]
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | h
      exacts [hU, (Finset.mem_union.1 h).elim (fun h => (p1 j h).2.1) fun h => (q1 j h).1]
    · rw [Finset.card_insert_of_notMem ni, Finset.card_union_of_disjoint dj]; omega
    · rw [inter, Finset.card_insert_of_notMem fun h => (p1 i h).1 rfl]; omega
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hG
    ext j
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff]
    have := hG.1.2
    by_cases c : j = i
    · simp [c, this]
    · tauto
  · rintro ⟨P, Q⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hx
    have p1 : ∀ j ∈ P, j ≠ i ∧ j ∈ U ∧ j ∈ S := fun j hj => by simpa using hx.1.1 hj
    have q1 : ∀ j ∈ Q, j ∈ U ∧ j ∉ S := fun j hj => by simpa using hx.2.1 hj
    refine Prod.ext ?_ ?_ <;> ext j <;>
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff]
    · exact ⟨fun ⟨h1, h2, h3⟩ => h2.elim (absurd · h1) fun h => h.elim id fun h => absurd h3 (q1 j h).2,
        fun h => ⟨(p1 j h).1, .inr (.inl h), (p1 j h).2.2⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => absurd (h ▸ hS) h2) fun h => h.elim (fun h => absurd (p1 j h).2.2 h2) id,
        fun h => ⟨.inr (.inr h), (q1 j h).2⟩⟩
theorem sum_groups {U S : Parties} {i s : ℕ} (hU : i ∈ U) (hS : i ∈ S) (β : List ℕ) :
    ∑ G ∈ (powersetCard s U).filter (i ∈ ·), β[(G ∩ S).card - 1]! = weightOf U.card s β (U ∩ S).card := by
  rw [weightOf, ← Finset.sum_fiberwise_of_maps_to (t := range s) (g := fun G => (G ∩ S).card - 1)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_congr rfl (g := fun _ => β[a]!) fun G hG => by rw [(Finset.mem_filter.1 hG).2], Finset.sum_const,
      card_fiber hU hS (Finset.mem_range.1 ha), smul_eq_mul]
    ring
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hG
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := G) (s₂ := S))
    have := Finset.card_pos.2 ⟨i, hG.2⟩
    exact Finset.mem_range.2 (by omega)
/-- A sum over the places of a list without repeats is a sum over its members. -/
theorem sum_members {M : Type} [AddCommMonoid M] {l : List Parties} (nd : l.Nodup) (f : Parties → M) :
    ∑ n ∈ range l.length, f l[n]! = ∑ G ∈ l.toFinset, f G := by
  rw [List.sum_toFinset f nd, ← Fin.sum_univ_eq_sum_range (fun n => f l[n]!), ← List.sum_ofFn]
  refine congrArg _ (List.ext_getElem (by simp) fun n h1 h2 => ?_)
  simp only [List.getElem_ofFn, List.getElem_map]
  rw [getElem!_pos l n (by simpa using h2)]
/-- The weights of the party's groups inside a holder set add up to the weight of the piece. -/
theorem groups_inside {N s i : ℕ} {U S : Parties} (hU : i ∈ U) (hS : i ∈ S) (hN : U ⊆ Icc 1 N) (β : List ℕ) :
    ∑ n ∈ range (allSets N s).length, (if i ∈ (allSets N s)[n]! ∧ (allSets N s)[n]! ⊆ U then β[((allSets N s)[n]! ∩ S).card - 1]! else 0) =
      weightOf U.card s β (U ∩ S).card := by
  rw [sum_members (allSets_nodup N s) fun G => if i ∈ G ∧ G ⊆ U then β[(G ∩ S).card - 1]! else 0, ← Finset.sum_filter,
    ← sum_groups hU hS]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp only [Finset.mem_filter, List.mem_toFinset, mem_allSets, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨⟨h.2.2, h.1.1⟩, h.2.1⟩, fun h => ⟨⟨h.1.2, h.1.1.trans hN⟩, h.2, h.1.1⟩⟩
/-- On a ramp, the weighed sum of the estimates weighs each held piece by the number of its holders in S. -/
theorem weighed_estimates {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) (hg : ρ.groups φ = allSets ρ.N ρ.s) {i : ℕ} {S : Parties}
    (hS : i ∈ S) (β : List ℕ) (p ζ : ℕ → Pair) :
    ((ρ.own φ i).map fun n => (β[((ρ.groups φ)[n]! ∩ S).card - 1]! : ℕ) • estimate φ ρ p ζ n).sum =
      ((ρ.held φ i).map fun m => weightOf ρ.g ρ.s β ((ρ.holders φ)[m]! ∩ S).card • p m).sum +
      ((ρ.own φ i).map fun n => (β[((ρ.groups φ)[n]! ∩ S).card - 1]! : ℕ) • ζ n).sum := by
  rw [List.map_congr_left fun n hn => by rw [estimate, if_pos (mem_holding.1 hn).1]]
  simp only [smul_add, List.sum_map_add]
  rw [add_comm]
  refine congrArg (· + _) ?_
  simp only [Row.own, Row.held, holding_sum, Finset.sum_filter, Finset.smul_sum, Finset.singleton_subset_iff]
  have e (n : ℕ) : (if i ∈ (ρ.groups φ)[n]! then ∑ m ∈ range (ρ.holders φ).length, β[((ρ.groups φ)[n]! ∩ S).card - 1]! •
        (if (ρ.groups φ)[n]! ⊆ (ρ.holders φ)[m]! then p m else 0) else 0) = ∑ m ∈ range (ρ.holders φ).length,
      (if i ∈ (ρ.groups φ)[n]! ∧ (ρ.groups φ)[n]! ⊆ (ρ.holders φ)[m]! then β[((ρ.groups φ)[n]! ∩ S).card - 1]! else 0) • p m := by
    by_cases c : i ∈ (ρ.groups φ)[n]!
    · rw [if_pos c]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases c' : (ρ.groups φ)[n]! ⊆ (ρ.holders φ)[m]!
      · rw [if_pos c', if_pos ⟨c, c'⟩]
      · rw [if_neg c', if_neg fun h => c' h.2, smul_zero, zero_smul]
    · rw [if_neg c, Finset.sum_eq_zero fun m _ => by rw [if_neg fun h => c h.1, zero_smul]]
  rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2⟩ := holders_mem hF hρ (get_mem (Finset.mem_range.1 hm))
  rw [← Finset.sum_smul]
  split_ifs with c
  · rw [hg, groups_inside c hS h2, h1]
  · rw [Finset.sum_eq_zero fun n _ => if_neg fun h => c (h.2 h.1), zero_smul]
end Refine.RimeWider.Share

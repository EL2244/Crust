import Aggregate.Inner.Proof.Opening.Alg
import Aggregate.Inner.Proof.Verifier.Reg
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

namespace CodeB

theorem rev_succ (f j : ℕ) : rev (f + 1) j = 2 * rev f j + if j.testBit f then 1 else 0 := by
  rw [rev, sum_range_succ, rev, mul_sum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hb
    split_ifs
    · rw [show f + 1 - 1 - b = f - 1 - b + 1 by omega, pow_succ']
    · rfl
  · simp

theorem rev_lt (j : ℕ) : ∀ f, rev f j < 2 ^ f
  | 0 => by simp [rev]
  | f + 1 => by
    have := rev_lt j f
    rw [rev_succ, pow_succ]
    split_ifs <;> omega

theorem rev_bits {j j' : ℕ} : ∀ f, rev f j = rev f j' → ∀ b < f, j.testBit b = j'.testBit b
  | 0, _, b, hb => by omega
  | f + 1, h, b, hb => by
    rw [rev_succ, rev_succ] at h
    have h2 : rev f j = rev f j' ∧ j.testBit f = j'.testBit f := by
      cases h0 : j.testBit f <;> cases h1 : j'.testBit f <;> simp [h0, h1] at h ⊢ <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    · exact rev_bits f h2.1 b hb
    · exact h2.2

theorem rev_inj {f j j' : ℕ} (hj : j < 2 ^ f) (hj' : j' < 2 ^ f) (h : rev f j = rev f j') :
    j = j' := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < f
  · exact rev_bits f h b hb
  · have hp : 2 ^ f ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hb)
    rw [Nat.testBit_lt_two_pow (hj.trans_le hp), Nat.testBit_lt_two_pow (hj'.trans_le hp)]

theorem length_strata (q : ℕ) : (strata q).length = q := by
  simp only [strata, List.length_flatMap, List.length_map, List.length_range, List.map_reverse,
    List.sum_reverse]
  exact Nat.sum_map_two_pow_bitIndices q

theorem mem_strata {q : ℕ} {s : ℕ × ℕ} (h : s ∈ strata q) : s.1 ∈ q.bitIndices ∧ s.2 < 2 ^ s.1 := by
  simp only [strata, List.mem_flatMap, List.mem_reverse, List.mem_map, List.mem_range] at h
  obtain ⟨f, hf, j, hj, rfl⟩ := h
  exact ⟨hf, hj⟩

theorem prod_getD {α : Type} (p : α → ℚ) (d : α) :
    ∀ l : List α, ∏ i ∈ range l.length, p (l.getD i d) = (l.map p).prod
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, prod_range_succ', List.map_cons, List.prod_cons, ← prod_getD p d l,
      mul_comm]
    rfl

theorem prod_map_range (g : ℕ → ℚ) : ∀ n, ((List.range n).map g).prod = ∏ i ∈ range n, g i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.prod_append, prod_map_range g n,
      prod_range_succ]; simp

noncomputable def hit {N : ℕ} (D : ℕ) (S : Set (Fin N)) (s : ℕ × ℕ) : ℚ :=
  chance {fld : Fin (2 ^ 21) | ∃ x ∈ S,
    (x : ℕ) = (fld : ℕ) % 2 ^ (D - s.1) + 2 ^ (D - s.1) * rev s.1 s.2}

theorem hit_le {N D f : ℕ} (S : Set (Fin N)) (hw : D - f ≤ 21) (j : ℕ) : hit D S (f, j) ≤
    ((S.toFinite.toFinset.filter fun x : Fin N => (x : ℕ) / 2 ^ (D - f) = rev f j).card : ℚ) /
      2 ^ (D - f) := by
  set w := D - f with hwdef
  set A := S.toFinite.toFinset.filter fun x : Fin N => (x : ℕ) / 2 ^ w = rev f j with hA
  have hB : 0 < 2 ^ w := by positivity
  have hsplit : 2 ^ 21 = 2 ^ w * 2 ^ (21 - w) := by rw [← pow_add]; congr 1; omega
  let T := A.image (fun x : Fin N => (x : ℕ)) ×ˢ range (2 ^ (21 - w))
  have h : {fld : Fin (2 ^ 21) | ∃ x ∈ S, (x : ℕ) = (fld : ℕ) % 2 ^ w + 2 ^ w * rev f j}.ncard ≤
      (↑T : Set (ℕ × ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun fld => ((fld : ℕ) % 2 ^ w + 2 ^ w * rev f j, (fld : ℕ) / 2 ^ w))
      (fun fld hfld => ?_) (fun fld _ fld' _ e => ?_) T.finite_toSet
    · obtain ⟨x, hx, e⟩ := hfld
      refine mem_coe.2 (mem_product.2 ⟨mem_image.2 ⟨x, mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 hx, ?_⟩, e⟩, mem_range.2 ?_⟩)
      · rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), zero_add]
      · exact Nat.div_lt_of_lt_mul (hsplit ▸ fld.2)
    · simp only [Prod.mk.injEq, add_left_inj] at e
      apply Fin.ext
      rw [← Nat.div_add_mod (fld : ℕ) (2 ^ w), e.1, e.2, Nat.div_add_mod]
  rw [Set.ncard_coe_finset, card_product, card_range] at h
  have h1 := h.trans (Nat.mul_le_mul_right _ card_image_le)
  have h2 : (({fld : Fin (2 ^ 21) |
      ∃ x ∈ S, (x : ℕ) = (fld : ℕ) % 2 ^ w + 2 ^ w * rev f j}.ncard : ℕ) : ℚ) ≤
      A.card * 2 ^ (21 - w) := by exact_mod_cast h1
  have h3 : ((2 ^ 21 : ℕ) : ℚ) = 2 ^ w * 2 ^ (21 - w) := by rw [hsplit]; push_cast; rfl
  unfold hit
  rw [OpFrame.chance_eq, Fintype.card_fin, h3, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (A.card * 2 ^ (21 - w) : ℚ) * 2 ^ w := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem family_le {N D f : ℕ} (S : Set (Fin N)) (hf : f ≤ D) (hw : D - f ≤ 21) :
    ∏ j ∈ range (2 ^ f), hit D S (f, j) ≤ ((S.ncard : ℚ) / 2 ^ D) ^ 2 ^ f := by
  rw [prod_range]
  refine (prod_le_mean_pow (by positivity) _ fun _ => chance_nonneg _).trans ?_
  refine pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => chance_nonneg _) (by positivity)) ?_ _
  have h1 : ∑ j ∈ range (2 ^ f), (S.toFinite.toFinset.filter
      fun x : Fin N => (x : ℕ) / 2 ^ (D - f) = rev f j).card ≤ S.ncard := by
    rw [← sum_image (s := range (2 ^ f)) (g := rev f) (f := fun r => (S.toFinite.toFinset.filter
        fun x : Fin N => (x : ℕ) / 2 ^ (D - f) = r).card)
      (fun a ha b hb e => rev_inj (mem_range.1 ha) (mem_range.1 hb) e),
      sum_card_fiberwise_eq_card_filter, Set.ncard_eq_toFinset_card S]
    exact card_filter_le _ _
  have h2 : ∑ j ∈ range (2 ^ f), hit D S (f, j) ≤ (S.ncard : ℚ) / 2 ^ (D - f) := by
    refine (sum_le_sum fun j _ => hit_le S hw j).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  show (∑ i : Fin (2 ^ f), hit D S (f, i)) / _ ≤ _
  rw [← sum_range fun j => hit D S (f, j), div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  rw [show (2 : ℚ) ^ D = 2 ^ (D - f) * 2 ^ f by rw [← pow_add]; congr 1; omega]
  push_cast
  field_simp

theorem families_le {N D : ℕ} (S : Set (Fin N)) : ∀ fs : List ℕ, (∀ f ∈ fs, f ≤ D ∧ D - f ≤ 21) →
    ((fs.flatMap fun f => (List.range (2 ^ f)).map fun j => (f, j)).map (hit D S)).prod ≤
      ((S.ncard : ℚ) / 2 ^ D) ^ (fs.map (2 ^ ·)).sum
  | [], _ => by simp
  | f :: fs, h => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.sum_cons, pow_add,
      List.map_map, prod_map_range]
    refine mul_le_mul (family_le S (h f (by simp)).1 (h f (by simp)).2)
      (families_le S fs fun g hg => h g (by simp [hg])) (List.prod_nonneg fun a ha => ?_)
      (by positivity)
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact chance_nonneg _

theorem ood_bits (tot : ℕ) (zd : E) (u : ℕ) : oodTerm tot zd 1 (bitsOf u) = zd ^ rev tot u := by
  rw [oodTerm, one_mul, rev, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun b _ => ?_
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  by_cases h : u.testBit b <;> simp [bitsOf, h, h2]

theorem ood_pair [Fintype E] {tot : ℕ} {T T' : ℕ → E} (h : ∃ u < 2 ^ tot, T u ≠ T' u) :
    chance {zd : E | val tot (oodTerm tot zd 1) T = val tot (oodTerm tot zd 1) T'} ≤
      (2 ^ tot : ℕ) / (Fintype.card E : ℚ) := by
  obtain ⟨u₀, hu₀, hne⟩ := h
  set p : E[X] := ∑ u ∈ range (2 ^ tot), monomial (rev tot u) (T u - T' u) with hp
  have h0 : p ≠ 0 := fun hz => by
    have := congrArg (fun q : E[X] => q.coeff (rev tot u₀)) hz
    simp only [hp, finset_sum_coeff, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single u₀ (fun u hu hn => if_neg fun e => hn (rev_inj (mem_range.1 hu) hu₀ e))
      (fun hn => absurd (mem_range.2 hu₀) hn), if_pos rfl] at this
    exact hne (sub_eq_zero.1 this)
  have hd : p.natDegree ≤ 2 ^ tot :=
    natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_monomial_le _).trans (rev_lt u tot).le
  refine le_trans (chance_mono fun zd hzd => ?_) (Front.chance_roots p h0 hd)
  have e : val tot (oodTerm tot zd 1) T = val tot (oodTerm tot zd 1) T' := hzd
  simp only [val, ood_bits] at e
  simp only [Set.mem_ofPred_eq, hp, eval_finset_sum, eval_monomial, sub_mul, sum_sub_distrib,
    sub_eq_zero]
  simpa only [mul_comm] using e

end CodeB

open Aggregate.Iop.Inner.Open.CodeB

theorem ood_parts [Fintype E] (tot L : ℕ) (htot : 1 ≤ tot) (S : Set (ℕ → E)) (hS : S.encard ≤ L)
    (h0 : ∀ T ∈ S, ∀ u, 2 ^ tot ≤ u → T u = 0) :
    chance {zd : E | ∃ T ∈ S, ∃ T' ∈ S, T ≠ T' ∧
      val tot (oodTerm tot zd 1) T = val tot (oodTerm tot zd 1) T'} ≤
      (L ^ 2 * 2 ^ (tot - 1) : ℕ) / (Fintype.card E : ℚ) := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe hS
  have hcard : hfin.toFinset.card ≤ L := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  refine (chance_le_card_mul (powersetCard 2 hfin.toFinset) (fun i => {zd : E | ∃ T ∈ i, ∃ T' ∈ i,
    T ≠ T' ∧ val tot (oodTerm tot zd 1) T = val tot (oodTerm tot zd 1) T'})
    (p := (2 ^ tot : ℕ) / (Fintype.card E : ℚ)) ?_ ?_).trans ?_
  · rintro zd ⟨T, hT, T', hT', hne, e⟩
    refine ⟨{T, T'}, mem_powersetCard.2 ⟨?_, card_pair hne⟩, T, by simp, T', by simp, hne, e⟩
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hfin.mem_toFinset.2 hT
    · rw [mem_singleton.1 hx]; exact hfin.mem_toFinset.2 hT'
  · intro i hi
    obtain ⟨hsub, h2⟩ := mem_powersetCard.1 hi
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.1 h2
    have hA := hfin.mem_toFinset.1 (hsub (mem_insert_self _ _))
    have hB := hfin.mem_toFinset.1 (hsub (mem_insert_of_mem (mem_singleton_self B)))
    refine le_trans (chance_mono ?_) (ood_pair (tot := tot) (T := A) (T' := B) ?_)
    · rintro zd ⟨T, hT, T', hT', hne, e⟩
      simp only [mem_insert, mem_singleton] at hT hT'
      rcases hT with rfl | rfl <;> rcases hT' with rfl | rfl
      · exact absurd rfl hne
      · exact e
      · exact e.symm
      · exact absurd rfl hne
    · by_contra hn
      push Not at hn
      refine hAB (funext fun u => ?_)
      by_cases hu : u < 2 ^ tot
      · exact hn u hu
      · rw [h0 A hA u (not_lt.1 hu), h0 B hB u (not_lt.1 hu)]
  · rw [card_powersetCard, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : hfin.toFinset.card.choose 2 * 2 ≤ L ^ 2 := by
      have a := Nat.choose_le_choose 2 hcard
      have b : L.choose 2 * 2 ≤ L * (L - 1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
      have c : L * (L - 1) ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have h2 : hfin.toFinset.card.choose 2 * 2 ^ tot ≤ L ^ 2 * 2 ^ (tot - 1) := by
      rw [show 2 ^ tot = 2 * 2 ^ (tot - 1) by rw [← pow_succ']; congr 1; omega, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h1
    exact_mod_cast h2

theorem pos_lt {c : Code} (hc : c.Ok) {i : ℕ} (hi : i < c.queries) (fld : ℕ) : c.pos i fld < c.N := by
  have hm : (strata c.queries).getD i (0, 0) ∈ strata c.queries := by
    rw [List.getD_eq_getElem _ _ (by rwa [length_strata])]
    exact List.getElem_mem _
  have hf := (hc.2.2.2.2.2.2 _ (mem_strata hm).1).1
  unfold Code.pos Code.N
  generalize (strata c.queries).getD i (0, 0) = s at *
  have h1 : fld % 2 ^ (c.n + c.rate - s.1) < 2 ^ (c.n + c.rate - s.1) := Nat.mod_lt _ (by positivity)
  have h2 : 2 ^ (c.n + c.rate - s.1) * (rev s.1 s.2 + 1) ≤ 2 ^ (c.n + c.rate - s.1) * 2 ^ s.1 :=
    Nat.mul_le_mul_left _ (rev_lt s.2 s.1)
  rw [← pow_add, Nat.sub_add_cancel hf, mul_add] at h2
  dsimp only
  omega

theorem strata_miss {c : Code} (hc : c.Ok) {t q₀ : ℕ} (ht : q₀ + c.queries ≤ t)
    (S : Set (Fin c.N)) (hS : S.ncard < c.agree) :
    chance {d : Fin t → Fin (2 ^ 21) | ∀ i < c.queries, ∃ x ∈ S,
      (x : ℕ) = c.pos i ((fun q => if h : q < t then (d ⟨q, h⟩ : ℕ) else 0) (q₀ + i))} ≤ c.miss := by
  let A : ℕ → Set (Fin (2 ^ 21)) := fun q => if q ∈ Ico q₀ (q₀ + c.queries) then
    {fld | ∃ x ∈ S, (x : ℕ) = c.pos (q - q₀) fld} else Set.univ
  refine le_trans (chance_mono (B := {d : Fin t → Fin (2 ^ 21) | ∀ q : Fin t, d q ∈ A q})
    fun d hd q => ?_) ?_
  · simp only [A]
    split_ifs with hq
    · obtain ⟨h1, h2⟩ := mem_Ico.1 hq
      obtain ⟨x, hx, e⟩ := hd (q - q₀) (by omega)
      refine ⟨x, hx, ?_⟩
      simpa only [Nat.add_sub_cancel' h1, dif_pos q.2] using e
    · trivial
  refine le_trans (chance_pi fun q : Fin t => A q).le ?_
  rw [← prod_range fun q => chance (A q),
    ← prod_subset (s₁ := Ico q₀ (q₀ + c.queries)) (fun q hq => mem_range.2 (by
      have := (mem_Ico.1 hq).2; omega)) (fun q _ hq => by
        simp only [A, if_neg hq]
        rw [OpFrame.chance_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
        exact div_self (by exact_mod_cast Fintype.card_ne_zero)),
    prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  have e : ∏ i ∈ range c.queries, chance (A (q₀ + i)) = ∏ i ∈ range (strata c.queries).length,
      hit (c.n + c.rate) S ((strata c.queries).getD i (0, 0)) := by
    rw [length_strata]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    have hm : q₀ + i ∈ Ico q₀ (q₀ + c.queries) := mem_Ico.2 ⟨by omega, by omega⟩
    simp only [A, if_pos hm, Nat.add_sub_cancel_left]
    rfl
  rw [e, prod_getD]
  refine (families_le S _ fun f hf => hc.2.2.2.2.2.2 f (List.mem_reverse.1 hf)).trans ?_
  rw [List.map_reverse, List.sum_reverse, Nat.sum_map_two_pow_bitIndices, Code.miss]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show ((c.N : ℕ) : ℚ) = 2 ^ (c.n + c.rate) by simp [Code.N]]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hS) (by positivity)

theorem ring_parts [Fintype E] (β : Module.Basis (Fin 64) (ZMod 2) K) {s s' : Fin 64 → E}
    (h : s ≠ s') : chance {ch : E × E | ringClaim β ch s = ringClaim β ch s'} ≤
      (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E : ℚ) := by
  have e : ∀ ch (x : Fin 64 → E), ringClaim β ch x = switchTarget β ch x := fun ch x => by
    simp only [ringClaim, switchTarget, xi_eq_leaf]
  simp only [e]
  refine (switchTarget_collide β h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  norm_num

end Aggregate.Iop.Inner.Open

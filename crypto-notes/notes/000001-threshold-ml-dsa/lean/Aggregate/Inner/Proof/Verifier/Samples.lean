import Aggregate.Inner.Statement.Basics
import Aggregate.Outer.Proof.Constraints.Aff
import Aggregate.Outer.Proof.Fold.List
import Aggregate.Outer.Statement.Basis
open Compressed

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Front

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem chance_pair_le {Ω Z V : Type} [Fintype Ω] (S : Set Z) {L : ℕ} (hS : S.encard ≤ L)
    (ev : Z → Ω → V) {y : ℚ} (hy : 0 ≤ y)
    (h : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → chance {d | ev a d = ev a' d} ≤ y) :
    chance {d | ∃ a ∈ S, ∃ a' ∈ S, a ≠ a' ∧ ev a d = ev a' d} ≤ (L.choose 2 : ℚ) * y := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe hS
  have hcard : hfin.toFinset.card ≤ L := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS; exact_mod_cast hS
  refine (chance_le_card_mul (powersetCard 2 hfin.toFinset)
    (fun i => {d | ∃ a ∈ i, ∃ a' ∈ i, a ≠ a' ∧ ev a d = ev a' d}) (p := y) ?_ ?_).trans ?_
  · rintro d ⟨a, ha, a', ha', hne, he⟩
    refine ⟨{a, a'}, mem_powersetCard.2 ⟨?_, card_pair hne⟩, a, by simp, a', by simp, hne, he⟩
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simpa using ha
    · rw [mem_singleton.1 hx]; simpa using ha'
  · intro i hi
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hi
    obtain ⟨x, z, hxz, rfl⟩ := card_eq_two.1 hc
    have hx : x ∈ S := by simpa using hsub (mem_insert_self _ _)
    have hz : z ∈ S := by simpa using hsub (mem_insert_of_mem (mem_singleton_self _))
    refine (chance_mono ?_).trans (h x hx z hz hxz)
    rintro d ⟨a, ha, a', ha', hne, he⟩
    simp only [mem_insert, mem_singleton] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · exact absurd rfl hne
    · exact he
    · exact he.symm
    · exact absurd rfl hne
  · rw [card_powersetCard]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hcard) hy

def glue (m : ℕ) (p r : ℕ → E) : ℕ → E := fun k => if k < m then p k else r (k - m)

theorem glue_lt {m k : ℕ} (h : k < m) (p r : ℕ → E) : glue m p r k = p k := if_pos h

theorem glue_add (m k : ℕ) (p r : ℕ → E) : glue m p r (m + k) = r k := by
  simp [glue]

def val1 [Algebra K E] (n lr0 : ℕ) (a : Tab K) (p : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ 13),
    eqv n p i * eqv 13 (fun k => p (n + k)) j * algebraMap K E (slot n lr0 a i j)

theorem val1_aff [Algebra K E] (n lr0 : ℕ) (a : Tab K) :
    AffOn (Set.Iio (n + 13)) (val1 (E := E) n lr0 a) := by
  refine AffOn.sum _ fun i _ => AffOn.sum _ fun j _ => AffOn.mul_const ?_ _
  refine (AffOn.mul (AffOn.eqv n i) ((AffOn.eqv 13 j).drop n) ?_).mono ?_
  · rw [Set.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  · intro x hx; simp at hx ⊢; omega

theorem val1_bits [Algebra K E] [CharP E 2] {n lr0 i j : ℕ} (a : Tab K) (hi : i < 2 ^ n)
    (hj : j < 2 ^ 13) :
    val1 n lr0 a (glue n (bitsOf i) (bitsOf j)) = algebraMap K E (slot n lr0 a i j) := by
  unfold val1
  have e1 : ∀ x, eqv n (glue n (bitsOf i : ℕ → E) (bitsOf j)) x = eqv n (bitsOf i) x :=
    eqv_congr fun b hb => glue_lt hb _ _
  have e2 : (fun k => glue n (bitsOf i : ℕ → E) (bitsOf j) (n + k)) = bitsOf j :=
    funext fun k => glue_add _ _ _ _
  simp only [e1, e2, mul_assoc, ← mul_sum]
  rw [sum_eqv_bits hi fun x => ∑ y ∈ range (2 ^ 13),
    eqv 13 (bitsOf j) y * algebraMap K E (slot n lr0 a x y), sum_eqv_bits hj]

theorem chance_val1 [Algebra K E] [CharP E 2] [Fintype E] {n lr0 : ℕ} {g : Group} {ids : Finset ℕ}
    (hl : lr0 ≤ 13) (hm : g.logMsg = n + lr0) (hids : ids ⊆ range (2 ^ (13 - lr0)))
    {a a' : Tab K} (ha : On g ids a) (ha' : On g ids a') (hne : a ≠ a') :
    chance {d : Fin (n + 13) → E | val1 n lr0 a (point d) = val1 n lr0 a' (point d)} ≤
      ((n + 13 : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have hin : c ∈ ids ∧ k < 2 ^ g.logMsg := by
    by_contra h
    have h' : c ∉ ids ∨ 2 ^ g.logMsg ≤ k := by
      rcases not_and_or.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (not_lt.1 h)
    exact hk (by rw [ha c k h', ha' c k h'])
  have hc' : c < 2 ^ (13 - lr0) := mem_range.1 (hids hin.1)
  have hk' : k < 2 ^ n * 2 ^ lr0 := by rw [← pow_add, ← hm]; exact hin.2
  have hq : k / 2 ^ n < 2 ^ lr0 := Nat.div_lt_of_lt_mul hk'
  have hj : 2 ^ lr0 * c + k / 2 ^ n < 2 ^ 13 := by
    have : 2 ^ 13 = 2 ^ lr0 * 2 ^ (13 - lr0) := by rw [← pow_add]; congr 1; omega
    rw [this]; nlinarith
  have hs : ∀ T : Tab K, slot n lr0 T (k % 2 ^ n) (2 ^ lr0 * c + k / 2 ^ n) = T c k := by
    intro T
    unfold slot
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hq, add_zero, Nat.mod_add_div]
  have hz := chance_zero ((val1_aff (E := E) n lr0 a).add (val1_aff n lr0 a'))
    ⟨glue n (bitsOf (k % 2 ^ n)) (bitsOf (2 ^ lr0 * c + k / 2 ^ n)), by
      rw [val1_bits a (Nat.mod_lt _ (by positivity)) hj,
        val1_bits a' (Nat.mod_lt _ (by positivity)) hj, hs, hs]
      intro h
      exact hk ((algebraMap K E).injective (CharTwo.add_eq_zero.1 h))⟩
  refine (chance_mono fun d hd => ?_).trans hz
  exact CharTwo.add_eq_zero.2 hd

variable (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def val2 (g : Group) (o : E) (T : Tab K) (p : ℕ → E) : E :=
  ∑ col ∈ range (2 ^ g.kappa), ∑ b : Fin 64, ∑ k ∈ range (2 ^ g.logMsg),
    (sample g o p 0).wcol col * (sample g o p 0).wbit b * eqv g.logMsg p k * bitE β (T col k) b

theorem sample_holds (g : Group) (o : E) (T : Tab K) (p : ℕ → E) (v : E) :
    (sample g o p v).Holds β g T ↔ val2 β g o T p = v := Iff.rfl

theorem sample_wcol {g : Group} (hk : 1 ≤ g.kappa) (o : E) (p : ℕ → E) (v : E) (col : ℕ) :
    (sample g o p v).wcol col = eqv (g.kappa - 1) (drop (g.logMsg + 6) p) col *
      if col.testBit (g.kappa - 1) then o else 1 + o := by
  obtain ⟨m, hm⟩ : ∃ m, g.kappa = m + 1 := ⟨g.kappa - 1, by omega⟩
  simp only [sample, hm, Nat.add_sub_cancel, eqv, prod_range_succ, lt_self_iff_false, if_false]
  congr 1
  refine prod_congr rfl fun b hb => ?_
  simp [mem_range.1 hb, drop]

theorem val2_aff {g : Group} (hk : 1 ≤ g.kappa) (o : E) (T : Tab K) :
    AffOn (Set.Iio (g.logMsg + 6 + (g.kappa - 1))) (val2 β g o T) := by
  unfold val2
  simp only [sample_wcol hk]
  refine AffOn.sum _ fun c _ => AffOn.sum _ fun b _ => AffOn.sum _ fun k _ => AffOn.mul_const ?_ _
  have h1 := (((AffOn.eqv (E := E) (g.kappa - 1) c).drop (g.logMsg + 6)).mul_const
    (if c.testBit (g.kappa - 1) then o else 1 + o))
  have h2 := (AffOn.eqv (E := E) 6 b).drop g.logMsg
  refine ((h1.mul h2 ?_).mul (AffOn.eqv g.logMsg k) ?_).mono ?_
  · rw [Set.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  · rw [Set.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  · intro x hx; simp at hx ⊢; omega

theorem val2_bits [CharP E 2] {g : Group} {o : E} (T : Tab K) {c k : ℕ} (b : Fin 64)
    (hc : c < 2 ^ g.kappa) (ho : (bitsOf c : ℕ → E) (g.kappa - 1) = o) (hkp : 1 ≤ g.kappa)
    (hk : k < 2 ^ g.logMsg) :
    val2 β g o T (glue g.logMsg (bitsOf k) (glue 6 (bitsOf b) (bitsOf c))) = bitE β (T c k) b := by
  unfold val2
  set p : ℕ → E := glue g.logMsg (bitsOf k) (glue 6 (bitsOf b) (bitsOf c)) with hp
  have e1 : ∀ x, eqv g.logMsg p x = eqv g.logMsg (bitsOf k) x :=
    eqv_congr fun i hi => glue_lt hi _ _
  have e2 : ∀ x, (sample g o p 0).wbit x = eqv 6 (bitsOf b) x :=
    eqv_congr fun i hi => by rw [hp, glue_add, glue_lt hi]
  have e3 : ∀ x, (sample g o p 0).wcol x = eqv g.kappa (bitsOf c) x :=
    eqv_congr fun i hi => by
      by_cases h : i < g.kappa - 1
      · rw [if_pos h, hp, add_assoc, glue_add, glue_add]
      · rw [if_neg h, ← ho]; congr 1; omega
  simp only [e1, e2, e3, mul_assoc, ← mul_sum]
  rw [sum_eqv_bits hc fun x => ∑ b' : Fin 64, eqv 6 (bitsOf b) b' *
    ∑ y ∈ range (2 ^ g.logMsg), eqv g.logMsg (bitsOf k) y * bitE β (T x y) b']
  rw [Finset.sum_eq_single b]
  · rw [eqv_bits (by have := b.2; omega) (by have := b.2; omega), if_pos rfl, one_mul,
      sum_eqv_bits hk fun y => bitE β (T c y) b]
  · intro b' _ hb'
    rw [eqv_bits (by have := b.2; omega) (by have := b'.2; omega),
      if_neg fun h => hb' (Fin.ext h.symm), zero_mul]
  · simp

theorem exists_bitE_ne {w w' : K} (h : w ≠ w') : ∃ b, (bitE β w b : E) ≠ bitE β w' b := by
  obtain ⟨b, hb⟩ : ∃ b, bit β w b ≠ bit β w' b := by
    by_contra hn
    push Not at hn
    exact h (β.repr.injective (Finsupp.ext hn))
  refine ⟨b, ?_⟩
  unfold bitE
  have key : ∀ x y : ZMod 2, x ≠ y → (x = 1 ↔ ¬ y = 1) := by decide
  by_cases h1 : bit β w' b = 1
  · rw [if_neg fun h => (key _ _ hb).1 h h1, if_pos h1]; exact zero_ne_one
  · rw [if_pos ((key _ _ hb).2 h1), if_neg h1]; exact one_ne_zero

theorem chance_val2 [CharP E 2] [Fintype E] {g : Group} {ids : Finset ℕ} {o : E}
    (hkp : 1 ≤ g.kappa)
    (hids : ∀ c ∈ ids, c < 2 ^ g.kappa ∧ (bitsOf c : ℕ → E) (g.kappa - 1) = o)
    {a a' : Tab K} (ha : On g ids a) (ha' : On g ids a') (hne : a ≠ a') :
    chance {d : Fin (g.logMsg + 6 + (g.kappa - 1)) → E |
      val2 β g o a (point d) = val2 β g o a' (point d)} ≤
      ((g.logMsg + 6 + (g.kappa - 1) : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have hin : c ∈ ids ∧ k < 2 ^ g.logMsg := by
    by_contra h
    have h' : c ∉ ids ∨ 2 ^ g.logMsg ≤ k := by
      rcases not_and_or.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (not_lt.1 h)
    exact hk (by rw [ha c k h', ha' c k h'])
  obtain ⟨b, hb⟩ := exists_bitE_ne (E := E) β hk
  have hz := chance_zero ((val2_aff β hkp o a).add (val2_aff β hkp o a'))
    ⟨glue g.logMsg (bitsOf k) (glue 6 (bitsOf b) (bitsOf c)), by
      rw [val2_bits β a b (hids c hin.1).1 (hids c hin.1).2 hkp hin.2,
        val2_bits β a' b (hids c hin.1).1 (hids c hin.1).2 hkp hin.2]
      exact fun h => hb (CharTwo.add_eq_zero.1 h)⟩
  refine (chance_mono fun d hd => ?_).trans hz
  exact CharTwo.add_eq_zero.2 hd

theorem val2_only {g : Group} {ids ids' : Finset ℕ} {o : E} {b : Tab K} (hkp : 1 ≤ g.kappa)
    (hb : ∀ c k, c ∉ ids → c ∉ ids' → b c k = 0)
    (h0 : ∀ c ∈ ids', c ∉ ids → (if c.testBit (g.kappa - 1) then o else 1 + o) = 0) (p : ℕ → E) :
    val2 β g o (only ids b) p = val2 β g o b p := by
  unfold val2
  refine sum_congr rfl fun c _ => sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
  by_cases hc : c ∈ ids
  · simp [only, hc]
  · by_cases hc' : c ∈ ids'
    · simp [sample_wcol hkp, h0 c hc' hc]
    · simp [only, hc, hb c k hc hc']

theorem list_at : ListAtStmt := by
  intro K _ _ cm g ids f hcm hJ
  let e := ids.orderEmbOfFin rfl
  have he : ∀ t, e t ∈ ids := fun t => ids.orderEmbOfFin_mem rfl t
  let φ : Tab K → Fin ids.card → K[X] := fun T t => encP g.logMsg (T (e t)) + overP g.logMsg 0 0
  have h0 : overP g.logMsg 0 (0 : ℕ → K) = 0 := by simp [overP]
  refine (Set.encard_le_encard_of_injOn (f := φ)
    (t := listOf (fun x : Fin (2 ^ (g.logMsg + g.rate)) => cm x) (2 ^ g.logMsg - 1) g.agree
      fun t x => f x (e t)) ?_ ?_).trans
    (fold_list K _ _ _ (g.agree + 1) g.agree _ _ (fun x y h => Fin.ext (hcm x.2 y.2 h))
      (by simpa using hJ) (by simp))
  · intro T hT
    refine ⟨fun t => by simpa using natDegree_encP_add_overP (Nat.zero_le _) (T (e t)) 0, ?_⟩
    refine hT.2.trans (Set.ncard_le_ncard fun x hx t => ?_)
    simp only [φ, h0, add_zero, eval_encP]
    exact hx _ (he t)
  · intro T hT T' hT' h
    funext c k
    by_cases hck : c ∉ ids ∨ 2 ^ g.logMsg ≤ k
    · rw [hT.1 c k hck, hT'.1 c k hck]
    · push Not at hck
      obtain ⟨t, rfl⟩ : c ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hck.1
      have := congrArg (coord k) (congrFun h t)
      simpa only [φ, coord_encP_add_overP (Nat.zero_le _) hck.2] using this

end Aggregate.Iop.Inner

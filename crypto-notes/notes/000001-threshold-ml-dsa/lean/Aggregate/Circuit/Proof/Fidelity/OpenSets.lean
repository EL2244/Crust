import Aggregate.Circuit.Proof.Fidelity.OpenTape
import Aggregate.Circuit.Proof.Fidelity.PathPos
import Aggregate.Inner.Proof.Opening.Alg
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields

open Classical
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

theorem sum_ids {l : List ℕ} (h : l.Pairwise (· < ·)) (g : ℕ → ℕ → E4) :
    ∑ c ∈ l.toFinset, g c #{c' ∈ l.toFinset | c' < c} = ∑ i ∈ range l.length, g (l.getD i 0) i := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    have hn : a ∉ l.toFinset := fun m => lt_irrefl a (ha a (List.mem_toFinset.1 m))
    rw [List.toFinset_cons, sum_insert hn, List.length_cons, sum_range_succ', add_comm]
    have e0 : #{c' ∈ insert a l.toFinset | c' < a} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact lt_irrefl _
      · exact (ha x (List.mem_toFinset.1 hx)).le.not_gt
    rw [e0]
    congr 1
    simp only [List.getD_cons_succ]
    rw [← ih hl fun c i => g c (i + 1)]
    refine sum_congr rfl fun c hc => ?_
    rw [filter_insert, if_pos (ha c (List.mem_toFinset.1 hc)), card_insert_of_notMem fun m =>
      hn (mem_filter.1 m).1]

theorem elem_e4' (T : Tied X φ lb) (ws : List K) : φ (elem X ws) = Ran.e4 fun l => ws.getD l 0 := by
  rw [elem, map_sum, Ran.e4, Finset.sum_range]
  exact sum_congr rfl fun i _ => by rw [map_mul, AlgHom.commutes, T.limb i i.2]

theorem pow2_pow (b : ℕ) : pow2 (2 ^ b) = 2 ^ b := by
  unfold pow2
  rcases b with _ | b
  · simp
  · have h : 0 < 2 ^ b := by positivity
    rw [if_neg (by rw [pow_succ]; omega)]
    congr 1
    rw [Nat.add_right_cancel_iff, Nat.log2_eq_iff (by rw [pow_succ]; omega), pow_succ]
    omega

variable (φ σ) in
def LowOk (r lo : List (Lc R)) : Prop :=
  TabV φ σ lo (2 ^ min r.length 4) (eqv (min r.length 4) (vals φ σ r))

variable (φ σ) in
def HighOk (loose : Bool) (i : Lc R) (r hi : List (Lc R)) : Prop :=
  if loose then hi = [i] else
    TabV φ σ hi (2 ^ (r.length - 4)) fun j => Walk.val φ σ i * eqv (r.length - 4) (drop 4 (vals φ σ r)) j

theorem spec_high (loose : Bool) (i : Lc R) (r : List (Lc R)) :
    Spec X σ (high X.O loose i r) (HighOk φ σ loose i r) := by
  cases loose
  · refine (V.eqTabScaled φ (some i) (r.drop 4)).mono fun t _ h => ?_
    simpa [HighOk, V.vals_drop'] using h
  · exact .pure fun _ => rfl

theorem hi_lo {i : Lc R} {r lo hi : List (Lc R)} (hl : LowOk φ σ r lo) (hh : HighOk φ σ false i r hi)
    {p : ℕ} (hp : p < 2 ^ r.length) : vals φ σ hi (p / pow2 lo.length) * vals φ σ lo (p % pow2 lo.length) =
      Walk.val φ σ i * eqv r.length (vals φ σ r) p := by
  rw [hl.1, pow2_pow]
  simp only [HighOk, Bool.false_eq_true, if_false] at hh
  have e : r.length = min r.length 4 + (r.length - 4) := by omega
  have h0 : 0 < 2 ^ min r.length 4 := by positivity
  have hd : p / 2 ^ min r.length 4 < 2 ^ (r.length - 4) := by
    rw [Nat.div_lt_iff_lt_mul h0, ← pow_add, add_comm, ← e]; exact hp
  rw [hh.2 _ hd, hl.2 _ (Nat.mod_lt _ h0)]
  conv_rhs => rw [e, ← Nat.div_add_mod p (2 ^ min r.length 4), eqv_split _ _ _ (Nat.mod_lt _ h0)]
  beta_reduce
  rcases le_total 4 r.length with h | h
  · rw [min_eq_right h]; ring
  · simp [Nat.sub_eq_zero_of_le h, eqv]

variable (φ σ) in
def Weighted (g : Grp) (col : List (Lc R)) (w : Option (List (Lc R))) : Prop :=
  if g.loose then ∃ t, w = some t ∧ TabV φ σ t (2 ^ g.kappa) (eqv col.length (vals φ σ col)) else w = none

theorem spec_weights (g : Grp) (col : List (Lc R)) :
    Spec X σ (weights X.O g col) (Weighted φ σ g col) := by
  unfold weights Weighted
  split_ifs
  · exact (spec_scope (V.eqFirst φ col _)).bind fun t => .pure fun _ h => ⟨t, rfl, h.2⟩
  · exact .pure fun _ => rfl

noncomputable def colSum (ids : Finset ℕ) (kappa : ℕ) (col : ℕ → E4) (w : ℕ → K) : E4 :=
  ∑ c ∈ ids, eqv kappa col c * algebraMap K E4 (w #{c' ∈ ids | c' < c})

theorem group_row {g : Grp} {l : List ℕ} {ids} (hl : Lists l ids g.kappa) (hm : l ∈ g.oracles)
    {i : Lc R} {col lo hi : List (Lc R)} {w} (hc : col.length = g.kappa) (h1 : LowOk φ σ col lo)
    (h2 : HighOk φ σ g.loose i col hi) (h3 : Weighted φ σ g col w) (cap) (row : List K) :
    φ (rowSum X σ true ⟨l.length, cap, l.headD 0, w.map fun t => l.map fun j => t.getD j []⟩ lo hi row) =
      Walk.val φ σ i * colSum ids g.kappa (vals φ σ col) fun k => row.getD k 0 := by
  obtain ⟨hs, rfl, hb⟩ := hl
  rw [colSum, sum_ids hs fun c k => eqv g.kappa (vals φ σ col) c * algebraMap K E4 (row.getD k 0), mul_sum]
  simp only [rowSum, if_true, map_sum]
  refine sum_congr rfl fun c hc' => ?_
  have hc' := mem_range.1 hc'
  have hlt : l.getD c 0 < 2 ^ g.kappa := hb _ (by rw [List.getD_eq_getElem _ _ hc']; exact List.getElem_mem _)
  unfold Weighted at h3
  cases hg : g.loose
  · rw [hg] at h2 h3
    simp only [Bool.false_eq_true, if_false] at h3
    subst h3
    have : l = List.range' (l.headD 0) l.length := by
      simp only [Grp.loose, List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
        beq_iff_eq] at hg
      exact (hg l hm).1
    have e : l.getD c 0 = l.headD 0 + c := by
      conv_lhs => rw [this]
      rw [List.getD_eq_getElem _ _ (by simpa using hc')]; simp
    simp only [Option.map_none, map_mul, AlgHom.commutes, V.map_evs]
    rw [← e, hi_lo h1 h2 (hc ▸ hlt), hc]; ring
  · rw [hg] at h2 h3
    obtain ⟨t, rfl, ht⟩ := h3
    obtain rfl : hi = [i] := h2
    simp only [Option.map_some, map_mul, AlgHom.commutes, V.map_evs, V.vals_cons_zero]
    rw [V.vals_map φ _ _ _ hc', V.val_getD, ← List.getD_eq_getElem _ 0 hc', ht.2 _ hlt, hc]; ring

theorem level_row (T : Tied X φ lb) {i : Lc R} {r lo hi : List (Lc R)} (h1 : LowOk φ σ r lo)
    (h2 : HighOk φ σ false i r hi) (cap) (row : List K) :
    φ (rowSum X σ false ⟨4 * 2 ^ r.length, cap, 0, none⟩ lo hi row) =
      Walk.val φ σ i * Open.ext r.length (fun j => Ran.e4 fun l => row.getD (4 * j + l) 0) (vals φ σ r) := by
  simp only [rowSum, Bool.false_eq_true, if_false, map_sum, map_mul, V.map_evs]
  rw [show (4 * 2 ^ r.length + 3) / 4 = 2 ^ r.length by omega, Open.ext, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [hi_lo h1 h2 (mem_range.1 hj), elem_e4' T]
  have : (fun l : Fin 4 => ((row.drop (4 * j)).take 4).getD l 0) = fun l : Fin 4 => row.getD (4 * j + l) 0 := by
    funext l
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [this]; ring

noncomputable def rowAt (σ : ℕ → K) (qs : List (Qv R)) (i j : ℕ) : List K :=
  ((qs.getD j {}).rows.getD i []).map (vk σ)

variable (X φ σ) in
def Checked (salt : ℕ → Lc R) (s : QuerySet R) (c : Open.Code) (q : List (Lc R)) (g u : E4)
    (y : ℕ → E4) (r : Lc R × List (List (Lc R)) × List (Qv R)) (xs : ℕ → ℕ) : Prop :=
  r.2.1.length = c.queries ∧ r.2.2.length = c.queries ∧
  (∀ j < c.queries, xs j < 2 ^ s.depth ∧ spelled σ (r.2.2.getD j {}).bits = xs j ∧
    Fields X σ (r.2.1.getD j []) (xs j) ∧ ∀ i : Fin s.trees.length,
      (rowAt σ r.2.2 i j).length = s.trees[i].wd ∧ ((∃ f, xs j = c.pos j f) →
        Opens X (fun l => vk σ (salt l)) (vk σ s.tag) s.dl s.dn s.steps
          (s.trees[i].cap.map (List.map (vk σ))) (xs j) (rowAt σ r.2.2 i j)
          (((r.2.2.getD j {}).kids.getD i []).map (List.map (vk σ))))) ∧
  Walk.val φ σ r.1 = (List.range c.queries).foldl (fun a j => g * a +
    (∏ b ∈ range c.n, (vals φ σ q b + algebraMap K E4 (cm (xs j >>> b))) + y j)) u

theorem map_fold (f : R → ℕ → R) (g : E4 → ℕ → E4) (l : List ℕ) (a : R)
    (h : ∀ a, ∀ j ∈ l, φ (f a j) = g (φ a) j) : φ (l.foldl f a) = l.foldl g (φ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ fun a i hi => h a i (List.mem_cons_of_mem _ hi),
      h a j List.mem_cons_self]

theorem spec_checked (HQ : QueryClaim X σ) (HP : PathClaims X σ) (salt) {basis : List ℕ}
    (hb : ∀ x < 2 ^ 32, omega X basis x = cm x) (s : QuerySet R) (c : Open.Code) (hn : s.n = c.n)
    (hd : s.depth = c.n + c.rate) (hf : s.fam = c.queries.bitIndices.reverse) (h32 : c.n + c.rate ≤ 32)
    (lo hi q : List (Lc R)) (g u : Lc R) :
    Spec X σ (checkQueries X.O salt basis s lo hi q g u) fun r => ∃ xs, Checked X φ σ salt s c q
      (Walk.val φ σ g) (Walk.val φ σ u) (fun j => ∑ i : Fin s.trees.length,
        φ (rowSum X σ s.words s.trees[i] lo hi (rowAt σ r.2.2 i j))) r xs := by
  refine (HQ salt basis s lo hi q g u).mono fun r _ h => ?_
  obtain ⟨-, -, h1, h2, xs, hx, hu⟩ := h
  have ht : (Paths.strata s.fam).length = c.queries := by rw [hf, strata_count]
  rw [ht] at h1 h2 hx hu
  refine ⟨xs, h1, h2, fun j hj => ⟨(hx j hj).1, HP.spelled _ _ _ (hx j hj).1 (hx j hj).2.1, (hx j hj).2.2.1,
    fun i => ⟨((hx j hj).2.2.2 i).1, fun ⟨f, e⟩ => ((hx j hj).2.2.2 i).2.2 ?_⟩⟩, ?_⟩
  · rw [e, hf, hd]; exact ((pos_all.2.2.1 c).2 j hj f).2
  · rw [Walk.val, hu]
    refine map_fold _ _ _ _ fun a j hj => ?_
    have : xs j < 2 ^ 32 := (hx j (List.mem_range.1 hj)).1.trans_le
      (Nat.pow_le_pow_right (by norm_num) (hd ▸ h32))
    simp only [map_add, map_mul, map_prod, map_sum, AlgHom.commutes, V.map_evs, V.map_ev, hn, add_assoc]
    congr 2
    exact prod_congr rfl fun b _ => by rw [hb _ ((Nat.shiftRight_le _ _).trans_lt this)]

theorem pos_of_bound (L : Laws X lb) {words : List (Lc R)} {fields : List (List (Lc R))}
    {widths fixed : List ℕ} {xs : ℕ → ℕ}
    (hb : words.length = (fields.length + 2) / 3 ∧ widths.length = fields.length ∧
      fixed.length = fields.length ∧ (∀ w ∈ widths, w ≤ 21) ∧
      ∃ iw : ℕ → ℕ, (∀ a < words.length, Holds X σ (words.getD a []) (iw a)) ∧
      ∀ xs : ℕ → ℕ, (∀ q < fields.length, Fields X σ (fields.getD q []) (xs q)) →
        ∀ q < fields.length, xs q =
          iw (q % words.length) / 2 ^ (21 * (q / words.length)) % 2 ^ widths.getD q 0 + fixed.getD q 0)
    (hF : ∀ q < fields.length, Fields X σ (fields.getD q []) (xs q)) (c : Open.Code) {q j : ℕ}
    (hj : j < c.queries) (hq : q < fields.length)
    (hw : widths.getD q 0 = (freeBits (c.n + c.rate) c.queries.bitIndices.reverse).getD j 0)
    (hx : fixed.getD q 0 = (fixedBits (c.n + c.rate) c.queries.bitIndices.reverse).getD j 0) :
    xs q = c.pos j (fldOf X σ words fields.length q) := by
  obtain ⟨h1, h2, -, h21, iw, hiw, h⟩ := hb
  have hw21 : widths.getD q 0 ≤ 21 := h21 _ (by
    rw [List.getD_eq_getElem _ _ (h2 ▸ hq)]; exact List.getElem_mem _)
  have ha := hiw (q % words.length) (Nat.mod_lt _ (by omega))
  rw [h xs hF q hq, ((pos_all.2.2.1 c).2 j hj _).1, ← hw, ← hx, fldOf, if_pos hq, ← h1, vk_eq ha.2,
    number_wd L ha.1, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw21)]

end Aggregate.Iop.Fidelity.Opening

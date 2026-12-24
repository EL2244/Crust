import Refine.Seed.Statement.Open
import Refine.Seed.Proof.Vectors
import Refine.Seed.Proof.Pack
import Seed.Proof.UniqueAlg
import Seed.Proof.Dealing.Basic

/-! # What the decoder's results mean

Interpolation through distinct senders is the model's, and it reproduces each polynomial of low degree. An accepted
set lies on one polynomial in each column, since that holds for the columns passed and stays true when senders drop.
Gauss-Jordan elimination finds a solution of each system that has one, so Berlekamp and Welch's method finds the true
polynomial of a column while few senders lie, and the decoder then keeps all true senders. -/

namespace Refine.Seed.Proof

open Refine.Seed Finset Polynomial

namespace Dec

/-! ## Interpolation -/

theorem sum_zipWith_fin {α β : Type} (f : α → β → F) (l1 : List α) (l2 : List β) (h : l1.length = l2.length) :
    (List.zipWith f l1 l2).sum = ∑ k : Fin l2.length, f (l1[k.val]'(by rw [h]; exact k.isLt)) l2[k.val] := by
  have hz : List.zipWith f l1 l2 = List.ofFn fun k : Fin l2.length =>
      f (l1[k.val]'(by rw [h]; exact k.isLt)) l2[k.val] := by
    apply List.ext_getElem
    · simp [h]
    · intro n h1 h2
      simp
  rw [hz, List.sum_ofFn]

/-- Distinct places of senders. -/
def Good (xs : List F) (act : List ℕ) : Prop := act.Nodup ∧ ∀ i ∈ act, i < xs.length

theorem Good.sublist {xs : List F} {act act' : List ℕ} (h : Good xs act) (s : act'.Sublist act) : Good xs act' :=
  ⟨h.1.sublist s, fun i hi => h.2 i (s.subset hi)⟩

theorem good_range (xs : List F) : Good xs (List.range xs.length) :=
  ⟨List.nodup_range, fun _ hi => List.mem_range.1 hi⟩

theorem Good.length_le {xs : List F} {act : List ℕ} (h : Good xs act) : act.length ≤ xs.length := by
  have := (List.subperm_of_subset h.1 fun i hi => List.mem_range.2 (h.2 i hi)).length_le
  simpa using this

theorem nodup_pts {xs : List F} {base : List ℕ} (hx : xs.Nodup) (hb : Good xs base) :
    (base.map (xs.getD · 0)).Nodup := by
  refine hb.1.map_on fun a ha b hb' e => ?_
  have ha' := hb.2 a ha
  have hb'' := hb.2 b hb'
  simp only [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb''] at e
  exact (List.Nodup.getElem_inj_iff hx).1 e

theorem card_points {xs : List F} {act : List ℕ} (hx : xs.Nodup) (h : Good xs act) :
    #(pointsOf xs act) = act.length := by
  rw [pointsOf, List.toFinset_card_of_nodup (nodup_pts hx h), List.length_map]

theorem mem_points {xs : List F} {act : List ℕ} {j : F} : j ∈ pointsOf xs act ↔ ∃ i ∈ act, xs.getD i 0 = j := by
  simp only [pointsOf, List.mem_toFinset, List.mem_map]

theorem sent_at {xs : List F} (hx : xs.Nodup) (rows : List (List F)) (c i : ℕ) (hi : i < xs.length) :
    sent xs rows c (xs.getD i 0) = cell rows i c := by
  unfold sent
  rw [List.getD_eq_getElem _ _ hi, hx.idxOf_getElem]

theorem interp_through {xs : List F} (hx : xs.Nodup) (rows : List (List F)) {base : List ℕ} (hb : Good xs base)
    (x : F) (c : ℕ) : interp xs rows base x c = _root_.Seed.through (pointsOf xs base) (sent xs rows c) x := by
  have hn := nodup_pts hx hb
  have hl : (lagrange (base.map (xs.getD · 0)) x).length = base.length := by simp [lagrange]
  rw [interp, sum_zipWith_fin _ _ _ hl, pointsOf, ← lagrange_through _ hn (sent xs rows c) x]
  have hlen : (base.map (xs.getD · 0)).length = base.length := by simp
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k => ?_
  simp only [smul_eq_mul, finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_map]
  rw [getElem!_pos _ _ (by rw [hl]; exact k.isLt), sent_at hx rows c _ (hb.2 _ (List.getElem_mem _))]

theorem through_eval (J : Finset F) (y : F → F) (x : F) :
    _root_.Seed.through J y x = (Lagrange.interpolate J id y).eval x := by
  rw [_root_.Seed.through, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  have := _root_.Seed.Uq.weight_eq J i x
  rw [eval_mul, eval_C, smul_eq_mul, mul_comm]
  congr 1
  convert this

/-- The senders of act lie on P in column c. -/
def On (xs : List F) (rows : List (List F)) (P : F[X]) (act : List ℕ) (c : ℕ) : Prop :=
  ∀ i ∈ act, P.eval (xs.getD i 0) = cell rows i c

theorem on_iff {xs : List F} (hx : xs.Nodup) (rows : List (List F)) {act : List ℕ} (h : Good xs act) (P : F[X])
    (c : ℕ) : On xs rows P act c ↔ ∀ j ∈ pointsOf xs act, P.eval j = sent xs rows c j := by
  constructor
  · intro ho j hj
    obtain ⟨i, hi, rfl⟩ := mem_points.1 hj
    rw [sent_at hx rows c i (h.2 i hi), ho i hi]
  · intro ho i hi
    rw [← sent_at hx rows c i (h.2 i hi)]
    exact ho _ (mem_points.2 ⟨i, hi, rfl⟩)

theorem interp_of_on {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {base : List ℕ} (hb : Good xs base)
    {P : F[X]} {c : ℕ} (hd : P.natDegree < base.length) (ho : On xs rows P base c) (x : F) :
    interp xs rows base x c = P.eval x := by
  rw [interp_through hx rows hb, through_eval]
  congr 1
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ((on_iff hx rows hb P c).1 ho)
  rw [card_points hx hb]
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast hd)

theorem exists_interp {xs : List F} (hx : xs.Nodup) (rows : List (List F)) {base : List ℕ} (hb : Good xs base)
    {d : ℕ} (hd : base.length ≤ d + 1) (c : ℕ) :
    ∃ P : F[X], P.natDegree ≤ d ∧ On xs rows P base c ∧ ∀ x, interp xs rows base x c = P.eval x := by
  refine ⟨Lagrange.interpolate (pointsOf xs base) id (sent xs rows c), ?_, ?_, fun x => ?_⟩
  · have h := Lagrange.degree_interpolate_lt (s := pointsOf xs base) (v := id) (sent xs rows c) (Set.injOn_id _)
    rw [card_points hx hb] at h
    by_cases h0 : Lagrange.interpolate (pointsOf xs base) id (sent xs rows c) = 0
    · rw [h0]; simp
    · have := (natDegree_lt_iff_degree_lt h0).2 h
      omega
  · exact (on_iff hx rows hb _ c).2 fun j hj =>
      Lagrange.eval_interpolate_at_node (v := id) (sent xs rows c) (Set.injOn_id _) hj
  · rw [interp_through hx rows hb, through_eval]

/-! ## Soundness -/

theorem misfit_none {d : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ} (h : Good xs act)
    {a n : ℕ} (hm : misfitAt d xs rows act a n = none) {c : ℕ} (h1 : a ≤ c) (h2 : c < a + n) :
    ∃ P : F[X], P.natDegree ≤ d ∧ On xs rows P act c := by
  obtain ⟨P, hP, ho, he⟩ := exists_interp hx rows (h.sublist (List.take_sublist (d + 1) act)) (d := d)
    (by simp) c
  refine ⟨P, hP, fun i hi => ?_⟩
  rw [← List.take_append_drop (d + 1) act, List.mem_append] at hi
  rcases hi with hi | hi
  · exact ho i hi
  · have := List.findSome?_eq_none_iff.1 hm i hi
    have := List.find?_eq_none.1 this c (List.mem_range'_1.2 ⟨h1, h2⟩)
    rw [← he]
    simpa using this

theorem from_sound {d need : ℕ} {xs : List F} (hx : xs.Nodup) (rows : List (List F)) (len : ℕ) (act : List ℕ)
    (a : ℕ) : Good xs act → (∀ c < a, ∃ P : F[X], P.natDegree ≤ d ∧ On xs rows P act c) →
      ∀ out ∈ agreeFrom d need xs rows len act a, out.Sublist act ∧ need ≤ out.length ∧
        ∀ c < len, ∃ P : F[X], P.natDegree ≤ d ∧ On xs rows P out c := by
  induction act, a using agreeFrom.induct d need xs rows len with
  | case1 act a h => intro _ _ out ho; rw [agreeFrom.eq_1, if_pos h] at ho; simp at ho
  | case2 act a h1 h2 hm ih =>
    intro hg hp out ho
    rw [agreeFrom.eq_1, if_neg h1, if_pos h2, hm] at ho
    refine ih hg (fun c hc => ?_) out ho
    by_cases hca : c < a
    · exact hp c hca
    · exact misfit_none hx hg hm (by omega) hc
  | case3 act a h1 h2 c hm hk ih =>
    intro hg hp out ho
    rw [agreeFrom.eq_1, if_neg h1, if_pos h2, hm] at ho
    simp only [if_pos hk] at ho
    have hs : (keptAt d xs rows act c).Sublist act := List.filter_sublist
    obtain ⟨o1, o2⟩ := ih (hg.sublist hs) (fun c' hc' => by
      obtain ⟨P, hP, ho⟩ := hp c' hc'
      exact ⟨P, hP, fun i hi => ho i (hs.subset hi)⟩) out ho
    exact ⟨o1.trans hs, o2⟩
  | case4 act a h1 h2 c hm hk =>
    intro _ _ out ho
    rw [agreeFrom.eq_1, if_neg h1, if_pos h2, hm] at ho
    simp [hk] at ho
  | case5 act a h1 h2 =>
    intro _ hp out ho
    rw [agreeFrom.eq_1, if_neg h1, if_neg h2] at ho
    obtain rfl : act = out := by simpa using ho
    exact ⟨List.Sublist.refl _, by omega, fun c hc => hp c (by omega)⟩

theorem valueAt_of_on {d : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ} (h : Good xs act)
    (hl : d < act.length) {P : F[X]} {c : ℕ} (hd : P.natDegree ≤ d) (ho : On xs rows P act c) (x : F) :
    interp xs rows (act.take (d + 1)) x c = P.eval x :=
  interp_of_on hx (h.sublist (List.take_sublist _ _)) (by simp; omega)
    (fun i hi => ho i ((List.take_sublist _ _).subset hi)) x

end Dec

open Dec in
theorem interpolates : Interpolates := fun _ rows _ x c hx hb hi => interp_through hx rows ⟨hb, hi⟩ x c

open Dec in
theorem agreed_sound : AgreedSound := by
  intro d need len xs rows hx hd act ha
  obtain ⟨hs, hn, hc⟩ := from_sound hx rows len _ 0 (good_range xs) (fun c hc => absurd hc (by omega)) act ha
  have hg := (good_range xs).sublist hs
  refine ⟨hs, by rw [card_points hx hg]; exact hn, fun c hlt => ⟨?_, fun Q hQ he x => ?_⟩⟩
  · obtain ⟨P, hP, ho⟩ := hc c hlt
    exact ⟨P, hP, (on_iff hx rows hg P c).1 ho⟩
  · rw [valueAt, List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_range]
    exact valueAt_of_on hx hg (by omega) hQ ((on_iff hx rows hg Q c).2 he) x

namespace Dec

/-! ## Gauss-Jordan elimination -/

/-- How far row j of M misses its right side at s. -/
def miss (n : ℕ) (M : ℕ → ℕ → F) (j : ℕ) (s : ℕ → F) : F := ∑ k ∈ range n, M j k * s k - M j n
/-- s solves the h rows of M in n unknowns. -/
def Solves (n h : ℕ) (M : ℕ → ℕ → F) (s : ℕ → F) : Prop := ∀ j < h, miss n M j s = 0

/-- The state after the columns below c: each pivot column is a unit vector, the rows without a pivot are zero in these
columns, and the solutions are those of M0. -/
structure Echelon (n h c : ℕ) (M0 M : ℕ → ℕ → F) (piv : List ℕ) : Prop where
  le : piv.length ≤ h
  lt : ∀ p ∈ piv, p < c
  nodup : piv.Nodup
  unit : ∀ r (hr : r < piv.length), ∀ j < h, M j piv[r] = if j = r then 1 else 0
  zero : ∀ j, piv.length ≤ j → j < h → ∀ k < c, M j k = 0
  sol : ∀ s, Solves n h M s ↔ Solves n h M0 s

theorem Echelon.skip {n h c : ℕ} {M0 M : ℕ → ℕ → F} {piv : List ℕ} (R : Echelon n h c M0 M piv)
    (hz : ∀ j, piv.length ≤ j → j < h → M j c = 0) : Echelon n h (c + 1) M0 M piv :=
  ⟨R.le, fun p hp => (R.lt p hp).trans (by omega), R.nodup, R.unit, fun j h1 h2 k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact R.zero j h1 h2 k hk
    · exact hz j h1 h2, R.sol⟩

theorem Echelon.step {n h c i : ℕ} {M0 M M' : ℕ → ℕ → F} {piv : List ℕ} (R : Echelon n h c M0 M piv)
    (hc : c < n) (h1 : piv.length ≤ i) (h2 : i < h) (hne : M i c ≠ 0)
    (hM : ∀ j < h, ∀ k ≤ n, M' j k = if j = piv.length then M i k * (M i c)⁻¹ else
      M (if j = i then piv.length else j) k - M (if j = i then piv.length else j) c * (M i k * (M i c)⁻¹)) :
    Echelon n h (c + 1) M0 M' (piv ++ [c]) := by
  have hone : M i c * (M i c)⁻¹ = 1 := mul_inv_cancel₀ hne
  have hcol : ∀ j < h, M' j c = if j = piv.length then 1 else 0 := fun j hj => by
    rw [hM j hj c hc.le, hone]
    split_ifs <;> simp
  have hσ : ∀ j < h, (if j = i then piv.length else j) < h := fun j hj => by split_ifs <;> omega
  have hmiss : ∀ j < h, ∀ s, miss n M' j s = if j = piv.length then miss n M i s * (M i c)⁻¹ else
      miss n M (if j = i then piv.length else j) s -
        M (if j = i then piv.length else j) c * (miss n M i s * (M i c)⁻¹) := fun j hj s => by
    unfold miss
    rw [sum_congr rfl fun k hk => by rw [hM j hj k (mem_range.1 hk).le], hM j hj n le_rfl]
    by_cases e : j = piv.length
    · simp only [if_pos e]
      rw [sub_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    · simp only [if_neg e]
      rw [sub_mul (∑ k ∈ range n, M i k * s k), sum_mul, mul_sub, mul_sum]
      rw [sum_congr rfl fun k _ => (by ring : (M (if j = i then piv.length else j) k -
        M (if j = i then piv.length else j) c * (M i k * (M i c)⁻¹)) * s k =
        M (if j = i then piv.length else j) k * s k -
          M (if j = i then piv.length else j) c * (M i k * s k * (M i c)⁻¹)), sum_sub_distrib]
      ring
  refine ⟨by simp; omega, fun p hp => ?_, ?_, fun r hr j hj => ?_, fun j h3 h4 k hk => ?_, fun s => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (R.lt p hp).trans (by omega)
    · simp at hp; omega
  · refine List.nodup_append.2 ⟨R.nodup, by simp, fun a ha b hb => ?_⟩
    have := R.lt a ha
    simp at hb; omega
  · by_cases e : r < piv.length
    · rw [List.getElem_append_left e]
      have hp := R.lt _ (List.getElem_mem e)
      rw [hM j hj _ (by omega), R.zero i h1 h2 _ hp, R.unit r e _ (hσ j hj)]
      by_cases e1 : j = piv.length
      · rw [if_pos e1, if_neg (by omega)]; simp
      · rw [if_neg e1]
        by_cases e2 : j = i
        · rw [if_pos e2, if_neg (by omega), if_neg (by omega)]; simp
        · rw [if_neg e2]; simp
    · have e' : r = piv.length := by simp at hr; omega
      subst e'
      rw [List.getElem_append_right le_rfl]
      simpa using hcol j hj
  · simp only [List.length_append, List.length_singleton] at h3
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hM j h4 k (by omega), if_neg (by omega), R.zero i h1 h2 k hk,
        R.zero _ (by split_ifs <;> omega) (hσ j h4) k hk]
      simp
    · rw [hcol j h4, if_neg (by omega)]
  · rw [← R.sol s]
    constructor
    · intro hs
      have hi : miss n M i s = 0 := by
        have := hs piv.length (by omega)
        rw [hmiss _ (by omega), if_pos rfl] at this
        exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero hne)
      intro t ht
      by_cases e : t = i
      · rw [e, hi]
      by_cases e1 : t = piv.length
      · have := hs i h2
        rw [hmiss _ h2, if_neg (by omega), if_pos rfl, hi] at this
        simpa [e1] using this
      · have := hs t ht
        rw [hmiss _ ht, if_neg e1, if_neg e, hi] at this
        simpa using this
    · intro hs j hj
      rw [hmiss j hj, hs i h2, hs _ (hσ j hj)]
      simp

theorem Echelon.solves {n h : ℕ} {M0 M : ℕ → ℕ → F} {piv : List ℕ} (R : Echelon n h n M0 M piv)
    {s0 : ℕ → F} (h0 : Solves n h M0 s0) : Solves n h M0 fun k => ((piv.idxOf? k).map (M · n)).getD 0 := by
  rw [← R.sol]
  have h1 := (R.sol s0).2 h0
  intro j hj
  unfold miss
  beta_reduce
  by_cases e : j < piv.length
  · rw [sum_eq_single piv[j]]
    · have : piv.idxOf? piv[j] = some j := List.idxOf?_eq_some_iff.2 ⟨e, rfl, fun t ht he => by
        have := (List.Nodup.getElem_inj_iff R.nodup).1 he
        omega⟩
      rw [this, R.unit j e j hj]
      simp
    · intro k _ hk
      cases hi : piv.idxOf? k with
      | none => simp
      | some r =>
        obtain ⟨hr, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hi
        rw [R.unit r hr j hj, if_neg (fun e => hk (by subst e; rfl))]
        simp
    · intro hk
      exact absurd (mem_range.2 (R.lt _ (List.getElem_mem e))) hk
  · have hz : ∀ s : ℕ → F, ∑ k ∈ range n, M j k * s k = 0 := fun s =>
      sum_eq_zero fun k hk => by rw [R.zero j (by omega) hj k (mem_range.1 hk), zero_mul]
    have := h1 j hj
    unfold miss at this
    rw [hz] at this ⊢
    exact this

theorem getD_mapIdx {α : Type} (l : List α) (g : ℕ → α → α) (k : ℕ) (z : α) (hk : k < l.length) :
    (l.mapIdx g).getD k z = g k (l.getD k z) := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem eliminate_step {n c : ℕ} (hc : c < n) {M0 : ℕ → ℕ → F} (st : List (List F) × List ℕ) {h : ℕ}
    (hh : st.1.length = h) (hw : ∀ row ∈ st.1, row.length = n + 1) (R : Echelon n h c M0 (cell st.1) st.2) :
    (eliminate st c).1.length = h ∧ (∀ row ∈ (eliminate st c).1, row.length = n + 1) ∧
      Echelon n h (c + 1) M0 (cell (eliminate st c).1) (eliminate st c).2 := by
  obtain ⟨m, piv⟩ := st
  simp only at hh hw R
  have hrow : ∀ j < h, (m.getD j []).length = n + 1 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hw _ (List.getElem_mem _)
  unfold eliminate
  cases hp : pivotAt m piv.length c with
  | none =>
    refine ⟨hh, hw, R.skip fun j h1 h2 => ?_⟩
    have := List.find?_eq_none.1 hp j (List.mem_range'_1.2 ⟨h1, by omega⟩)
    simpa using this
  | some i =>
    have hi := List.mem_range'_1.1 (List.mem_of_find?_eq_some hp)
    have hne : cell m i c ≠ 0 := by simpa using List.find?_some hp
    have hle := R.le
    have h2 : i < h := by omega
    simp only
    set top := scaleFrom (m.getD i []) (cell m i c)⁻¹ c with htop
    set m1 := (m.set i (m.getD piv.length [])).set piv.length top with hm1
    have htl : top.length = n + 1 := by rw [htop, scaleFrom, List.length_mapIdx, hrow i h2]
    have htk : ∀ k ≤ n, top.getD k 0 = cell m i k * (cell m i c)⁻¹ := fun k hk => by
      rw [htop, scaleFrom, getD_mapIdx _ _ _ _ (by rw [hrow i h2]; omega)]
      split_ifs with e
      · rfl
      · have := R.zero i hi.1 h2 k (by omega)
        unfold cell at this ⊢
        rw [this, zero_mul]
    have hl1 : m1.length = h := by simp [hm1, hh]
    have hget : ∀ j < h, m1.getD j [] = if j = piv.length then top else m.getD (if j = i then piv.length else j) [] :=
      fun j hj => by
        rw [hm1]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
        by_cases e1 : j = piv.length
        · simp [e1, show piv.length < m.length by omega]
        · by_cases e2 : j = i
          · simp [e2, show i < m.length by omega, show ¬ piv.length = i by omega, show ¬ i = piv.length by omega]
          · simp [e1, e2, Ne.symm e1, Ne.symm e2]
    have hσ : ∀ j < h, (if j = i then piv.length else j) < h := fun j hj => by split_ifs <;> omega
    have hl2 : ∀ j < h, (m1.getD j []).length = n + 1 := fun j hj => by
      rw [hget j hj]
      split_ifs
      · exact htl
      · exact hrow _ (by omega)
      · exact hrow _ hj
    refine ⟨by simp [clearRows, hl1], fun row hr => ?_, R.step hc hi.1 h2 hne fun j hj k hk => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj' : j < h := by simpa [clearRows, hl1] using hj
      have := hl2 j hj'
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      simp only [clearRows, List.getElem_mapIdx]
      split_ifs
      · exact this
      · simp [subtractFrom, this]
    · unfold cell
      rw [clearRows, getD_mapIdx _ _ _ _ (by omega)]
      by_cases e : j = piv.length
      · rw [if_pos e, if_pos e, hget j hj, if_pos e, htk k hk]
        rfl
      · rw [if_neg e, if_neg e, subtractFrom, getD_mapIdx _ _ _ _ (by rw [hl2 j hj]; omega), hget j hj, if_neg e,
          htk k hk]
        split_ifs with e1 e2 e2
        · rfl
        · rfl
        all_goals
          have := R.zero i hi.1 h2 k (by omega)
          unfold cell at this
          rw [this]
          simp

theorem solveRows_solves {n : ℕ} (m : List (List F)) (hw : ∀ row ∈ m, row.length = n + 1) {s0 : ℕ → F}
    (h0 : Solves n m.length (cell m) s0) : Solves n m.length (cell m) fun k => (solveRows m n).getD k 0 := by
  have key : ∀ c ≤ n, ((List.range c).foldl eliminate (m, [])).1.length = m.length ∧
      (∀ row ∈ ((List.range c).foldl eliminate (m, [])).1, row.length = n + 1) ∧
      Echelon n m.length c (cell m) (cell ((List.range c).foldl eliminate (m, [])).1)
        ((List.range c).foldl eliminate (m, [])).2 := by
    intro c
    induction c with
    | zero =>
      intro _
      exact ⟨rfl, hw, by simp, by simp, by simp, fun r hr => by simp at hr, fun _ _ _ k hk => by omega,
        fun _ => Iff.rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨a, b, R⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      exact eliminate_step (by omega) _ a b R
  have h1 := (key n le_rfl).2.2.solves h0
  intro j hj
  refine Eq.trans ?_ (h1 j hj)
  unfold miss
  congr 1
  refine sum_congr rfl fun k hk => ?_
  congr 1
  beta_reduce
  rw [solveRows, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

end Dec

namespace Dec

/-! ## The method of Berlekamp and Welch -/

theorem equation_length (d e : ℕ) (x y : F) : (equationOf d e x y).length = d + 2 * e + 1 + 1 := by
  simp [equationOf]; omega

/-- One sender's row says Q(x) = y E(x), for Q and E read from s. -/
theorem equation_miss (d e : ℕ) (x y : F) (s : ℕ → F) :
    ∑ k ∈ range (d + 2 * e + 1), (equationOf d e x y).getD k 0 * s k - (equationOf d e x y).getD (d + 2 * e + 1) 0 =
      ∑ k ∈ range (d + e + 1), s k * x ^ k - y * (x ^ e + ∑ k ∈ range e, s (d + e + 1 + k) * x ^ k) := by
  have h1 : ∀ k < d + e + 1, (equationOf d e x y).getD k 0 = x ^ k := fun k hk => by
    simp [equationOf, List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]
  have h2 : ∀ k < e, (equationOf d e x y).getD (d + e + 1 + k) 0 = -(y * x ^ k) := fun k hk => by
    simp [equationOf, List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hk]
  have h3 : (equationOf d e x y).getD (d + 2 * e + 1) 0 = y * x ^ e := by
    rw [equationOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    have : d + 2 * e + 1 - ((List.range (d + e + 1)).map (x ^ ·) ++
      (List.range e).map (fun k => -(y * x ^ k))).length = 0 := by simp; omega
    rw [this]
    simp
  rw [h3, show d + 2 * e + 1 = d + e + 1 + e by omega, sum_range_add,
    sum_congr rfl fun k hk => by rw [h1 k (mem_range.1 hk)],
    sum_congr (s₁ := range e) rfl fun k hk => by rw [h2 k (mem_range.1 hk)], mul_add, mul_sum]
  rw [sum_congr (s₁ := range (d + e + 1)) rfl fun k _ => mul_comm (x ^ k) (s k),
    sum_congr (s₁ := range e) rfl fun k _ =>
      (by ring : -(y * x ^ k) * s (d + e + 1 + k) = -(y * (s (d + e + 1 + k) * x ^ k))), sum_neg_distrib]
  ring

theorem locator_eq (d e : ℕ) (sol : List F) (x : F) :
    locatorAt d e sol x = x ^ e + ∑ k ∈ range e, sol.getD (d + e + 1 + k) 0 * x ^ k := by
  have key : ∀ t ≤ e, (List.range t).foldl (fun v k => v * x + sol.getD (d + 2 * e - k) 0) 1 =
      x ^ t + ∑ k ∈ range t, sol.getD (d + 2 * e + 1 - t + k) 0 * x ^ k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, ih (by omega), sum_range_succ', List.foldl_cons, List.foldl_nil,
        add_mul, sum_mul, show d + 2 * e + 1 - (t + 1) + 0 = d + 2 * e - t by omega]
      have : ∑ k ∈ range t, sol.getD (d + 2 * e + 1 - t + k) 0 * x ^ k * x =
          ∑ k ∈ range t, sol.getD (d + 2 * e + 1 - (t + 1) + (k + 1)) 0 * x ^ (k + 1) :=
        sum_congr rfl fun k _ => by
          rw [show d + 2 * e + 1 - (t + 1) + (k + 1) = d + 2 * e + 1 - t + k by omega]
          ring
      rw [this]
      ring
  rw [locatorAt, key e le_rfl, show d + 2 * e + 1 - e = d + e + 1 by omega]

theorem exists_locator (T : Finset F) {e : ℕ} (h : #T ≤ e) :
    ∃ E : F[X], E.Monic ∧ E.natDegree = e ∧ ∀ t ∈ T, E.eval t = 0 := by
  have hm : (∏ t ∈ T, (X - C t) : F[X]).Monic := monic_prod_X_sub_C _ _
  refine ⟨(∏ t ∈ T, (X - C t)) * X ^ (e - #T), hm.mul (monic_X_pow _), ?_, fun t ht => ?_⟩
  · rw [hm.natDegree_mul (monic_X_pow _), natDegree_X_pow, natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C t]
    simp
    omega
  · rw [eval_mul, eval_prod, prod_eq_zero ht (by simp), zero_mul]

theorem cell_system (d e : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (c j : ℕ) (hj : j < act.length)
    (k : ℕ) : cell (act.map fun i => equationOf d e (xs.getD i 0) (cell rows i c)) j k =
      (equationOf d e (xs.getD act[j] 0) (cell rows act[j] c)).getD k 0 := by
  rw [cell, List.getD_eq_getElem _ [] (by simpa using hj), List.getElem_map]

theorem solves_iff (d e : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (c : ℕ) (s : ℕ → F) :
    Solves (d + 2 * e + 1) (act.map fun i => equationOf d e (xs.getD i 0) (cell rows i c)).length
      (cell (act.map fun i => equationOf d e (xs.getD i 0) (cell rows i c))) s ↔
    ∀ i ∈ act, ∑ k ∈ range (d + e + 1), s k * xs.getD i 0 ^ k =
      cell rows i c * (xs.getD i 0 ^ e + ∑ k ∈ range e, s (d + e + 1 + k) * xs.getD i 0 ^ k) := by
  unfold Solves miss
  rw [List.length_map]
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have := h j hj
    simp only [cell_system d e xs rows act c j hj] at this
    rwa [equation_miss, sub_eq_zero] at this
  · intro h j hj
    simp only [cell_system d e xs rows act c j hj]
    rw [equation_miss, sub_eq_zero]
    exact h _ (List.getElem_mem hj)

theorem exists_poly (n : ℕ) (g : ℕ → F) :
    ∃ Q : F[X], Q.degree < n ∧ ∀ x, Q.eval x = ∑ k ∈ range n, g k * x ^ k := by
  refine ⟨∑ k : Fin n, C (g k) * X ^ (k : ℕ), degree_sum_fin_lt _, fun x => ?_⟩
  rw [eval_finsetSum, ← Fin.sum_univ_eq_sum_range (fun k => g k * x ^ k)]
  simp

/-- With at most e senders off P, the system has a solution: E vanishes at those senders, and Q is P E. -/
theorem system_solvable {d e : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ}
    (hg : Good xs act) {P : F[X]} (hP : P.natDegree ≤ d) (c : ℕ)
    (hb : act.length ≤ (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length + e) :
    ∃ s : ℕ → F, ∀ i ∈ act, ∑ k ∈ range (d + e + 1), s k * xs.getD i 0 ^ k =
      cell rows i c * (xs.getD i 0 ^ e + ∑ k ∈ range e, s (d + e + 1 + k) * xs.getD i 0 ^ k) := by
  have hsplit := List.length_eq_length_filter_add (l := act) fun i => decide (P.eval (xs.getD i 0) = cell rows i c)
  have hgb : Good xs (act.filter fun i => !decide (P.eval (xs.getD i 0) = cell rows i c)) :=
    hg.sublist List.filter_sublist
  obtain ⟨E0, m0, d0, z0⟩ := exists_locator (pointsOf xs _) (e := e) (by rw [card_points hx hgb]; omega)
  refine ⟨fun k => if k < d + e + 1 then (P * E0).coeff k else E0.coeff (k - (d + e + 1)), fun i hi => ?_⟩
  have q1 : ∑ k ∈ range (d + e + 1), (if k < d + e + 1 then (P * E0).coeff k else E0.coeff (k - (d + e + 1))) *
      xs.getD i 0 ^ k = (P * E0).eval (xs.getD i 0) := by
    rw [eval_eq_sum_range' (n := d + e + 1) (natDegree_mul_le.trans_lt (by omega))]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)]
  have q2 : xs.getD i 0 ^ e + ∑ k ∈ range e, (if d + e + 1 + k < d + e + 1 then (P * E0).coeff (d + e + 1 + k)
      else E0.coeff (d + e + 1 + k - (d + e + 1))) * xs.getD i 0 ^ k = E0.eval (xs.getD i 0) := by
    rw [eval_eq_sum_range, d0, sum_range_succ, ← d0, m0.coeff_natDegree, d0, one_mul, add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [q1, q2, eval_mul]
  by_cases hi' : P.eval (xs.getD i 0) = cell rows i c
  · rw [hi']
  · rw [z0 _ (mem_points.2 ⟨i, List.mem_filter.2 ⟨hi, by rw [decide_eq_false hi']; rfl⟩, rfl⟩), mul_zero, mul_zero]

/-- Any solution gives an E that vanishes at e senders at most, and the others lie on P. -/
theorem solution_locates {d e : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ}
    (hg : Good xs act) (hl : d + 2 * e + 1 ≤ act.length) {P : F[X]} (hP : P.natDegree ≤ d) (c : ℕ)
    (hb : act.length ≤ (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length + e) (sol : List F)
    (hs : ∀ i ∈ act, ∑ k ∈ range (d + e + 1), sol.getD k 0 * xs.getD i 0 ^ k =
      cell rows i c * (xs.getD i 0 ^ e + ∑ k ∈ range e, sol.getD (d + e + 1 + k) 0 * xs.getD i 0 ^ k)) :
    d + 1 ≤ (act.filter fun i => locatorAt d e sol (xs.getD i 0) ≠ 0).length ∧
      On xs rows P (act.filter fun i => locatorAt d e sol (xs.getD i 0) ≠ 0) c := by
  have hgg : Good xs (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c) := hg.sublist List.filter_sublist
  obtain ⟨Q, dQ, eQ⟩ := exists_poly (d + e + 1) fun k => sol.getD k 0
  obtain ⟨L, dL, eL⟩ := exists_poly e fun k => sol.getD (d + e + 1 + k) 0
  have mE : (X ^ e + L).Monic := monic_X_pow_add dL
  have nE : (X ^ e + L).natDegree = e := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have eE : ∀ x, (X ^ e + L).eval x = locatorAt d e sol x := fun x => by
    rw [locator_eq, eval_add, eL, eval_pow, eval_X]
  have hQE : ∀ i ∈ act, Q.eval (xs.getD i 0) = cell rows i c * (X ^ e + L).eval (xs.getD i 0) := fun i hi => by
    rw [eE, locator_eq, ← hs i hi, eQ]
  have hQP : Q = P * (X ^ e + L) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (pointsOf xs (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c)) ?_ fun x hx' => ?_
    · rw [card_points hx hgg]
      have h1 : (P * (X ^ e + L)).degree < ((d + e + 1 : ℕ) : WithBot ℕ) :=
        degree_le_natDegree.trans_lt (by
          have : (P * (X ^ e + L)).natDegree < d + e + 1 := natDegree_mul_le.trans_lt (by omega)
          exact_mod_cast this)
      have h2 : ((d + e + 1 : ℕ) : WithBot ℕ) ≤
          ((act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length : ℕ) := by
        have : d + e + 1 ≤ (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length := by omega
        exact_mod_cast this
      exact ((degree_sub_le _ _).trans_lt (max_lt dQ h1)).trans_le h2
    · obtain ⟨i, hi, rfl⟩ := mem_points.1 hx'
      have hi' := List.mem_filter.1 hi
      rw [hQE i hi'.1, eval_mul, of_decide_eq_true hi'.2]
  have hsplit := List.length_eq_length_filter_add (l := act) fun i => decide (locatorAt d e sol (xs.getD i 0) ≠ 0)
  have hgd : Good xs (act.filter fun i => !decide (locatorAt d e sol (xs.getD i 0) ≠ 0)) :=
    hg.sublist List.filter_sublist
  have hdrop : (act.filter fun i => !decide (locatorAt d e sol (xs.getD i 0) ≠ 0)).length ≤ e := by
    by_contra hgt
    refine mE.ne_zero (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (pointsOf xs (act.filter fun i => !decide (locatorAt d e sol (xs.getD i 0) ≠ 0))) ?_ fun x hx' => ?_)
    · rw [card_points hx hgd]
      refine degree_le_natDegree.trans_lt ?_
      rw [nE]
      exact_mod_cast (not_le.1 hgt)
    · obtain ⟨i, hi, rfl⟩ := mem_points.1 hx'
      have := (List.mem_filter.1 hi).2
      rw [eE]
      by_contra h0
      rw [decide_eq_true h0] at this
      exact absurd this (by decide)
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' := List.mem_filter.1 hi
  have h0 : (X ^ e + L).eval (xs.getD i 0) ≠ 0 := by
    rw [eE]
    exact of_decide_eq_true hi'.2
  have := hQE i hi'.1
  rw [hQP, eval_mul] at this
  exact mul_right_cancel₀ h0 this

/-- With at most e senders off P, the trusted senders are d + 1 senders on P. -/
theorem trusted_on {d : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ} (hg : Good xs act)
    (hl : d < act.length) {P : F[X]} (hP : P.natDegree ≤ d) (c : ℕ)
    (hb : act.length ≤ (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length + (act.length - d - 1) / 2) :
    (trustedAt d xs rows act c).length = d + 1 ∧ Good xs (trustedAt d xs rows act c) ∧
      On xs rows P (trustedAt d xs rows act c) c := by
  obtain ⟨s, hs⟩ := system_solvable hx hg hP c hb
  have h1 := (solves_iff d _ xs rows act c _).1 (solveRows_solves _ (fun row hr => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact equation_length _ _ _ _) ((solves_iff d _ xs rows act c s).2 hs))
  obtain ⟨k1, k2⟩ := solution_locates hx hg (by omega) hP c hb _ h1
  simp only [trustedAt]
  exact ⟨by rw [List.length_take]; omega, hg.sublist ((List.take_sublist _ _).trans List.filter_sublist),
    fun i hi => k2 i ((List.take_sublist _ _).subset hi)⟩

theorem kept_eq {d : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {act : List ℕ} (hg : Good xs act)
    (hl : d < act.length) {P : F[X]} (hP : P.natDegree ≤ d) (c : ℕ)
    (hb : act.length ≤ (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c).length + (act.length - d - 1) / 2) :
    keptAt d xs rows act c = act.filter fun i => P.eval (xs.getD i 0) = cell rows i c := by
  obtain ⟨t1, t2, t3⟩ := trusted_on hx hg hl hP c hb
  unfold keptAt
  congr 1
  funext i
  rw [interp_of_on hx t2 (by omega) t3]

end Dec

namespace Dec

/-! ## Progress -/

theorem from_complete {d need len : ℕ} {xs : List F} (hx : xs.Nodup) {rows : List (List F)} {H : Finset F}
    (hd : d < need) (hn : need ≤ #H) (hm : xs.length + d < 2 * #H)
    (hH : ∀ c < len, _root_.Seed.Dealing.OnPoly d H (sent xs rows c)) (act : List ℕ) (a : ℕ) :
    Good xs act → H ⊆ pointsOf xs act → ∃ out ∈ agreeFrom d need xs rows len act a, H ⊆ pointsOf xs out := by
  have size : ∀ act, Good xs act → H ⊆ pointsOf xs act → #H ≤ act.length := fun act hg hs => by
    rw [← card_points hx hg]
    exact card_le_card hs
  have drop : ∀ act a c, Good xs act → H ⊆ pointsOf xs act → a < len →
      misfitAt d xs rows act a (min (len - a) 4096) = some c →
      H ⊆ pointsOf xs (keptAt d xs rows act c) ∧ (keptAt d xs rows act c).length < act.length := by
    intro act a c hg hs ha hc
    obtain ⟨s, hs1, hs2⟩ := List.exists_of_findSome?_eq_some hc
    have hr := List.mem_range'_1.1 (List.mem_of_find?_eq_some hs2)
    have hne0 := List.find?_some hs2
    have hne := of_decide_eq_true hne0
    obtain ⟨P, hP, ho⟩ := hH c (by omega)
    have hsub : H ⊆ pointsOf xs (act.filter fun i => P.eval (xs.getD i 0) = cell rows i c) := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := mem_points.1 (hs hj)
      refine mem_points.2 ⟨i, List.mem_filter.2 ⟨hi, decide_eq_true ?_⟩, rfl⟩
      rw [ho _ hj, sent_at hx rows c i (hg.2 i hi)]
    have h1 := size _ (hg.sublist List.filter_sublist) hsub
    have h2 := size _ hg hs
    have h3 := hg.length_le
    rw [kept_eq hx hg (by omega) hP c (by omega)]
    refine ⟨hsub, ?_⟩
    by_contra hlt
    have hall : ∀ i ∈ act, P.eval (xs.getD i 0) = cell rows i c := fun i hi =>
      of_decide_eq_true (List.filter_eq_self.1
        (List.filter_sublist.eq_of_length_le (not_lt.1 hlt)) i hi)
    exact hne ((valueAt_of_on hx hg (by omega) hP hall _).trans (hall s ((List.drop_sublist _ _).subset hs1)))
  induction act, a using agreeFrom.induct d need xs rows len with
  | case1 act a h => intro hg hs; have := size act hg hs; omega
  | case2 act a h1 h2 hc ih =>
    intro hg hs
    rw [agreeFrom.eq_1, if_neg h1, if_pos h2, hc]
    exact ih hg hs
  | case3 act a h1 h2 c hc hk ih =>
    intro hg hs
    rw [agreeFrom.eq_1, if_neg h1, if_pos h2, hc]
    simp only [if_pos hk]
    exact ih (hg.sublist List.filter_sublist) (drop act a c hg hs h2 hc).1
  | case4 act a h1 h2 c hc hk => intro hg hs; exact absurd (drop act a c hg hs h2 hc).2 hk
  | case5 act a h1 h2 =>
    intro _ hs
    rw [agreeFrom.eq_1, if_neg h1, if_neg h2]
    exact ⟨act, rfl, hs⟩

theorem points_range (xs : List F) : pointsOf xs (List.range xs.length) = xs.toFinset := by
  ext j
  rw [mem_points, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.1 hi, (List.getD_eq_getElem _ _ _).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.2 hi, List.getD_eq_getElem _ _ _⟩

end Dec

open Dec in
theorem agreed_complete : AgreedComplete := fun _ _ _ xs _ _ hx hd hs hn hm hH =>
  from_complete hx hd hn hm hH _ 0 (good_range xs) (by rw [points_range]; exact hs)

open Dec in
theorem true_values : TrueValues := by
  intro f len xs rows liars Q hx hl hQ
  refine ⟨fun act ha x => ?_, fun hh => ?_⟩
  · obtain ⟨hs, hn, hc⟩ := agreed_sound f (2 * f + 1) len xs rows hx (by omega) act ha
    have hsub : pointsOf xs act ⊆ xs.toFinset := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := mem_points.1 hj
      rw [← points_range]
      exact mem_points.2 ⟨i, hs.subset hi, rfl⟩
    refine List.ext_getElem (by simp [valueAt]) fun c h1 h2 => ?_
    have hc' : c < len := by simpa using h2
    obtain ⟨⟨P, hP, ho⟩, hv⟩ := hc c hc'
    have e : P = Q c := by
      refine _root_.Seed.Dealing.decoding f (pointsOf xs act) liars (sent xs rows c) (Q c) P hl (hQ c hc').1 hP
        (fun j hj => (hQ c hc').2 j (sdiff_subset_sdiff hsub subset_rfl hj)) ?_
      rw [filter_true_of_mem ho]
      exact hn
    rw [← List.getD_eq_getElem _ 0 h1, hv P hP ho x, e]
    simp
  · have hcard : xs.length ≤ #(xs.toFinset \ liars) + f := by
      have := le_card_sdiff liars xs.toFinset
      rw [List.toFinset_card_of_nodup hx] at this
      omega
    obtain ⟨act, ha, -⟩ := agreed_complete f (2 * f + 1) len xs rows (xs.toFinset \ liars) hx (by omega)
      sdiff_subset hh (by omega) fun c hc => ⟨Q c, (hQ c hc).1, fun j hj => ((hQ c hc).2 j hj).symm⟩
    rw [Option.mem_def.1 ha]
    rfl

namespace Dec

/-! ## Long lists -/

theorem basis_natDegree (f : ℕ) (k : Fin (f + 1)) : (_root_.Seed.Dealing.basis (F := F) f k).natDegree ≤ f := by
  unfold _root_.Seed.Dealing.basis
  refine natDegree_prod_le _ _ |>.trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans (by simp)
  exact natDegree_mul_le.trans (by rw [natDegree_X_add_C, natDegree_C])

theorem slice_eq (f len : ℕ) (G : ℕ → F[X]) (r h : F) :
    sliceFor f ((List.range len).map fun i => (G i).eval h) r = (List.range (columnsOf f len)).map fun c =>
      (∑ k : Fin (f + 1), C ((_root_.Seed.Dealing.basis f k).eval r) *
        (if k.val * columnsOf f len + c < len then G (k.val * columnsOf f len + c) else 0)).eval h := by
  unfold sliceFor
  simp only [List.length_map, List.length_range]
  refine List.map_congr_left fun c _ => ?_
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val * columnsOf f len + c < len
  · simp [hk, List.getD_eq_getElem?_getD]
  · simp [hk, List.getD_eq_getElem?_getD]

theorem rows_flat (g : ℕ → F) (w : ℕ) : ∀ n : ℕ,
    (List.range n).flatMap (fun k => (List.range w).map fun c => g (k * w + c)) = (List.range (n * w)).map g
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, rows_flat g w n, Nat.succ_mul, List.range_add, List.map_append]
    simp [Function.comp_def]

theorem listed_eq (f : ℕ) (xs : List F) (rows : List (List F)) (w n : ℕ) : listed f xs rows w n =
    (agreed f (2 * f + 1) xs rows w).map fun act =>
      ((List.range (f + 1)).flatMap fun k : ℕ => valueAt f xs rows act w (-((k : F) + 1))).take n := by
  unfold listed
  congr 1
  funext act
  congr 1
  simp [List.flatMap_assoc]

end Dec

open Dec in
theorem list_returns : ListReturns := by
  intro f l xs rows liars hf hx hl hs
  have T := true_values f (columnsOf f l.length) xs rows liars (fun c => ∑ k : Fin (f + 1),
      _root_.Seed.Dealing.basis f k * C (l.getD (k.val * columnsOf f l.length + c) 0)) hx hl (by
    intro c hc
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (basis_natDegree f k),
      fun j hj => ?_⟩
    unfold sent cell
    rw [hs j hj, sliceFor, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range,
      eval_finsetSum]
    exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C])
  have hd : ∀ a b : Fin (f + 1), ((a.val : F) = b.val → a = b) := fun a b e => by
    have := (ZMod.natCast_eq_natCast_iff' a.val b.val 3329).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  have main : ∀ act ∈ agreed f (2 * f + 1) xs rows (columnsOf f l.length),
      ((List.range (f + 1)).flatMap fun k : ℕ =>
        valueAt f xs rows act (columnsOf f l.length) (-((k : F) + 1))).take l.length = l := by
    intro act ha
    rw [List.flatMap_congr (g := fun k => (List.range (columnsOf f l.length)).map fun c =>
      l.getD (k * columnsOf f l.length + c) 0) fun k hk => by
        rw [T.1 act ha]
        refine List.map_congr_left fun c _ => ?_
        have hk' := List.mem_range.1 hk
        rw [eval_finsetSum, sum_eq_single (⟨k, hk'⟩ : Fin (f + 1))]
        · rw [eval_mul, eval_C, _root_.Seed.Dealing.basis_eval f hd ⟨k, hk'⟩ ⟨k, hk'⟩, if_pos rfl, one_mul]
        · intro b _ hb
          rw [eval_mul, _root_.Seed.Dealing.basis_eval f hd b ⟨k, hk'⟩, if_neg hb, zero_mul]
        · simp, rows_flat (l.getD · 0)]
    have hw : l.length ≤ (f + 1) * columnsOf f l.length := by
      unfold columnsOf
      have := Nat.div_add_mod (l.length + f) (f + 1)
      have := Nat.mod_lt (l.length + f) (show 0 < f + 1 by omega)
      omega
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, h2]
  rw [listed_eq]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨act, ha, rfl⟩ := Option.mem_map.1 hy
    exact main act ha
  · obtain ⟨act, ha⟩ := Option.isSome_iff_exists.1 (T.2 hh)
    rw [ha, Option.map_some, main act ha]

open Dec in
theorem slice_returns : SliceReturns := by
  intro f len xs rows liars G r hx hl hG hs
  have := true_values f (columnsOf f len) xs rows liars (fun c => ∑ k : Fin (f + 1),
      C ((_root_.Seed.Dealing.basis f k).eval r) *
        (if k.val * columnsOf f len + c < len then G (k.val * columnsOf f len + c) else 0)) hx hl (by
    intro c hc
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans ?_, fun j hj => ?_⟩
    · split
      · exact hG _ ‹_›
      · simp
    · unfold sent cell
      rw [hs j hj, slice_eq]
      simp [List.getD_eq_getElem?_getD, hc])
  exact ⟨fun act ha => by rw [this.1 act ha 0, slice_eq], this.2⟩

theorem gathered_sent : GatheredSent := by
  intro p b len l ⟨h1, h2, h3⟩ hr hb hm
  have hsub : ((gathered b len l).map (·.1)).Sublist (l.map (·.1)) := by
    clear h2 h3 hr hb
    induction l with
    | nil => simp [gathered]
    | cons q l ih =>
      unfold gathered at ih ⊢
      rw [List.filterMap_cons]
      cases unpack12 (spanOf b q.2) len with
      | none => exact ih.cons _
      | some v => exact ih.cons_cons _
  have hlt : ∀ x ∈ p.xs.val, x.val < 3329 := fun x hx => by
    rw [h2] at hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hsub.subset hx)
    exact hb q hq
  refine ⟨⟨hlt, ?_, hm, fun r hr' => ?_⟩, ?_⟩
  · have := congrArg List.length h3
    rw [h2]
    simpa using this
  · have : Rust.nats r.val ∈ (gathered b len l).map (·.2) := h3 ▸ List.mem_map_of_mem hr'
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hy
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hq
    unfold unpack12 at hv
    split_ifs at hv with c
    obtain rfl := Option.some.inj hv
    simp only at e
    have hlen := congrArg List.length e
    rw [cands_length, Rust.nats, List.length_map] at hlen
    refine ⟨by rw [h1]; exact hlen.le, fun x hx => c.2 _ ?_⟩
    rw [e]
    exact List.mem_map_of_mem hx
  · have hp : p.xs.val.Pairwise fun a b => a.val < b.val := by
      rw [h2]
      exact (List.pairwise_map.1 (by simpa [List.map_map, Function.comp_def] using hr) |>
        fun h : l.Pairwise fun a b => a.1.val < b.1.val => (List.pairwise_map.2 h).sublist hsub)
    refine List.pairwise_map.2 (hp.imp_of_mem fun {a b} ha hb' hab e => ?_)
    have := (ZMod.natCast_eq_natCast_iff' a.val b.val 3329).1 e
    rw [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb')] at this
    omega

end Refine.Seed.Proof

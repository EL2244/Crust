import MainLines.Candidates
/-! Facts that hold on every extended run and family of tapes. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
section
variable {Ω V : Type} (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ) (u : V)
theorem filt_fail_append (U : Finset V) (l' l : List Ω) :
    ∀ S, filt val K u S l = .fail U → filt val K u S (l ++ l') = .fail U := by
  induction l with
  | nil => intro S h; simp only [filt] at h; split_ifs at h with c; cases l' <;> simpa [filt, c] using h
  | cons a l ih => intro S h; simp only [filt, List.cons_append] at h ⊢; split_ifs at h ⊢; exacts [h, ih _ h]
theorem take_prefix_eq {α : Type} {g g' : List α} (p : g <+: g') {a : ℕ} (h : a ≤ g.length) : g'.take a = g.take a := by
  obtain ⟨x, rfl⟩ := p; exact List.take_append_of_le_length h
theorem held_eq {a : ℕ} {W : Finset ℕ} {l : List Ω} (hp : filt val K u ∅ l = .pass)
    (hW : ¬ W ⊆ posns ((grow val pos u ∅ l).take (a - 1))) : held val K pos u a W l = (grow val pos u ∅ l).take a := by
  by_cases hs : gReads val K pos u a W l = l.length
  · rw [held, hs, List.take_length]
  · have := held_length val K pos u hp hs hW
    exact (take_prefix_eq (grow_prefix val pos u (List.take_prefix _ _) _) (this.ge.trans (List.length_take_le' _ _))).symm
theorem grow_sublist (l : List Ω) : ∀ A, ((grow val pos u A l).map (·.1)).Sublist l := by
  induction l with
  | nil => intro A; exact .slnil
  | cons b l ih => intro A; simp only [grow]; split_ifs; exacts [(ih _).cons₂ _, (ih _).cons _]
theorem pay_range (cost : Ω → ℝ) (l : List Ω) (j : ℕ) : pay cost l (range j) = ((l.take j).map cost).sum := by
  induction j with
  | zero => simp [pay]
  | succ j ih => rw [pay, sum_range_succ, ← pay, ih, List.take_add_one]; cases l[j]? <;> simp
theorem count_le {α : Type} (P : α → Bool) (c : α → ℝ) (c0 : ∀ e, 0 ≤ c e) (g : List α) (h : ∀ e ∈ g, P e → 1 ≤ c e) :
    (g.countP P : ℝ) ≤ (g.map c).sum := by
  induction g with
  | nil => simp
  | cons e g ih =>
    have := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have := h e List.mem_cons_self
    rw [List.countP_cons]; split_ifs <;> simp_all <;> linarith [c0 e]
end

namespace CompiledLine.Main
open Car Sys Space
variable {S : Sys} {M : Main S} {x : M.Site} {ω : M.X} {a : S.Item} {b : S.Body} {tp tp' : M.Tapes} {n : ℕ}
theorem table_src {u p} (l : List M.X) (h : M.table x u p l = some b) :
    ∃ ω a, M.prf x ω = some (a, b) ∧ b.τ (M.rnd x.1) = u ∧ p ∈ S.rpos a.rc := by
  induction l with
  | nil => simp [table] at h
  | cons ω l ih =>
    simp only [table] at h; split_ifs at h with hc
    · obtain ⟨a, b', h1, h2⟩ := val_eq.mp hc.1
      obtain rfl : b' = b := by simpa [h1] using h
      exact ⟨ω, a, h1, h2, (prf_eq.mp h1).1.pos ▸ hc.2⟩
    · exact ih h
theorem table_mono {u p} {l l' : List M.X} (pre : l <+: l') (h : M.table x u p l = some b) : M.table x u p l' = some b := by
  obtain ⟨y, rfl⟩ := pre
  induction l with
  | nil => simp [table] at h
  | cons ω l ih => simp only [table, List.cons_append] at h ⊢; split_ifs at h ⊢; exacts [h, ih h]
theorem table_some {u p} (l : List M.X) (h : p ∈ opened (M.val x) (M.posAt x) u l) : ∃ b, M.table x u p l = some b := by
  induction l with
  | nil => simp [opened] at h
  | cons ω l ih =>
    simp only [table]; split_ifs with hc
    · obtain ⟨a, b, h1, -⟩ := val_eq.mp hc.1; exact ⟨b, by simp [h1]⟩
    · exact ih (by simpa only [mem_opened, List.mem_cons, exists_eq_or_imp, hc, false_or] using h)
theorem Listed.mono {u} {l l' : List M.X} (h : M.Listed x u l) (pre : l <+: l') : M.Listed x u l' :=
  (pass_iff _ _ _ _).mpr (listed_mono _ pre ((pass_iff _ _ _ _).mp h))
theorem DevWin.mono (pre : ∀ x, tp x <+: tp' x) : M.DevWin ω tp a → M.DevWin ω tp' a := by
  rintro ⟨x, h, u, U, h1, h2, h3⟩
  obtain ⟨y, hy⟩ := pre x
  exact ⟨x, h, u, U, h1, hy ▸ filt_fail_append _ _ _ _ _ _ _ h2, h3⟩
theorem ColWin.mono (pre : ∀ x, tp x <+: tp' x) : M.ColWin ω tp a → M.ColWin ω tp' a := by
  rintro ⟨x, h, a', b, b', p, h1, h2, h3, h4, h5⟩
  refine ⟨x, h, a', b, b', p, h1, h2.mono (pre x), h3, ?_, h5⟩
  have t := table_mono ((List.take_prefix _ _).trans (pre x)) h4
  rcases eReads_spec _ _ (M.posAt x) _ (S.rpos a'.rc) _ (h2.mono (pre x)) with c | c
  · obtain ⟨b2, e⟩ := table_some _ (c h3)
    rw [e, ← t, table_mono (List.take_prefix _ _) e]
  · rwa [c, List.take_length]
theorem prf_check (h : M.prf x ω = some (a, b)) : S.Check a.rc b := (opn_spec (prf_eq.mp h).1.2.1 (prf_eq.mp h).2).1
theorem devAt_nonneg (x ω l) : 0 ≤ M.devAt x ω l :=
  elim_nonneg _ fun _ => pay_nonneg (fun b => add_nonneg zero_le_one (pc_nonneg x b)) _ _
theorem devTime_nonneg (ω tp a) : 0 ≤ M.devTime ω tp a :=
  add_nonneg (oc_nonneg _ _) (sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (devAt_nonneg _ _ _))
theorem colTime_nonneg (ω tp a) : 0 ≤ M.colTime ω tp a := add_nonneg (oc_nonneg _ _) (elim_nonneg _ fun _ => colAt_nonneg _ _ _)
theorem fillPay_nonneg {cost} (c0 : ∀ b, 0 ≤ cost b) (l) : 0 ≤ M.fillPay x cost ω l := elim_nonneg _ fun _ => pay_nonneg c0 _ _
theorem fillTime_nonneg (ω tp a) : 0 ≤ M.fillTime ω tp a := mul_nonneg (ind_nonneg _)
  (elim_nonneg _ fun x => fillPay_nonneg (fun b => add_nonneg zero_le_one (pc_nonneg x b)) _)
/-- A value that is not listed: the finder wins, or it read the whole tape. -/
theorem dev_or (len : ∀ x, (tp x).length = n) (h : M.Dev ω tp a) : M.DevWin ω tp a ∨ n ≤ M.devTime ω tp a := by
  obtain ⟨x, u, h, hv, nl⟩ := h
  cases hf : filt (M.val x) 1 u ∅ (tp x) with
  | pass => exact absurd hf nl
  | fail U =>
    obtain ⟨f1, f2⟩ := fail_spec _ _ _ _ _ hf
    obtain ⟨u', hu, ne⟩ := exists_mem_ne f1 u
    have hu' : u' ∈ U := by simpa [ne] using hu
    obtain ⟨ω', -, hv'⟩ := f2 u' hu'
    obtain ⟨a1, b1, p1, e1⟩ := val_eq.mp hv
    obtain ⟨a2, b2, p2, e2⟩ := val_eq.mp hv'
    refine Or.inl ⟨x, h, u, U, hv, hf, u', hu', a1.rc.id, ne.symm, ?_⟩
    rw [← e1, ← e2, ← (prf_check p1).1 _ (prf_eq.mp p1).1.2.2.2.1, (cands (prf_eq.mp p1).1 (prf_eq.mp p2).1 rfl).1,
      ← (prf_check p2).1 _ (prf_eq.mp p2).1.2.2.2.1]
    exact (Rec.of_q (cands (prf_eq.mp p1).1 (prf_eq.mp p2).1 rfl).2.2.2.1).2.2.1
  | undecided =>
    refine Or.inr (le_add_of_nonneg_of_le (oc_nonneg _ _) (le_trans ?_ (single_le_sum
      (fun _ _ => mul_nonneg (ind_nonneg _) (devAt_nonneg _ _ _)) (mem_univ x))))
    simp only [ind_pos h, one_mul, devAt, hv, Option.elim_some, undecided_reads _ _ _ _ _ hf, ← len x]
    exact le_pay (pc_nonneg x) _
variable (ok : S.OK)
include ok
theorem col_or (len : ∀ x, (tp x).length = n) (h : M.Col ω tp a) : M.ColWin ω tp a ∨ n ≤ M.colTime ω tp a := by
  obtain ⟨x, hs, a', b, p, h1, h2, h3, h4⟩ := h
  have r0 := (site_eq.mp hs).2
  refine (eReads_spec _ _ (M.posAt x) _ (S.rpos a'.rc) _ h2).imp (fun c => ?_) fun c => ?_
  · obtain ⟨b', e⟩ := table_some _ (c h3)
    obtain ⟨ω', a2, p2, e2, m2⟩ := table_src _ e
    obtain ⟨n1, r1⟩ := (prf_check h1).2.1 p h3
    obtain ⟨n2, r2⟩ := (prf_check p2).2.1 p m2
    rw [r0] at e2
    refine ⟨x, hs, a', b, b', p, h1, h2, h3, e, clash_coll _ _ ok.node_inj _ _ _ _ _ (fun e' => h4 ?_)
      (by rw [n1, n2, (cands (prf_eq.mp h1).1 (prf_eq.mp p2).1 rfl).1]) (by
        rw [r1, r2, (Tau.first.inj e2).2, (cands (prf_eq.mp h1).1 (prf_eq.mp p2).1 rfl).1])⟩
    rw [tab, table_mono (List.take_prefix _ _) e]; exact (Prod.mk.inj (ok.leaf_inj e')).2.symm
  · refine le_add_of_nonneg_of_le (oc_nonneg _ _) ?_
    simp only [hs, Option.elim_some, colAt, val_eq.mpr ⟨_, _, h1, rfl⟩, r0, (prf_eq.mp h1).1.pos, c, len, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (pay_nonneg (pc_nonneg x) _ _) (pay_nonneg (pc_nonneg x) _ _))
theorem accepts_tab {x0} (hs : M.site ω.1 a 0 = some x0) (hb : M.opn ω a = some b) (l : M.Listed x0 (b.τ 0) (tp x0))
    (nc : ¬ M.Col ω tp a) : S.Accepts a.rc b (M.tab x0 (b.τ 0) (tp x0)) ∧
      ∀ p ∈ S.rpos a.rc, b.col p = M.tab x0 (b.τ 0) (tp x0) p :=
  have pr := prf_eq.mpr ⟨(site_eq.mp hs).1, hb⟩
  have e := fun p hp => not_not.mp fun ne => nc ⟨x0, hs, a, b, p, pr, l, hp, ne⟩
  ⟨ok.V_local _ _ _ _ e (prf_check pr).2.2, e⟩
/-- An opened item that is not caught: its candidates are the prefixes of one accepted transcript. -/
theorem uncaught (ha : a ∈ M.Need ω.1) (hb : M.opn ω a = some b) (nc : ¬ M.Caught ω tp a) :
    ∃ x0 f, M.site ω.1 a 0 = some x0 ∧ f = M.tab x0 (b.τ 0) (tp x0) ∧ M.Listed x0 (b.τ 0) (tp x0) ∧ S.Accepts a.rc b f ∧
      ∀ i ≤ S.last a.rc.id, ∃ x, M.At x ω.1 a ∧ M.rnd x.1 = i ∧ M.Listed x (b.τ i) (tp x) ∧
        M.Cand x tp (a.rc.pre (b.τ i) f i, a.R) ∧ ¬ M.bd x (tp x) (a.rc.pre (b.τ i) f i, a.R) (a.rc.st i).ρ := by
  have ls : ∀ x, M.At x ω.1 a → M.Listed x (b.τ (M.rnd x.1)) (tp x) := fun x h => not_not.mp fun nl =>
    nc (Or.inl (Or.inl ⟨x, _, h, val_eq.mpr ⟨_, _, prf_eq.mpr ⟨h, hb⟩, rfl⟩, nl⟩))
  obtain ⟨x0, h0, r0, -⟩ := ex_site ha (Nat.zero_le _)
  have hs := site_eq.mpr ⟨h0, r0⟩
  refine ⟨x0, _, hs, rfl, r0 ▸ ls x0 h0, (accepts_tab ok hs hb (r0 ▸ ls x0 h0) fun c => nc (Or.inl (Or.inr c))).1,
    fun i hi => ?_⟩
  obtain ⟨x, h, rfl, -⟩ := ex_site ha hi
  have c : M.Cand x tp _ := ⟨ω, a, b, x0, prf_eq.mpr ⟨h, hb⟩, ls x h, hs, rfl⟩
  exact ⟨x, h, rfl, ls x h, c, fun hb => nc (Or.inr ⟨x, h, _, c, h.chal ▸ hb⟩)⟩
theorem true_of (ha : a ∈ M.Need ω.1) (nl : ¬ S.leaf a.rc.id) (hb : M.opn ω a = some b) (nc : ¬ M.Caught ω tp a) :
    ∃ x W, M.site ω.1 a (S.io a.rc.id) = some x ∧ M.tru x ω.1 tp W ∧ S.Valid a.rc.id a.rc.hd a.c a.R b.y W := by
  obtain ⟨x0, f, -, -, -, acc, h⟩ := uncaught ok ha hb nc
  obtain ⟨ad, -, nv, -⟩ := ((loc' ha).2.2.2 _ _ (content ha)).2 nl
  obtain ⟨va, ev⟩ := ok.N a.rc b f a.c a.R nl (slot_mem ha) ad acc nv fun i hi hB => by
    obtain ⟨x, h1, -, -, -, h5⟩ := h i (Nat.lt_succ_iff.mp hi)
    exact h5 ((if_neg fun c => nl c.1).mpr (h1.2.2.1 ▸ hB))
  obtain ⟨x, h1, h2, -, h4, -⟩ := h _ (ok.io _).le
  refine ⟨x, _, site_eq.mpr ⟨h1, h2⟩, ⟨⟨_, h4, by rw [h1.2.2.1], ?_⟩, a, h1, ?_⟩, va⟩
  · rw [← h1.2.2.1]; simpa only [Rec.pre, Body.port_τ] using va
  · rw [h1.chal, h2, ← h1.2.2.1]; exact ev
omit ok in
theorem opened_of (ha : a ∈ M.Need ω.1) (h : ∀ a' j, M.up ω.1 a = some (a', j) → a' ∈ M.Need ω.1 → ¬ S.leaf a'.rc.id →
    M.rk ω.1 a < M.rk ω.1 a' → ∃ y, S.Valid a'.rc.id a'.rc.hd a'.c a'.R y (M.word ω a')) : ∃ b, M.opn ω a = some b := by
  rcases up_spec ha with ⟨b, h1, -⟩ | ⟨z, a', j, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨b, by simp [opn, h1]⟩
  · obtain ⟨y, v⟩ := h a' j h2 h3 h4 h6
    exact ⟨M.slice ω a' j, by simp [opn, h1, h2, Option.filter_eq_some_iff]; exact v.1 j _ h5⟩
variable (M) in
/-- Fill has ended, for good, with a witness. -/
def Filled (ω : M.X) (tp : M.Tapes) (a : S.Item) (b : S.Body) : Prop := ∃ x, M.site ω.1 a (S.last a.rc.id) = some x ∧
  M.Listed x (b.τ (S.last a.rc.id)) (tp x) ∧ let g := grow (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) ∅ (tp x)
  ¬ S.rpos a.rc ⊆ posns (g.take (S.v a.rc.id - 1)) ∧ S.v a.rc.id ≤ g.length ∧
    S.Rel a.rc.id a.rc.hd b.y (dec a b ((g.take (S.v a.rc.id)).map (M.pair x)))
omit ok in
theorem Filled.wit (h : M.Filled ω tp a b) (hb : M.opn ω a = some b) (pre : ∀ x, tp x <+: tp' x) :
    ∃ w, M.fill ω tp' a = some w ∧ S.Rel a.rc.id a.rc.hd b.y w := by
  obtain ⟨x, hs, l, h1, h2, h3⟩ := h
  have p := grow_prefix (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) (pre x) ∅
  refine ⟨_, ?_, h3⟩
  simp only [fill, hb, hs, Option.bind_some, Option.map_some]
  rw [held_eq _ _ _ _ (l.mono (pre x)) (by rwa [take_prefix_eq p (by omega)]), take_prefix_eq p h2]
/-- Fill on one run. -/
theorem fill_or (len : ∀ x, (tp x).length = n) (ha : a ∈ M.Need ω.1) (lf : S.leaf a.rc.id) (hb : M.opn ω a = some b)
    (nc : ¬ M.Caught ω tp a) : M.Filled ω tp a b ∨ n ≤ M.fillTime ω tp a ∨ (S.e a.rc.id + 1 : ℝ) ≤
      (M.site ω.1 a (S.last a.rc.id)).elim 0 fun x => M.fillPay x (fun b => M.colInd x b tp) ω (tp x) := by
  obtain ⟨x0, f, hs0, hf, l0, acc, h⟩ := uncaught ok ha hb nc
  obtain ⟨x, h1, h2, l, -, nb⟩ := h _ le_rfl
  have hs := site_eq.mpr ⟨h1, h2⟩
  rw [bd, if_pos ⟨lf, Rec.past_length _⟩] at nb
  split_ifs at nb with big
  · exact absurd ⟨_, acc⟩ nb
  simp only [fillTime, ind_pos lf, one_mul, hs, Option.elim_some, fillPay, prf_eq.mpr ⟨h1, hb⟩, h2]
  by_cases stop : gReads (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp x) = (tp x).length
  · rw [stop, ← len x]; exact Or.inr (Or.inl (le_pay (pc_nonneg x) _))
  have hl := held_length _ _ _ _ l stop nb
  have he := held_eq _ _ _ _ l nb
  have spec := grow_spec (M.val x) (M.posAt x) (b.τ (S.last a.rc.id)) (tp x) ∅
  refine or_iff_not_imp_right.mpr fun no => ⟨x, hs, l, nb, (he ▸ hl).ge.trans (List.length_take_le' _ _), ok.L a.rc b f a.c lf (slot_mem ha)
    (fun i hi hB => ?_) (not_le.mp big) _ ?_ ((List.length_map _).trans ((congrArg _ he).symm.trans hl)) (Nat.lt_succ_iff.mp ?_)⟩
  · obtain ⟨x', k1, -, -, -, k5⟩ := h i hi.le
    exact k5 ((if_neg fun c => hi.ne ((Rec.past_length _).symm.trans c.2)).mpr (k1.2.2.1 ▸ leaf_R ha lf ▸ hB))
  · rw [List.map_map]; exact spec.2.1.sublist ((List.take_sublist _ _).map _)
  have c0 : ∀ b, 0 ≤ M.colInd x b tp := fun b => elim_nonneg _ fun _ => ind_nonneg _
  rw [← Nat.cast_lt (α := ℝ), List.countP_map, Nat.cast_succ]
  refine lt_of_le_of_lt ((count_le _ (fun e => M.colInd x e.1 tp) (fun e => c0 _) _ fun e hm un => ?_).trans ?_)
    (not_le.mp fun c => no (Or.inr c))
  · obtain ⟨v1, v2, -⟩ := spec.1 e (List.mem_of_mem_take hm)
    obtain ⟨a', b', p', e'⟩ := val_eq.mp v1
    obtain ⟨k1, k2⟩ := prf_eq.mp p'
    obtain ⟨e1, e2, e3, e4, -, e5⟩ := cands k1 h1 rfl
    rw [h2] at e' e3 e4
    rw [colInd, occ_eq.mpr k1]
    refine (ind_pos (not_not.mp fun nc' => of_decide_eq_true un ?_)).ge
    obtain ⟨t1, t2⟩ := accepts_tab ok ((e5 rfl).2.trans hs0) k2 (Body.τ_zero e' ▸ l0) nc'
    rw [k1.pos] at v2
    simp only [Accepts, rpos, Rec.pre, e1, e2, e3, e', (Rec.of_q e4).2.2.2, Body.τ_zero e', ← hf] at t1 t2 v2
    exact ⟨by simpa [pair, p', Rec.pre] using t2 _ v2, _, _, t1, v2⟩
  · rw [pay_range]
    refine le_trans (le_of_eq ?_) (((((List.take_sublist (S.v a.rc.id) _).map _).trans (grow_sublist (M.val x) (M.posAt x)
      (b.τ (S.last a.rc.id)) _ ∅)).map fun b => M.colInd x b tp).sum_le_sum fun r hr => ?_)
    · rw [List.map_map]; exact congrArg (fun g => (List.map _ g).sum) he.symm
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; exact c0 _
end CompiledLine.Main
end TapeTheorems

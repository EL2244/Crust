import MainLines.Model
/-! Order: links and names lead back, across runs that share a fork point. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys
namespace Car
variable {C : Car} {r r' : C.Rec} {b b' : C.Body}
@[simp] theorem Rec.q_round (i : ℕ) : (r.q i).round = i := by cases i <;> rfl
@[simp] theorem Rec.past_length (i : ℕ) : (r.past i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Rec.past, ih]
theorem Rec.of_q {i j : ℕ} (h : r.q i = r'.q j) :
    r.id = r'.id ∧ i = j ∧ (r.st i).d = (r'.st i).d ∧ (r.st i).cl = (r'.st i).cl := by
  obtain rfl : i = j := by simpa using congrArg Qry.round h
  cases i <;> exact ⟨(Qry.step.inj h).1, rfl, (Qry.step.inj h).2.2.2⟩
theorem Rec.past_eq {i : ℕ} (h : ∀ j < i, r.st j = r'.st j) : r.past i = r'.past i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Rec.past, h i (by omega), ih fun j hj => h j (by omega)]
theorem Step.ext' {e e' : C.Step} (h1 : e.d = e'.d) (h2 : e.cl = e'.cl) (h3 : (e.lk, e.ρ) = (e'.lk, e'.ρ)) : e = e' := by
  cases e; cases e'; simp_all
theorem Body.τ_zero {i : ℕ} (h : b.τ i = b'.τ i) : b.τ 0 = b'.τ 0 := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (Tau.next.inj h).1
@[simp] theorem Body.port_τ (i : ℕ) : (b.τ i).port = b.y := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih
variable {tops : List (C.Occ × C.Body)}
theorem Placed.child {o p c R j r} (h : Placed tops o p) (hc : o.content c = some R) (hj : R[j]? = some r) :
    ∃ o', Placed tops o' (.inr (o, c, j)) ∧ o'.rc = r := by
  obtain ⟨rc, cnt, kid⟩ := o
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp hj
  exact ⟨_, h.kid c ⟨j, by simpa using lt⟩, by simpa using e⟩
theorem Placed.of_top {o b} (h : Placed tops o (.inl b)) : (o, b) ∈ tops := by cases h; assumption
theorem Placed.parent {o o' c j} (h : Placed tops o (.inr (o', c, j))) :
    (∃ p, Placed tops o' p) ∧ ∃ R, o'.content c = some R ∧ R[j]? = some o.rc := by
  cases h with
  | @kid rc cnt kid p _ j h =>
    refine ⟨⟨p, h⟩, List.ofFn fun j => (kid c j).rc, ?_, by simp⟩
    have := j.2
    simp only [Occ.content, Option.map_eq_some_iff, and_true]
    cases hc : cnt c with
    | none => simp [hc] at this
    | some n => exact ⟨n, rfl⟩
end Car

namespace Main
variable {S : Sys} (M : Main S)
abbrev Run := M.t.Run
abbrev Fork := M.t.Fork
noncomputable abbrev law : Law M.Run := M.t.law S.oracle
noncomputable abbrev reach (s : M.Fork) : ℝ := M.t.reach S.oracle s
noncomputable abbrev draw (s : M.Fork) : Law M.Run := M.t.draw S.oracle s
abbrev L (H : M.Run) := M.t.qlog H
abbrev Clash (H : M.Run) : Prop := CompiledLine.Clash M.t M.flds H
def On (s : M.Fork) (H : M.Run) : Prop := ∃ a, (s, a) ∈ M.t.log H
def rank (s : M.Fork) : ℕ := (M.t.past s).length

theorem mem_L {H q a} : (q, a) ∈ M.L H ↔ ∃ s, (s, a) ∈ M.t.log H ∧ M.t.qry s = q := by
  simp [Tree.qlog]
variable {M} {H H' : M.Run}
theorem uniq {e e' : M.Fork × S.Ans} (he : e ∈ M.t.log H) (he' : e' ∈ M.t.log H)
    (h : (M.t.qry e.1).1 = (M.t.qry e'.1).1) : e = e' := by
  have := M.fresh H
  simp only [Tree.qlog, List.map_map] at this
  exact List.inj_on_of_nodup_map this he he' h
theorem link_inj (nc : ¬ M.Clash H) {e e' : M.Fork × S.Ans} (he : e ∈ M.t.log H) (he' : e' ∈ M.t.log H)
    (h : e.2.1 = e'.2.1) : e = e' := by
  rcases M.t.tri H he he' with c | c | c
  exacts [c, absurd ⟨e', he', Or.inr ⟨e, c, h⟩⟩ nc, absurd ⟨e, he, Or.inr ⟨e', c, h.symm⟩⟩ nc]
/-- A link or name is answered before any query that holds it, so on every run through that query. -/
theorem back (nc : ¬ M.Clash H) {e : M.Fork × S.Ans} {s} (he : e ∈ M.t.log H) (hs : M.On s H) (hs' : M.On s H')
    (h : S.Field e.2.1 (M.t.qry s).1) : e ∈ M.t.log H' ∧ M.rank e.1 < M.rank s := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨a', ha'⟩ := hs'
  rcases M.t.tri H he ha with rfl | c | c
  · exact absurd ⟨_, he, Or.inl (M.flds_own _ _ h)⟩ nc
  · exact ⟨M.t.past_sub H' _ ha' c, M.t.past_lt s e c⟩
  · exact absurd ⟨e, he, Or.inl (M.flds_mono _ _ c (M.flds_own _ _ h))⟩ nc
theorem chain_at {r : S.Rec} (c : S.Chain (M.L H) r) {i} (hi : i ≤ S.last r.id) :
    ∃ s, (s, (r.st i).lk, (r.st i).ρ) ∈ M.t.log H ∧ (M.t.qry s).1 = r.q i := by
  obtain ⟨m, h⟩ := c.2 i hi
  obtain ⟨s, h1, h2⟩ := M.mem_L.mp h
  exact ⟨s, h1, congrArg Prod.fst h2⟩
theorem chain_back (nc : ¬ M.Clash H) (nc' : ¬ M.Clash H') {r r' : S.Rec} (c : S.Chain (M.L H) r)
    (c' : S.Chain (M.L H') r') : ∀ i ≤ S.last r.id, ∀ s, M.On s H → M.On s H' → (M.t.qry s).1 = r.q i → r.q i = r'.q i →
    r.hd = r'.hd ∧ (∀ j < i, r.st j = r'.st j) ∧ r.q 0 = r'.q 0 ∧
      ∃ s0, M.On s0 H ∧ M.On s0 H' ∧ (M.t.qry s0).1 = r.q 0 ∧ M.rank s0 ≤ M.rank s := by
  intro i
  induction i with
  | zero => exact fun _ s o o' q e => ⟨Sum.inl.inj (Qry.step.inj e).2.2.1, by simp, e, s, o, o', q, le_rfl⟩
  | succ i ih =>
    intro hi s o o' q e
    obtain ⟨s1, h1, q1⟩ := chain_at c (Nat.le_of_succ_le hi)
    obtain ⟨s2, h2, q2⟩ := chain_at c' ((Rec.of_q e).1 ▸ Nat.le_of_succ_le hi)
    obtain ⟨h3, lt⟩ := back nc h1 o o' (by rw [q]; exact rfl)
    obtain ⟨rfl, ea⟩ := Prod.mk.inj (link_inj nc' h3 h2 (Sum.inr.inj (Qry.step.inj e).2.2.1))
    have eq := q1.symm.trans q2
    obtain ⟨a1, a2, a3, s0, b1, b2, b3, b4⟩ := ih (Nat.le_of_succ_le hi) s1 ⟨_, h1⟩ ⟨_, h2⟩ q1 eq
    refine ⟨a1, fun j hj => ?_, a3, s0, b1, b2, b3, b4.trans lt.le⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    exacts [a2 j hj, Step.ext' (Rec.of_q eq).2.2.1 (Rec.of_q eq).2.2.2 ea]
/-- A last link and the native values fix the record, and it is complete before the query that holds the link. -/
theorem rec_eq (nc : ¬ M.Clash H) (nc' : ¬ M.Clash H') {r r' : S.Rec} (c : S.Chain (M.L H) r)
    (c' : S.Chain (M.L H') r') {s} (o : M.On s H) (o' : M.On s H') (f : S.Field (S.key r).1 (M.t.qry s).1)
    (k : S.key r = S.key r') : r = r' ∧ ∃ s0, M.On s0 H ∧ (M.t.qry s0).1 = r.q 0 ∧ M.rank s0 < M.rank s := by
  obtain ⟨s1, h1, q1⟩ := chain_at c le_rfl
  obtain ⟨s2, h2, q2⟩ := chain_at c' le_rfl
  obtain ⟨h3, lt⟩ := back nc h1 o o' f
  obtain ⟨rfl, ea⟩ := Prod.mk.inj (link_inj nc' h3 h2 (Prod.mk.inj k).1)
  obtain ⟨e1, e2, e3, e4⟩ := Rec.of_q (q1.symm.trans q2)
  rw [← e2] at q2 ea
  obtain ⟨a1, a2, -, s0, b1, -, b3, b4⟩ := chain_back nc nc' c c' _ le_rfl s1 ⟨_, h1⟩ ⟨_, h3⟩ q1 (q1.symm.trans q2)
  refine ⟨?_, s0, b1, b3, b4.trans_lt lt⟩
  have le : ∀ j ≤ S.last r.id, r.st j = r'.st j := fun j hj =>
    (Nat.lt_or_eq_of_le hj).elim (a2 j) fun e => e ▸ Step.ext' e3 e4 ea
  have st : r.st = r'.st := funext fun j => (le_or_gt j (S.last r.id)).elim (le j) fun h => by
    rw [c.1 j h, c'.1 j (e2 ▸ h), le 0 (Nat.zero_le _)]
  have nv := (Prod.mk.inj k).2
  cases r; cases r'; simp_all
/-- q_1 fixes the content of a live slot, and these records are complete before q_1 is asked. -/
theorem content_eq (nc : ¬ M.Clash H) (nc' : ¬ M.Clash H') {o o' p p' c R R' s} (h : Placed (M.tops H) o p)
    (h' : Placed (M.tops H') o' p') (on : M.On s H) (on' : M.On s H') (q : (M.t.qry s).1 = o.rc.q 0)
    (e : o.rc.q 0 = o'.rc.q 0) (hc : o.content c = some R) (hc' : o'.content c = some R') :
    R = R' ∧ ∀ (j : ℕ) r, R[j]? = some r → ∃ s0, M.On s0 H ∧ (M.t.qry s0).1 = r.q 0 ∧ M.rank s0 < M.rank s := by
  obtain ⟨-, -, l1, l2⟩ := M.accepted H o p h
  obtain ⟨-, -, l1', l2'⟩ := M.accepted H' o' p' h'
  have e1 := (Rec.of_q e).1
  have e2 : o.rc.hd = o'.rc.hd := Sum.inl.inj (Qry.step.inj e).2.2.1
  by_cases lf : S.leaf o.rc.id
  · obtain rfl := Option.some.inj (hc.symm.trans (l1 lf c (l2 c R hc).1))
    exact ⟨(Option.some.inj (hc'.symm.trans (l1' (e1 ▸ lf) c (l2' c R' hc').1))).symm, by simp⟩
  obtain ⟨-, ⟨m, ρ, n1⟩, -⟩ := (l2 c R hc).2 lf
  obtain ⟨-, ⟨m', ρ', n2⟩, -⟩ := (l2' c R' hc').2 (e1 ▸ lf)
  obtain ⟨s1, h1, q1⟩ := M.mem_L.mp n1
  obtain ⟨s2, h2, q2⟩ := M.mem_L.mp n2
  obtain ⟨h3, lt⟩ := back nc h1 on on' (by rw [q]; exact ⟨lf, c, (l2 c R hc).1, rfl⟩)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (link_inj nc' h3 h2 (congrArg (S.nm · c) e2))
  have ek : R.map S.key = R'.map S.key := Qry.name.inj (Prod.mk.inj (q1.symm.trans q2)).1
  have key : ∀ (j : ℕ) r, R[j]? = some r → R'[j]? = some r ∧
      ∃ s0, M.On s0 H ∧ (M.t.qry s0).1 = r.q 0 ∧ M.rank s0 < M.rank s := fun j r hj => by
    have := congrArg (·[j]?) ek
    simp only [List.getElem?_map, hj, Option.map_some] at this
    obtain ⟨r', hj', k⟩ := Option.map_eq_some_iff.mp this.symm
    obtain ⟨_, c1, rfl⟩ := h.child hc hj
    obtain ⟨_, c2, rfl⟩ := h'.child hc' hj'
    obtain ⟨e, s0, a, b, c⟩ := rec_eq nc nc' (M.accepted H _ _ c1).1 (M.accepted H' _ _ c2).1 ⟨_, h1⟩ ⟨_, h3⟩
      (by rw [q1]; exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hj))) k.symm
    exact ⟨e ▸ hj', s0, a, b, c.trans lt⟩
  refine ⟨List.ext_getElem? fun j => ?_, fun j r hj => (key j r hj).2⟩
  cases hj : R[j]? with
  | some r => exact (key j r hj).1.symm
  | none =>
    have := congrArg List.length ek
    simp only [List.length_map] at this
    exact (List.getElem?_eq_none (this ▸ List.getElem?_eq_none_iff.mp hj)).symm
/-- The queries of a fresh occurrence were all sampled. -/
theorem sampled (nc : ¬ M.Clash H) {r : S.Rec} (c : S.Chain (M.L H) r) (f : S.Fresh (M.L H) r) :
    ∀ i ≤ S.last r.id, ∃ s, (s, (r.st i).lk, (r.st i).ρ) ∈ M.t.log H ∧ M.t.qry s = (r.q i, none) := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨s, h1, q1⟩ := chain_at c hi
    obtain ⟨a, f⟩ := f
    obtain ⟨s', h2, q2⟩ := M.mem_L.mp f
    obtain ⟨rfl, -⟩ := Prod.mk.inj (uniq h1 h2 (q1.trans (congrArg Prod.fst q2).symm))
    exact ⟨s, h1, q2⟩
  | succ i ih =>
    intro hi
    obtain ⟨_ | ρ, h⟩ := c.2 _ hi
    · exact M.mem_L.mp h
    · obtain ⟨_, _, _, _, _, e, -, pr⟩ := M.prog H _ _ _ h
      obtain ⟨q', ρ', ρ'', h'⟩ := pr _ (Qry.step.inj e).2.2.1.symm
      obtain ⟨s', h2, q2⟩ := M.mem_L.mp h'
      obtain ⟨s, h1, q1⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨rfl, -⟩ := Prod.mk.inj (link_inj nc h1 h2 rfl)
      cases (Prod.mk.inj (q1.symm.trans q2)).2
theorem node_fresh {r : S.Rec} (c : S.Chain (M.L H) r) (n : ¬ S.leaf r.id) : S.Fresh (M.L H) r := by
  obtain ⟨_ | ρ, h⟩ := c.2 0 (Nat.zero_le _)
  · exact ⟨_, h⟩
  · obtain ⟨_, _, _, _, _, e, lf, -⟩ := M.prog H _ _ _ h
    exact absurd ((Qry.step.inj e).1 ▸ lf) n

theorem P_link (q : S.Ask) (F : Finset S.Link) :
    (S.oracle.law q).P (fun a => a.1 ∈ F) ≤ #F * (1 / Fintype.card S.Link) := by
  simp only [oracle, Law.P, Law.E_prod, Law.E_const]
  simp only [Law.E, Law.uniform, ← mul_sum, sum_ind]
  simp [mul_comm]
variable (M) in
/-- Order, probability of a clash. -/
theorem clash_prob (Q T : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (hT : ∀ s, #(M.flds s) ≤ T) (QT : Q ≤ T) :
    M.law.P M.Clash ≤ 1.5 * Q * T / Fintype.card S.Link := by
  have l0 : (0 : ℝ) ≤ 1 / Fintype.card S.Link := by positivity
  refine (M.t.union S.oracle fun s a => a.1 ∈ M.flds s ∨ ∃ e' ∈ M.t.past s, e'.2.1 = a.1).trans ((sum_le_sum
    (g := fun s => M.reach s * ((T + M.rank s : ℕ) * (1 / Fintype.card S.Link))) fun s _ =>
      mul_le_mul_of_nonneg_left ?_ (M.t.reach_nonneg _ s)).trans ?_)
  · refine le_trans (Law.P_mono _ fun a h => ?_) ((P_link _ (M.flds s ∪ ((M.t.past s).map (·.2.1)).toFinset)).trans ?_)
    · exact mem_union.mpr (h.imp id fun h => List.mem_toFinset.mpr (List.mem_map.mpr h))
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_union_le _ _).trans (add_le_add (hT s)
      ((List.toFinset_card_le _).trans (List.length_map _).le)))) l0
  have e := M.t.lift_ans S.oracle fun s _ => ((T + M.rank s : ℕ) : ℝ)
  simp only [Law.E_const] at e
  simp only [← mul_assoc, ← sum_mul, ← e]
  rw [div_eq_mul_one_div (1.5 * _ * _)]
  refine mul_le_mul_of_nonneg_right (Law.E_le _ fun H => ?_) l0
  have h1 := M.t.past_sum H
  have h2 := (M.t.log_length H).trans (hQ H)
  have h3 : 2 * ((M.t.log H).map fun e => T + M.rank e.1).sum ≤ 3 * (Q * T) := by
    simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, rank]
    nlinarith [Nat.mul_le_mul h2 (h2.trans QT), Nat.mul_le_mul_right T h2]
  have h4 : ((2 * ((M.t.log H).map fun e => T + M.rank e.1).sum : ℕ) : ℝ) ≤ (3 * (Q * T) : ℕ) := Nat.cast_le.mpr h3
  simp only [Nat.cast_mul, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_ofNat] at h4
  linarith
end Main
end TapeTheorems.CompiledLine

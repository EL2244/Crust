import LedgerRules.CoverageFormsJobs
/-! Coverage: opened runs, keys, notes, fee slots, cells. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def t24 (p : Plan) (ow : Nat → Bool) (i r : Bool) (a : AllowedLeakage.Act) : D := if !ow a.r then (if r then .w (2, .plnW a.r a.i) else .nil) else
  .tup 24 [.w (2, .plnW a.r a.i), .n (if a.spend then 1 else 0), opening a.n, if a.spend then akD a.n.key else .nil,
    if i && a.spend && a.r = p.me then .n ((a.n.key.map (·.2)).getD 0) else .nil]
theorem planD_eq (on p ow i r) : planD on p ow i r = [listed on p (p.acts.map (t24 p ow i r)),
   if ow p.f then .cons (.w (2, .feW p.f)) (opening p.chg) else if p.cap > 0 && r then .w (2, .feW p.f) else .nil] := rfl
variable {c : Cx} (S : Std c.on) (d : DL c.on c.C c.T c.T' c.R c.π)
include d
theorem t24_inv {p p' ow ow' i i' r r' x y} (h : DM c.Rb (t24 p ow i r x) (t24 p' ow' i' r' y)) :
    ow x.r = ow' y.r ∧ (ow x.r = true → c.oa x y) ∧ (r = true → c.ds x y) := by
  unfold t24 at h
  cases a : ow x.r <;> cases b : ow' y.r <;> cases r <;> cases r' <;>
    simp only [a, b, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, Doc.tup, Doc.list, dm_cons, dm_w, dm_n,
      no_nil_w, no_w_nil, no_nil_cons, no_cons_nil, no_w_cons, no_cons_w] at h <;> simp only [Bool.false_eq_true, false_imp_iff, true_and, and_true, true_imp_iff]
  · exact d.pi _ _ h.1 (by simp) (by simp)
  all_goals
    have e : x.spend = y.spend := by have := h.2.2.1; cases p : x.spend <;> cases q : y.spend <;> simp [p, q] at this ⊢
    have ds : c.ds x y := d.pi _ _ h.2.1.1 (by simp) (by simp)
    have o : c.oa x y := ⟨e, ds, h.2.2.2.1, fun s => by have := h.2.2.2.2.1; simpa [← e, s] using this⟩
    first | exact o | exact ⟨o, ds⟩
include S
/-- all plan words of a press, plan file or part are matched, place by place if both are shuffled by the box -/
theorem cov_desc {p p' ow ow' i i'} (u : Full p) (h : All2 (DM c.Rb) (planD c.on p ow i true) (planD c.on p' ow' i' true)) :
    ((∀ x ∈ p.acts, ∃ y ∈ p'.acts, c.ds x y ∧ ow x.r = ow' y.r) ∧
      (p.ord ≠ [] → p'.ord ≠ [] → All2 (SlotM (fun x y => c.ds x y ∧ ow x.r = ow' y.r) p p') p.ord p'.ord)) ∧
    ow p.f = ow' p'.f ∧ (ow p.f = true ∨ p.cap > 0 → c.Rb (2, .feW p.f) (2, .feW p'.f)) := by
  rw [planD_eq, planD_eq] at h
  cases h with | cons h1 h => cases h with | cons h2 _ =>
  have n : ∀ {p ow i} a, t24 p ow i true a ≠ .nil ∧ ∀ k, t24 p ow i true a ≠ .n k := fun a => by unfold t24; split <;> simp [Doc.tup]
  refine ⟨list_cov S u n n h1 fun x _ y _ h => ⟨(t24_inv d h).2.2 rfl, (t24_inv d h).1⟩, ?_⟩
  cases a : ow p.f <;> cases b : ow' p'.f <;> by_cases e : p.cap > 0 <;> by_cases e' : p'.cap > 0 <;> simp [a, b, e, e'] at h2 ⊢ <;> first | exact h2 | exact h2.1
variable (G : c.FitShape) (G' : c.symm.FitShape)
include G G'
theorem own_tot {j j' p p' i i' r r'} (a : Opn c.C c.T j p) (a' : Opn c.C c.T' j' p')
    (h : All2 (DM c.Rb) (planD c.on p (own p) i r) (planD c.on p' (own p') i' r')) (t) (l : t < c.X.n p.me) :
    ∃ t', c.al.am p.me t p'.me t' ∧ c.oa (c.orig p.me t) (c.symm.orig p'.me t') := by
  obtain ⟨o, u, _, w, _⟩ := G.opn _ _ a; obtain ⟨_, u', _, w', _⟩ := G'.opn _ _ a'
  rw [planD_eq, planD_eq] at h
  cases h with | cons h1 _ =>
  have m := (w (c.orig p.me t)).1 (List.mem_map_of_mem (List.mem_range.2 l))
  have z : own p (c.orig p.me t).r = true := by simp [own, m.2]
  obtain ⟨y, s, k⟩ := listed_tot S o h1 m.1 (by simp [t24, z, Doc.tup]) (by simp [t24, z, Doc.tup])
  have k := t24_inv d k
  obtain ⟨t', l', rfl⟩ := List.mem_map.1 ((w' y).2 ⟨s, by simpa [own] using k.1.symm.trans z⟩)
  exact ⟨t', ⟨⟨u, l, (k.2.1 z).2.1⟩, u', List.mem_range.1 l', (k.2.1 z).2.1⟩, k.2.1 z⟩
theorem op_half {j j' p p' i i' r r'} (a : Opn c.C c.T j p) (a' : Opn c.C c.T' j' p')
    (h : All2 (DM c.Rb) (planD c.on p (own p) i r) (planD c.on p' (own p') i' r'))
    (O : (p.ord ≠ [] ∧ p'.ord ≠ []) ∨ ∀ t t', c.al.am p.me t p'.me t' → t = t') : c.op p.me p'.me := by
  have x := own_tot S d G G' a a' h
  have y := own_tot (c := c.symm) S d.symm G' G a' a (MoveVerdicts.imp (MoveVerdicts.flip h) fun _ _ _ _ h => Cx.dm_symm h)
  obtain ⟨_, u, w, _, k⟩ := G.opn _ _ a; obtain ⟨_, u', w', _, k'⟩ := G'.opn _ _ a'; simp only [Cx.symm] at k'
  rw [planD_eq, planD_eq] at h
  cases h with | cons h1 h => cases h with | cons h2 _ =>
  refine ⟨u, ⟨j, p, a, rfl⟩, ?_, fun f f' => ?_⟩
  · rcases O with ⟨o, o'⟩ | O
    · rw [listed_eq S o, listed_eq S o'] at h1
      have h1 := MoveVerdicts.filter (dm_list h1) fun _ _ h => dm_isC h
      rw [mine_eq fun a => by unfold t24; cases own p a.r <;> cases r <;> rfl, mine_eq fun a => by unfold t24; cases own p' a.r <;> cases r' <;> rfl] at h1
      exact w o ▸ w' o' ▸ MoveVerdicts.imp (MoveVerdicts.unmap h1) fun x s y t h => (t24_inv d h).2.1 (List.mem_filter.1 s).2
    · have n : c.symm.X.n p'.me = c.X.n p.me := by
        refine Nat.le_antisymm (Nat.le_of_not_lt fun l => ?_) (Nat.le_of_not_lt fun l => ?_)
        · obtain ⟨t, m, _⟩ := y _ l; have := O _ _ m.symm; have := m.2.2.1; simp only [Cx.symm] at this; omega
        · obtain ⟨t, m, _⟩ := x _ l; have := O _ _ m; have := m.2.2.1; omega
      unfold Cx.acts; rw [n]
      exact all2_map fun t l => by obtain ⟨t', m, o⟩ := x t (List.mem_range.1 l); rwa [← O _ _ m] at o
  · simp only [own, (k f).1, (k' f').1, (k f).2, (k' f').2, decide_true, if_true, dm_cons, dm_w] at h2
    exact ⟨d.pi _ _ h2.1.1 (by simp) (by simp), h2.2⟩
/-- A job, a press or a plan file opens matched runs, if the box or the choice of orders aligns their places. -/
theorem cov_op {j p p' i i' r r'} (a : Opn c.C c.T j p) (a' : Opn c.C c.T' j p')
    (h : All2 (DM c.Rb) (planD c.on p (own p) i r) (planD c.on p' (own p') i' r'))
    (O : (p.ord ≠ [] ∧ p'.ord ≠ []) ∨ ∀ t t', c.al.am p.me t p'.me t' → t = t') :
    c.al.op p.me p'.me ∧ (j = false → c.al.prs p.me p'.me) := by
  have x := op_half S d G G' a a' h O
  have y := op_half (c := c.symm) S d.symm G' G a' a (MoveVerdicts.imp (MoveVerdicts.flip h) fun _ _ _ _ h => Cx.dm_symm h)
    (O.imp And.symm fun O t t' m => (O _ _ m.symm).symm)
  exact ⟨⟨x, y⟩, fun e => by subst e; exact ⟨⟨x, p, a, rfl⟩, y, p', a', rfl⟩⟩
omit S d G' in
theorem job_pak {p t a} (o : Opn c.C c.T true p) (s : c.X.sp p.me t) (k : (c.X.at_ p.me t).n.key = some a) : a ∈ paks c.C c.T := by
  have m := ((G.opn _ _ o).2.2.2.1 (c.orig p.me t)).1 (List.mem_map_of_mem (List.mem_range.2 s.1))
  refine sh_paks (.inr ⟨p, o, ?_⟩)
  simp only [inKeys, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨_, m.1, by simp [Cx.orig, s.2, k]⟩
omit S d in
/-- a job shows nk, a press bl, of the keys that are spent from -/
theorem cov_keys {Rk} (g : GoodR c.X c.Y c.al Rk) {r r' t a a'} (o : c.al.op r r') (s : c.X.sp r t) (k : (c.X.at_ r t).n.key = some a)
    (k' : (c.Y.at_ r' t).n.key = some a') : (∀ p p', Opn c.C c.T true p → Opn c.C c.T' true p' → p.me = r → p'.me = r' → c.al.ky 2 a a') ∧
    (c.al.prs r r' → c.al.ky 3 a a') := by
  obtain ⟨_, n, q, _⟩ := (g.op _ _ o).2.2.2.2 t s.1
  replace q := q a a' s.2 k k'; have z := (g.nt _ _ n).2.2; simp only [k, k'] at z
  have s' : c.Y.sp r' t := ⟨(g.op _ _ o).2.2.1.2.1 ▸ s.1, ((g.op _ _ o).2.2.2.2 t s.1).1 ▸ s.2⟩
  refine ⟨?_, fun p => ⟨⟨by omega, q.1.2.1, by simp, fun _ => .inl ⟨r, t, p.1.2, s, k⟩, by simp⟩, by omega, q.2.2.1, by simp, fun _ => .inl ⟨r', t, p.2.2, s', k'⟩, by simp⟩⟩
  rintro p p' u u' rfl rfl
  exact ⟨⟨by omega, q.1.2.1, fun _ => ⟨job_pak G u s k, z.1.2.1⟩, by simp, by simp⟩, by omega, q.2.2.1,
    fun _ => ⟨job_pak (c := c.symm) G' u' s' k', z.2.2.1⟩, by simp, by simp⟩
omit S G G' in
theorem cov_fe (F : c.Fits) (F' : c.symm.Fits) (K : c.on .kOfee = true) {z z' r r' m m'} (n : z ≠ 3) (n' : z' ≠ 3) (h : c.Rb (z, .feW r) (z', .feW r'))
    (u : c.X.run r ∧ c.X.hf r = true) (u' : c.Y.run r' ∧ c.Y.hf r' = true) (f : (r, m) ∈ fees c.T) (f' : (r', m') ∈ fees c.T') : c.al.fe r r' := by
  have p := d.pi _ _ h.1 n n'
  have a := F.fees _ f u.2; have b := F'.fees _ f' u'.2; simp only at a b; subst a b
  exact ⟨⟨u.1, u.2, p, .inr (.inr (.inr ⟨K, f, h.2.1⟩))⟩, u'.1, u'.2, p, .inr (.inr (.inr ⟨K, f', h.2.2⟩))⟩
/-- the recursive design's layout: the cell at place g of the bundle is cell j of the run that owns its first action; the fee run closes the bundle -/
def Lay (c : Cx) (p : Plan) : Prop := ∀ g a, g * c.X.C < p.ord.length → p.acts[p.ord.getD (g * c.X.C) 0]? = some a →
  ∃ j, j < c.X.c a.r ∧ Loc c a (j * c.X.C) ∧ (j + 1 = c.X.c a.r ∧ c.X.hf a.r = true ↔ p.ord.length ≤ (g + 1) * c.X.C) ∧ (c.X.hf a.r = true → a.r = p.f)
omit S G G' in
theorem cov_cell {p p' P} (C : c.X.C = c.Y.C) (L : Lay c p) (L' : Lay c.symm p') (h : All2 (SlotM P p p') p.ord p'.ord) (ds : ∀ x y, P x y → c.ds x y)
    (fe : c.X.hf p.f = true → c.Y.hf p'.f = true → c.al.fe p.f p'.f) {g a} (l : g * c.X.C < p.ord.length)
    (e : p.acts[p.ord.getD (g * c.X.C) 0]? = some a) : ∃ b j j', p'.acts[p'.ord.getD (g * c.X.C) 0]? = some b ∧
      Loc c a (j * c.X.C) ∧ Loc c.symm b (j' * c.X.C) ∧ c.al.cl a.r j b.r j' := by
  have k := MoveVerdicts.get h 0 0 _ l; have n := MoveVerdicts.len h
  unfold SlotM at k; rw [e] at k
  cases e' : p'.acts[p'.ord.getD (g * c.X.C) 0]? <;> simp only [e'] at k
  rename_i b
  have C' : c.symm.X.C = c.X.C := C.symm
  obtain ⟨j, j1, j2, j3, j4⟩ := L g a l e; obtain ⟨i, i1, i2, i3, i4⟩ := L' g b (C' ▸ n ▸ l) (C' ▸ e')
  rw [C'] at i2; rw [C', ← n] at i3
  have am := am_of d (ds _ _ k) j2 i2
  have f : c.X.hf a.r = true → c.Y.hf b.r = true → c.al.fe a.r b.r := fun x y => by
    have := fe (j4 x ▸ x) (i4 y ▸ y); rwa [← j4 x, ← i4 y] at this
  refine ⟨b, j, i, rfl, j2, i2, ⟨j1, am.1, fun q => ?_⟩, i1, by rw [C']; exact am.2, fun q => ?_⟩
  · have := i3.2 (j3.1 q); exact ⟨f q.2 this.2, this.1⟩
  · have := j3.2 (i3.1 q); exact ⟨(f this.2 q.2).symm, this.1⟩
end LedgerRules.Priv.TallyMatch

import LedgerRules.LeakTheorem
import LedgerRules.DeliveryMatching
import LedgerRules.ShowBags
/-! The design's leak: the privacy theorem for it, move by move; heights; the alignment built from equal leaks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def par (z : LEv) : Option Nat := match (flat z).head? with | some (.block _ p _ _) => some p | _ => none
def hstep (l : List Nat) (z : LEv) : List Nat := match par z with | some p => l ++ [l.getD p 0 + 1] | none => l
def honB : Ev → Bool | .block _ _ _ _ _ false _ => false | _ => true
theorem step_h (g : CoreLeakView.Dial) (s : CoreLeakView.S) (e : Ev) : ∃ z k x, (CoreLeakView.lowerEv g s e).t.out = z :: s.t.out ∧ (CoreLeakView.lowerEv g s e).ok = k :: s.ok ∧
    (CoreLeakView.lowerEv g s e).ex = x :: s.ex ∧ (honB e = true → (∀ b p n u v c, e = .block b p n u v true c → k = some c) →
      (CoreLeakView.lowerEv g s e).t.nodes.map (·.path.length) = hstep (s.t.nodes.map (·.path.length)) z) := by
  cases e with
  | block b p n u v hon ok =>
    cases hon
    · cases ok <;> exact ⟨_, _, _, rfl, rfl, rfl, nofun⟩
    · simp only [CoreLeakView.lowerEv, if_true, CoreLeakView.put?]
      generalize (if (true && _) = true then why [] _ else why _ _) = no
      by_cases z : no = 0 <;> cases ok <;> simp only [z, if_true, if_false] <;> refine ⟨_, _, _, rfl, rfl, rfl, fun _ h => ?_⟩ <;>
        have := h _ _ _ _ _ _ rfl <;> simp [z] at this
      · have : (s.t.node p).path.length = (s.t.nodes.map (·.path.length)).getD p 0 := by
          simp only [Tab.node, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s.t.nodes[p]? <;> rfl
        show List.map _ (s.t.nodes ++ [_]) = _ ++ [_]
        rw [List.map_append, ← this]; rfl
      · rfl
  | reveal x => cases x <;> simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> exact ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | credit a n t c =>
    simp only [CoreLeakView.lowerEv]
    split <;> refine ⟨_, _, _, rfl, rfl, rfl, fun _ _ => ?_⟩ <;> (split <;> (try split) <;> rfl)
  | _ => simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> (try split) <;> exact ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl⟩
/-- heights are read off the blocks' parents -/
theorem run_h (g : CoreLeakView.Dial) : ∀ l : List Ev, let s := CoreLeakView.run g l.reverse; s.ok.length = l.length ∧ s.ex.length = s.t.out.length ∧
    (l.all honB = true → CoreLeakView.agrees g l.reverse = true → s.t.nodes.map (·.path.length) = s.t.out.reverse.foldl hstep [1])
  | [] => ⟨rfl, rfl, fun _ _ => rfl⟩
  | e :: l => by
    obtain ⟨p, p', q⟩ := run_h g l
    obtain ⟨z, k, x, a, b, b', c⟩ := step_h g (CoreLeakView.run g l.reverse) e
    have r : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    refine ⟨by rw [r, b]; simp [p], by rw [r, a, b']; simp [p'], fun h ag => ?_⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold CoreLeakView.agrees at ag q
    rw [r, b, List.reverse_cons, List.reverse_cons, List.zip_append (by simp [p]), List.all_append, Bool.and_eq_true] at ag
    rw [r, a, List.reverse_cons, List.foldl_append, ← q h.2 ag.1]
    exact c h.1 fun _ _ _ _ _ _ e => by subst e; simpa using ag.2
theorem seen_head {C} : ∀ {z x}, (flat z).head? = some x → seen C z = seen C x := by
  intro z; induction z with
  | both a b p _ =>
    intro x h
    have : ∀ z, flat z ≠ [] := fun z => by induction z <;> simp_all [flat]
    cases e : flat a with
    | nil => exact absurd e (this a)
    | cons y l => simp [flat, e] at h; exact p (by simp [e, h])
  | _ => intro x h; simp [flat] at h; rw [h]
theorem form_till {on R f f'} (S : Std on) (h : DM R (form on f) (form on f')) : f.p.ext.till = f'.p.ext.till := by
  simp only [form, S.t .ext (by decide), Doc.tup, Doc.list, dm_cons, dm_n, num, extD, if_true, Int.natCast_inj] at h; exact h.2.2.2.1.2.1
/-- a shown form carries its expiry, index and anchor -/
theorem tag_eq {g R y y'} (D : DOk g) (h : DM R (form (CoreLeakView.on g) (CoreLeakView.tagF g y)) (form (CoreLeakView.on g) (CoreLeakView.tagF g y'))) :
    y.1.p.ext.till = y'.1.p.ext.till ∧ y.1.e = y'.1.e ∧ y.2 = y'.2 := by
  have := form_till (std_K D).1 h; simp only [CoreLeakView.tagF, D.has, if_true] at this
  exact ⟨(cp_inj this).1, cp_inj (cp_inj this).2⟩
theorem MoveVerdicts.map {S : γ → δ → Prop} {f : α → γ} {h : β → δ} {l m} (a : All2 (fun x y => S (f x) (h y)) l m) : All2 S (l.map f) (m.map h) := by
  induction a with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem par_half {on C R} (S : Std on) (pa : on .parent = true) (ch : .chain ∈ C) {z z' p} (h : EM on C R z z') (e : par z = some p) : par z' = some p := by
  unfold par at e ⊢; split at e <;> cases e
  rename_i q; have a := (h (by rw [seen_head q]; simpa [seen] using ch)).2
  have l := @leaf_flat z'
  generalize flat z = u at a q; generalize flat z' = w at a l
  cases a with
  | nil => cases q
  | cons a _ => cases q; obtain ⟨_, _, _, _, rfl, b, _⟩ := cov_block S (l (.head _)) a; simp [b pa]
theorem ht_of {s s' : CoreLeakView.S} {u w} (a : s.t.nodes.map (·.path.length) = u.foldl hstep [1]) (b : s'.t.nodes.map (·.path.length) = w.foldl hstep [1])
    (p : All2 (fun z z' => par z = par z') u w) : s.t.nodes.length = s'.t.nodes.length ∧ ∀ n, CoreLeakView.ht s n = CoreLeakView.ht s' n := by
  have : s.t.nodes.map (·.path.length) = s'.t.nodes.map (·.path.length) := by
    rw [a, b]; clear a b; generalize [1] = l
    induction p generalizing l with | nil => rfl | cons q _ ih => simp only [List.foldl_cons, hstep, q]; exact ih _
  refine ⟨by simpa using congrArg List.length this, fun n => ?_⟩
  have := congrArg (·[n]?) this; simp only [List.getElem?_map] at this
  unfold CoreLeakView.ht Tab.node; cases p : s.t.nodes[n]? <;> cases q : s'.t.nodes[n]? <;> simp [p, q] at this ⊢; rw [this]
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} (k : KK g s s' c π0)
include k
theorem xm {z z'} (m : z ∈ zs s) (m' : z' ∈ zs s') (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) : DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2 := by
  have u := p.2; simp only [exS, v, (p.1 v).1, if_true] at u
  cases e : z.2 with
  | host q => obtain ⟨q', e', ac, ky⟩ := host_pair k m m' p e
              rw [e']; exact ⟨ac, fun a a' h h' => by obtain ⟨b, i, _, ky⟩ := ky a h; rw [h'] at i; cases i; exact ky⟩
  | opened j r =>
    obtain ⟨r', e', h, h', op, pr, co, _, ac⟩ := opn_pair k m m' p v e
    rw [e']; refine ⟨rfl, (op_same k h h' op).2.1, co, ?_⟩; rintro rfl
    have o := (k.y.one (2 * r')).2.2.2; simp only [Cx.symm] at o
    rw [(q_facts k.x h).2.1, (q_facts k.y h').2.1, (k.x.one _).2.2.2, o, (run2 k.x h).2, (run2 k.y h').2, (k.x.cl r h).1]
    refine ⟨(k.rh _ _).2.1.2 (pr nofun).1, fun t => ac (by simpa using t) nofun ?_, (pr nofun).2⟩
    simp only [Au, aus, Bool.or_eq_true, List.contains_iff_mem, List.mem_filterMap, List.mem_map]
    exact .inl ⟨_, ⟨z, m, rfl⟩, by simpa [exS, v, e] using t⟩
  | ask a b d f i =>
    cases e' : z'.2 <;> simp [e, e', exD, Doc.list, Int.natCast_inj, DeliverySim.XM] at u ⊢
    rename_i a' _ _ _ _; exact ⟨by cases a <;> cases a' <;> simp at u ⊢, u.2⟩
  | _ => cases e' : z'.2 <;> simp [e, e', exD, Doc.list, Int.natCast_inj, DeliverySim.XM] at u ⊢ <;> exact u
theorem ht_eq (ch : .chain ∈ c.C) (a : s.t.nodes.map (·.path.length) = s.t.out.reverse.foldl hstep [1])
    (b : s'.t.nodes.map (·.path.length) = s'.t.out.reverse.foldl hstep [1]) : s.t.nodes.length = s'.t.nodes.length ∧ ∀ n, CoreLeakView.ht s n = CoreLeakView.ht s' n := by
  have p : c.on .parent = true := k.x.on.1 ▸ (std_K k.D).2.2.2
  refine ht_of a b ?_; rw [← zs_fst k.x, ← zs_fst k.y]
  exact MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (posK k).1 (MoveVerdicts.flip (posK k.symm).1)) fun _ _ _ _ h =>
    Option.ext fun _ => ⟨par_half (stdK k) p ch h.1.1, par_half (stdK k) p ch h.2.1⟩)
variable (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) (z' : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.Y.pre r ∧ x.1 % 3 = 0)
include z z' in
/-- The privacy theorem for the design's leak, with nothing said of the coalition's words. ad: from got_match. -/
theorem lk_privacy_free (ad : All2 (fun y y' => c.al.nt y.2 y'.2) s.t.got s'.t.got) : GoodR c.X c.Y c.al (fun _ _ => True) ∧ GoodR c.Y c.X c.symm.al (fun _ _ => True) ∧ SELeak c.X c.Y c.al ∧
    All2 (fun z z' => EvC c z.1 z'.1 ∧ (seen c.C z'.1 = true → seen c.C z.1 = true) ∧ (seen c.C z.1 = true → DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2)) (zs s) (zs s') := by
  have L : c.SideR fun _ _ => True := ⟨(fitsK k.x).1, (fitsK k.x).2.1, (fitsK k.x).2.2, extraK k (fun _ => trivial)
    (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem ad y m; ⟨y', u, n, trivial, trivial⟩) z⟩
  have L' : c.symm.SideR fun _ _ => True := ⟨(fitsK k.y).1, (fitsK k.y).2.1, (fitsK k.y).2.2, extraK k.symm (fun _ => trivial)
    (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem (MoveVerdicts.flip ad) y m; ⟨y', u, n.symm, trivial, trivial⟩) z'⟩
  refine ⟨good (stdK k) k.d L.F L'.F L.E, good (c := c.symm) (stdK k.symm) k.d.symm L'.F L.F L'.E, set_of_leak (stdK k) k.d L.F L'.F L.E L'.E,
    MoveVerdicts.imp (MoveVerdicts.and (posK k).1 (MoveVerdicts.flip (posK k.symm).1)) fun y m y' m' h =>
    ⟨fun v => ⟨(h.1.1 v).1, MoveVerdicts.imp (h.1.1 v).2 fun x u w t q => ?_⟩, fun v => (h.2.1 v).1, xm k m m' h.1⟩⟩
  exact cov (stdK k) (k.x.on.1 ▸ (std_K k.D).2.1) k.d L L' (shK k m v u) (shK k.symm m' (h.1.1 v).1 t) q
/-- The theorem at the design's leak. -/
theorem lk_privacy (hk : ∀ i, RK c.X c.Y c.al (c.X.hk i) (c.Y.hk i)) (hk' : ∀ i, RK c.Y c.X c.symm.al (c.Y.hk i) (c.X.hk i))
    (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) (z' : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.Y.pre r ∧ x.1 % 3 = 0)
    (ad : All2 (fun y y' => c.al.nt y.2 y'.2 ∧ RK c.X c.Y c.al (c.X.psi y.2.cls) (c.Y.psi y'.2.cls) ∧ RK c.X c.Y c.al (c.X.rcm y.2.cls) (c.Y.rcm y'.2.cls) ∧
      RK c.Y c.X c.symm.al (c.Y.psi y'.2.cls) (c.X.psi y.2.cls) ∧ RK c.Y c.X c.symm.al (c.Y.rcm y'.2.cls) (c.X.rcm y.2.cls)) s.t.got s'.t.got) :
    c.Side ∧ c.symm.Side ∧ Hy c.X c.Y c.al ∧ All2 (fun z z' => EvC c z.1 z'.1 ∧ (seen c.C z'.1 = true → seen c.C z.1 = true) ∧
      (seen c.C z.1 = true → DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2)) (zs s) (zs s') :=
  have L : c.Side := ⟨(fitsK k.x).1, (fitsK k.x).2.1, (fitsK k.x).2.2, extraK k hk (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem ad y m; ⟨y', u, n.1, n.2.1, n.2.2.1⟩) z⟩
  have L' : c.symm.Side := ⟨(fitsK k.y).1, (fitsK k.y).2.1, (fitsK k.y).2.2, extraK k.symm hk' (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem (MoveVerdicts.flip ad) y m; ⟨y', u, n.1.symm, n.2.2.2⟩) z'⟩
  ⟨L, L', hy_of_leak (stdK k) k.d L.F L'.F L.E L'.E, (lk_privacy_free k z z' (MoveVerdicts.imp ad fun _ _ _ _ h => h.1)).2.2.2⟩
omit k
def mkCx (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (C : List LedgerRules.Role) (X Y : LeakWd) (τ τ' : List Nat) (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (π π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) : Cx :=
  let c : Cx := { on := CoreLeakView.on g, C, T := CoreLeakView.lower g s C, T' := CoreLeakView.lower g s' C, X, Y, R, π, ix := ixK s, iy := ixK s', rx := rxK τ, ry := rxK τ'
                  hx := fun a => (.pak a, .host a.1) ∈ zs s, hy := fun a => (.pak a, .host a.1) ∈ zs s'
                  ac := fun p p' => π0 (.party p) (.party p') ∧ Au g s C p = true ∧ Au g s' C p' = true
                  rh := fun _ _ => False, pf := fun _ _ => False, kf := fun _ _ => False, lk := fun _ _ _ _ => False, cd := fun _ _ _ _ => False }
  { c with rh := c.al.op, pf := c.al.prs }
def HK (g : CoreLeakView.Dial) (C : List LedgerRules.Role) (x y : List Ev) : Prop := ∃ R π π0, ∀ X Y τ τ',
    let c := mkCx g (CoreLeakView.run g x) (CoreLeakView.run g y) (.chain :: C) X Y τ τ' R π π0
    KX g (CoreLeakView.run g x) c → KX g (CoreLeakView.run g y) c.symm → X.C = Y.C → KK g (CoreLeakView.run g x) (CoreLeakView.run g y) c π0
theorem kk_of_iso (D : DOk g) {C x y} (h : LeakEq (leakK g C x) (leakK g C y)) : HK g C x y := by
  obtain ⟨R, π, π0, d, B, sub, ex⟩ := dk_of_iso D h
  exact ⟨R, π, π0, fun X Y τ τ' a b e => ⟨D, d, B, sub, ex, a, b, e, fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩⟩
#print axioms lk_privacy
#print axioms kk_of_iso
end LedgerRules.Priv.TallyMatch

import LedgerRules.RefusalByteBound
/-! Link from ClB and a parse; Matched at every step from the two clauses and the challenger's check. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Law.RefusalLaw
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {A : Type} {D : Design} {accts : List Acct} {roles : List Role} {mde : Mode} {P : List Ev → Bool} {L : Leak} {w w' : A → Ev × Nat} {Lq : List A → Prop}
abbrev Mv (p : Play D accts roles) := Move (D Term (symOps p.lt))
abbrev env (p : Play D accts roles) := symEnv accts roles p.lt
/-- the move m, if taken, is the request e -/
def Is (p : Play D accts roles) (m : Mv p) (e : Ev × Nat) : Prop := m.disk = e.2 ∧ ∀ v, step (env p) p.w m = some v → v.ev.head?.map Ev.req = some e.1
variable (D accts roles w w' Lq) in
/-- PARSE: a move taken on the right is formed, and the mate of its document is a formed move on the left with the left request -/
def Form : Prop := ∀ (t t' : Tape A) a d (p q : Play D accts roles) (m : Mv q), On w t p → On w' t' q → t'.rq = t.rq → Lq (t.rq ++ [a]) →
  (step (env q) q.w m).isSome = true → Is q m (w' a) → OEq p.lt q.lt (p.seen 0 [d]) (q.seen 0 [m.input]) →
  m.formed (env q) q.w = true ∧ ∃ m0 : Mv p, m0.input = d ∧ m0.formed (env p) p.w = true ∧ Is p m0 (w a)
/-- ClB: the clause on the pairs G, for documents in Wf -/
def ClB (G : Play D accts roles → Play D accts roles → Prop) (Wf : Doc Term → Prop) : Prop := ∀ p q, G p q → ∀ (m0 : Mv p) (m1 : Mv q), Wf m0.input → Wf m1.input →
  m0.formed (env p) p.w = true → m1.formed (env q) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
  (step (env p) p.w m0).isSome = (step (env q) q.w m1).isSome
theorem split {t : Tape A} {a d v} {p : Play D accts roles} (h : On w (t.push a d v) p) : ∃ q : Play D accts roles, q.lt = p.lt ∧ On w t q ∧
    ∃ m : Mv q, m.input = d ∧ (step (env q) q.w m).isSome = true ∧ Is q m (w a) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨ms, m, u, r, e, z⟩ := last p fun z => by rw [z] at h2; simp [Tape.push] at h2
  obtain ⟨ev, d0, p1, ⟨p2, _⟩, _⟩ := step_said z
  simp only [Tape.push, e, Play.act, Play.x, p1, p2, reverse_cons, map_append, map_cons, map_nil, Prod.mk.injEq, cons.injEq] at h1 h2 h3
  refine ⟨⟨p.lt, p.ord, ms, u, r⟩, rfl, ⟨Prod.ext (append_inj_left' h1.1 rfl) (append_inj_left' h1.2 rfl), append_inj_left' h2 rfl, h3.2⟩, m,
    (cons.inj (append_inj_right' h2 rfl)).1, by rw [show step _ _ m = _ from z]; rfl, (cons.inj (append_inj_right' h1.2 rfl)).1, fun v k => ?_⟩
  cases z.symm.trans k; rw [p1]; exact congrArg some (cons.inj (append_inj_right' h1.1 rfl)).1
theorem take_mv {t : Tape A} {a} {p : Play D accts roles} (h : On w t p) {m : Mv p} (s : (step (env p) p.w m).isSome = true) (i : Is p m (w a)) :
    ∃ v, ∃ p1 : Play D accts roles, p1.lt = p.lt ∧ On w (t.push a m.input v) p1 := by
  obtain ⟨u, z⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨ev, d0, p1, ⟨p2, _⟩, _⟩ := step_said z
  have k := i.2 u z; rw [p1] at k; have h1 := Prod.mk.inj h.1
  refine ⟨d0.wire p.lt, ⟨p.lt, p.ord, p.ms ++ [m], u, ?_⟩, rfl, ?_, ?_, ?_⟩
  · rw [← reverse_reverse p.ms, ← reverse_cons, run_snoc, reverse_reverse, p.ok]; exact z
  · simp only [Play.act, Play.x, Tape.push, p1, reverse_cons, map_append, map_cons, map_nil, ← h1.1, ← h1.2, i.1, Option.some.inj k]
  · simp only [Tape.push, map_append, h.2.1, map_cons, map_nil]
  · simp only [Tape.push, p2, map_cons, h.2.2]
theorem ext_of (wi : ∀ lt, Wire (D Term (symOps lt))) {G : Play D accts roles → Play D accts roles → Prop} {Wf} (b : ClB G Wf) (fm : Form D accts roles w w' Lq)
    (hw : ∀ (z : Play D accts roles) d, (∀ x ∈ d.words, Der (· ∈ (z.seen 0).words) x) → Wf d)
    (sm : ∀ p q q' : Play D accts roles, G p q → q'.x = q.x → (∀ mde P, q'.good mde P = q.good mde P) → G p q')
    (t t' : Tape A) (a d d' v p q) (q1 : Play D accts roles) (g : G p q) (o : On w t p) (o' : On w' t' q) (r : t'.rq = t.rq) (lq : Lq (t.rq ++ [a])) (e : q1.lt = q.lt)
    (o1 : On w' (t'.push a d' v) q1) (dr : ∃ z : Play D accts roles, ∀ x ∈ d.words, Der (· ∈ (z.seen 0).words) x) (al : OEq p.lt q.lt (p.seen 0 [d]) (q.seen 0 [d'])) :
    ∃ v, ∃ p1 : Play D accts roles, p1.lt = p.lt ∧ On w (t.push a d v) p1 := by
  obtain ⟨q0, e0, o0, m, rfl, s, i⟩ := split o1
  have dt := det wi q0 q (e0.trans e) (o0.1.trans o'.1.symm) (o0.2.1.trans o'.2.1.symm)
  have al : OEq p.lt q0.lt (p.seen 0 [d]) (q0.seen 0 [m.input]) := by rw [seen_more o0, ← seen_more o']; exact (congrArg (fun z => OEq p.lt z (p.seen 0 [d]) (q.seen 0 [m.input])) (e0.trans e)).mpr al
  obtain ⟨f1, m0, rfl, f0, i0⟩ := fm t t' a d p q0 m o o0 r lq s i al
  obtain ⟨z, dr⟩ := dr
  exact take_mv o ((b p q0 (sm _ _ _ g dt.1 dt.2.2) m0 m (hw z _ dr) (hw q1 _ fun x u => .base (by
    rw [o1.seen]; exact mem_append_left _ (wl.2 ⟨_, mem_append_right _ (.head _), u⟩))) f0 f1 al).trans s) i0
theorem pre_x (wi : ∀ lt, Wire (D Term (symOps lt))) {t : Tape A} {a d v} {p p0 : Play D accts roles} (h : On w (t.push a d v) p) (e : p0.lt = p.lt) (o : On w t p0) :
    ∃ y, p.x = p0.x ++ [y] := by
  obtain ⟨q, e0, o0, y, z⟩ := on_pre h
  exact ⟨y, (det wi q p0 (e0.trans e.symm) (o0.1.trans o.1.symm) (o0.2.1.trans o.2.1.symm)).1 ▸ z⟩
/-- ClB on a prefix-closed class C of events that holds the class P, whatever the leak (Admit: C = noDisk) -/
theorem link_cls (wi : ∀ lt, Wire (D Term (symOps lt))) {C : List Ev → Prop} {Wf} (b : ClB (fun p q : Play D accts roles => C p.x ∧ C q.x) Wf) (fm : Form D accts roles w w' Lq)
    (hw : ∀ (z : Play D accts roles) d, (∀ x ∈ d.words, Der (· ∈ (z.seen 0).words) x) → Wf d) (sub : ∀ x, P x = true → C x) (pc : ∀ x y, C (x ++ [y]) → C x) :
    Link w w' Lq mde P L fun p q : Play D accts roles => C p.x ∧ C q.x :=
  ⟨fun _ _ _ _ _ _ _ g g' _ => ⟨sub _ (Bool.and_eq_true_iff.1 g).2, sub _ (Bool.and_eq_true_iff.1 g').2⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ g _ o o' e k e' k' => let ⟨_, x⟩ := pre_x wi o e k; let ⟨_, y⟩ := pre_x wi o' e' k'; ⟨pc _ _ (x ▸ g.1), pc _ _ (y ▸ g.2)⟩,
   ext_of wi b fm hw fun _ _ _ g x _ => ⟨g.1, x ▸ g.2⟩⟩
theorem der_wf {S} (m : ∀ a b, S a b → a.wf = true) {l a b} (c : Cl S l a b) : Term.built atomOk l a = true := by
  induction c with
  | base s => exact m _ _ s
  | num | adv | nil => rfl
  | cons _ _ i j => exact Bool.and_eq_true_iff.2 ⟨i, j⟩
  | h g _ i => exact Bool.or_eq_true_iff.2 (.inr i)
variable (mde P L) in
def Eqv (p q : Play D accts roles) : Prop := p.good mde P = true ∧ q.good mde P = true ∧ LeakEq (L roles p.x) (L roles q.x)
/-- ClB as the games write it, when words shown are well formed and class and equal leak pass to prefixes -/
theorem link_priv (wi : ∀ lt, Wire (D Term (symOps lt))) (h : PrivAt D mde P L accts roles) (fm : Form D accts roles w w' Lq)
    (wf : ∀ z : Play D accts roles, ∀ x ∈ (z.seen 0).words, x.wf = true)
    (pre : ∀ (t t' : Tape A) a d d' v v' (p q p0 q0 : Play D accts roles), Eqv mde P L p q → t'.rq = t.rq → On w (t.push a d v) p → On w' (t'.push a d' v') q →
      p0.lt = p.lt → On w t p0 → q0.lt = q.lt → On w' t' q0 → Eqv mde P L p0 q0) : Link (D := D) (accts := accts) (roles := roles) w w' Lq mde P L (Eqv mde P L) :=
  ⟨fun _ _ _ _ _ _ _ a b c => ⟨a, b, c⟩, pre, ext_of wi (Wf := fun d => ∀ x ∈ d.words, x.wf = true)
    (fun p q g m0 m1 a b => (h p q g.1 g.2.1 g.2.2).2 m0 m1 (all_eq_true.2 fun x m => (mem_append.1 m).elim (a x) (b x))) fm
    (fun z _ k x m => der_wf (fun a _ s => wf z a s.1) (k x m)) fun _ _ _ g x y => ⟨g.1, (y _ _).trans g.2.1, x ▸ g.2.2⟩⟩
variable {W : Type} [DecidableEq W] {lw : W → W → Bool} {l : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A}
/-- MATCHED at every step. lk: B and the parse from left to right, for all moves taken; chk: the challenger's check. -/
theorem matched (wi : ∀ lt, Wire (D Term (symOps lt))) (h : PrivAt D mde P L accts roles) {Lq' G} (lk : Link (D := D) (accts := accts) (roles := roles) w' w Lq' mde P L G) {n}
    (gd : ∀ k ≤ n, ∀ t (p : Play D accts roles), Run Rd Lq lw s w l k t p → p.good mde P = true ∧ (t.rq ≠ [] → Lq' t.rq))
    (chk : ∀ k < n, ∀ (t t' : Tape A) a d d' v v' (p q p0 q0 : Play D accts roles), Run Rd Lq lw s w l (k + 1) (t.push a d v) p → t'.rq = t.rq → On w' (t'.push a d' v') q →
      Run Rd Lq lw s w l k t p0 → q0.lt = q.lt → On w' t' q0 → Eqv mde P L p0 q0 → OEq p.lt q.lt (p.seen 1) (q.seen 1) → Eqv mde P L p q) :
    ∀ k ≤ n, ∀ t (p : Play D accts roles), Run Rd Lq lw s w l k t p → Matched mde P L w' t p := by
  intro k; induction k with
  | zero => rintro le t p r; have g := (gd 0 le t p r).1; obtain ⟨_, f, o⟩ := r; cases f; exact ⟨p, o.1, g, Obs.Iso.refl _, rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
  | succ k ih =>
    rintro le _ p r; have g := gd _ le _ p r; have le' := Nat.le_of_succ_le le
    obtain ⟨e, f, o⟩ := r
    cases f with
    | ask f _ _ => have := ih le' _ p ⟨e, f, o⟩; exact this
    | no f _ _ _ => have := ih le' _ p ⟨e, f, o⟩; exact this
    | @mv _ t a i v f z c =>
      obtain ⟨p0, e0, o0, _⟩ := on_pre o; have r0 : Run Rd Lq lw s w l k t p0 := ⟨e0.trans e, f, o0⟩
      obtain ⟨q, q1, q2, q3, q4⟩ := ih le' _ p0 r0; have g0 := (gd _ le' _ _ r0).1
      obtain ⟨q', a1, a2, a3, a4⟩ := (h p0 q g0 q2 q3).1 q4
      obtain ⟨_, u, od⟩ := oeq_iff.1 a4; have pr := oeq_pr a4
      let t' : Tape A := ⟨t.rq, q'.ms.map Move.input, q'.w.view.map (·.wire q'.lt), []⟩
      have o' : On w' t' q' := ⟨a1.trans q1, rfl, rfl⟩
      have zr : ∀ x y, Z (p0.seen 0) (q'.seen 0) x y → y ∈ (q'.seen 0).words := fun _ _ m => (of_mem_zip m).2
      generalize Z (p0.seen 0) (q'.seen 0) = S at u od pr zr
      rw [o0.seen, o'.seen, drop_zero, drop_zero] at pr
      have : ∀ x ∈ (dmap (·.run t.vis) i).words, ∃ y, C2 S x y := fun x m => (c.mem m).elim (fun z => ⟨_, cst_self z⟩)
        (fol_der f (fun x m => let ⟨y, _, z⟩ := pr.left x m; ⟨y, .base z⟩) x)
      have rr : Run Rd Lq lw s w l (k + 1) _ p := ⟨e, .mv v f z c, o⟩
      generalize dmap (·.run t.vis) i = d at this o g rr
      choose! fw hf using this
      have al : OEq p0.lt q'.lt (p0.seen 0 [d]) (q'.seen 0 [dmap fw d]) := by
        rw [seen_more o0, seen_more o']; refine oeq_of u od ?_
        cases pr.mono (R' := C2 S) fun _ _ _ _ => .base with | cons x y =>
        obtain ⟨zz, k1, k2, k3⟩ := x.unlist
        have := PR.list (z := zz ++ [(d, dmap fw d)]) fun y m => (mem_append.1 m).elim (k1 y) fun m => mem_singleton.1 m ▸ pr_map hf
        rw [map_append, map_append, ← k2, ← dlist_inj k3] at this; exact .cons this y
      obtain ⟨v', q0, b1, b2⟩ := lk.ext t' t a _ d v q' p0 p (lk.of _ _ _ _ o' o0 rfl a2 g0 (Obs.Iso.symm a3)) o' o0 rfl (g.2 (by simp [Tape.push])) e0.symm o
        ⟨q', fun y m => by
          rw [dmap_words] at m; obtain ⟨x, m', rfl⟩ := mem_map.1 m
          exact (hf x m').right.mono fun _ ⟨_, k⟩ => .base (zr _ _ k)⟩ (oeq_symm al)
      have al1 : OEq p.lt q0.lt (p.seen 1) (q0.seen 1) := by rw [seen_push o, seen_push b2, ← seen_more o0, ← seen_more o', b1, ← e0]; exact al
      have := chk k le t t' a d _ v v' p q0 p0 q' rr rfl b2 r0 b1.symm o' ⟨g0, a2, a3⟩ al1
      exact ⟨q0, b2.1, this.2.1, this.2.2, al1⟩
#print axioms matched
#print axioms link_priv
end LedgerRules.Law.RefusalLaw

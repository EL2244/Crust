import LedgerRules.ClauseByteBound
/-! Adversaries that request, read, call and ask for reveals adaptively but write nothing: the challenger's check reads the requests alone, and no run is off. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.Criterion List
theorem oeq_drop {lt lt' I V I' V'} (h : OEq lt lt' (frame I V) (frame I' V')) : OEq lt lt' (frame I (V.drop 1)) (frame I' (V'.drop 1)) := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 h; have pr := oeq_pr h; generalize Z _ _ = S at u o pr
  refine oeq_of u o (PR.mono ?_ fun _ _ _ _ => .base)
  cases pr with | cons a b => refine .cons a ?_; cases V <;> cases V' <;> cases b <;> first | exact .nil | assumption
theorem seen_drop {D accts roles} {p q : Play D accts roles} (h : OEq p.lt q.lt (p.seen 0) (q.seen 0)) : OEq p.lt q.lt (p.seen 1) (q.seen 1) := by
  have := oeq_drop h; simpa only [Play.seen, frame, drop_zero, map_drop] using this
namespace Exp
variable {W A : Type} [DecidableEq W] (X : Exp W A) (L : Leak) (w' : List A → A → Ev × Nat)
/-- in the class, events do not depend on the order of words -/
structure Flat : Prop where
  ex : ∀ p : X.Pl, p.good X.mde X.P = true → (∀ m ∈ p.ms, m.input = .nil) → ∀ lt, StrictTotal lt → ∃ q : X.Pl, q.lt = lt ∧ q.act = p.act ∧ ∀ m ∈ q.ms, m.input = .nil
  eq : ∀ p r : X.Pl, p.good X.mde X.P = true → r.act = p.act → r.x = p.x ∧ (r.named = true → r.good X.mde X.P = true)
def Side (v : A → Ev × Nat) (rq : List A) (p : X.Pl) : Prop :=
  p.act = (rq.map (v · |>.1), rq.map (v · |>.2)) ∧ p.good X.mde X.P = true ∧ ∀ m ∈ p.ms, m.input = .nil
/-- the challenger's check: both readings of the requests run in the class and leak the same -/
def Check (rq : List A) : Prop := ∃ p q : X.Pl, X.Side X.w rq p ∧ X.Side (w' rq) rq q ∧ LeakEq (L X.roles p.x) (L X.roles q.x)
/-- the adversary writes nothing and keeps the check -/
def Quiet : Prop := X.Check L w' [] ∧ ∀ o, X.Check L w' o.1 → match X.s o with
  | .inl r => r.wf = true | .inr (a, i) => i = .nil ∧ X.Check L w' (o.1 ++ [a])
variable {X L w'}
theorem nils {v rq} {p : X.Pl} (h : X.Side v rq p) : p.ms.map Move.input = replicate rq.length .nil :=
  eq_replicate_iff.2 ⟨by simpa [Play.act] using congrArg (·.2.length) h.1, fun _ m => let ⟨y, u, e⟩ := mem_map.1 m; e ▸ h.2.2 y u⟩
theorem nil_named {p r : X.Pl} (g : p.good X.mde X.P = true) (h : ∀ m ∈ r.ms, m.input = .nil) : r.named = true :=
  Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 (good_fair g).2.2.1).1, all_eq_true.2 fun m u => by have := h m u; cases m <;> first | rfl | (show (Move.input _).words.all _ = true; rw [this]; rfl)⟩
theorem quiet_run [Inhabited W] (ok : X.Ok) (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (q : X.Quiet L w') (l) : ∀ n, ∃ t p, X.run l n t p ∧ X.Side X.w t.rq p ∧ X.Check L w' t.rq := by
  have mk : ∀ rq, X.Check L w' rq → ∃ p : X.Pl, p.lt = ord X.lw l ∧ X.Side X.w rq p := fun rq ⟨p, _, s, _⟩ => by
    obtain ⟨r, a, b, c⟩ := fl.ex p s.2.1 s.2.2 _ (ord_total ok.ord l)
    exact ⟨r, a, b.trans s.1, (fl.eq p r s.2.1 b).2 (nil_named s.2.1 c), c⟩
  intro n; induction n with
  | zero =>
    obtain ⟨⟨lt, o, ms, u, r⟩, e, s⟩ := mk _ q.1
    have := nils s; obtain rfl : ms = [] := map_eq_nil_iff.1 this; cases r
    exact ⟨_, _, ⟨e, .nil, s.1, rfl, rfl⟩, s, q.1⟩
  | succ n ih =>
    obtain ⟨t, p, r, s, c⟩ := ih; have k := q.2 (t.obs l) c
    cases e : X.s (t.obs l) with
    | inl y => rw [e] at k; exact ⟨_, p, ⟨r.1, .ask r.2.1 e k, r.2.2⟩, s, c⟩
    | inr y =>
      obtain ⟨a, i⟩ := y; rw [e] at k; obtain ⟨rfl, k⟩ := k
      obtain ⟨p', e', s'⟩ := mk _ k
      have ni : p'.ms.map Move.input = t.inp ++ [.nil] := by rw [nils s', ← r.2.2.2.1, nils s]; simp [Tape.obs, replicate_succ']
      obtain ⟨v, V, hv⟩ : ∃ v V, p'.w.view.map (·.wire p'.lt) = v :: V := by
        obtain ⟨lt, o, ms, u, z⟩ := p'
        obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
        · simp at ni
        have z' := z; rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, TwoOrders.run_snoc] at z'
        obtain ⟨_, _, z'⟩ := bind_some z'; obtain ⟨_, _, _, ⟨p2, _⟩, _⟩ := TwoOrders.step_said z'
        exact ⟨_, _, congrArg _ p2⟩
      obtain ⟨p0, b1, b2, _⟩ := on_pre (w := X.w) (t := ⟨t.rq, t.inp, V, t.asks⟩) ⟨s'.1, ni, hv⟩
      have le := (b1.trans e').trans r.1.symm
      have : V = t.out := by
        rw [← r.2.2.2.2, ← (det ok.wire p0 p le (b2.1.trans r.2.2.1.symm) (b2.2.1.trans r.2.2.2.1.symm)).2.1, ← le]; exact b2.2.2.symm
      exact ⟨_, p', ⟨e', .mv v r.2.1 e nofun fun x m => (rd _ x m).elim, s'.1, ni, this ▸ hv⟩, s', k⟩
/-- no whole-run clause is needed: C and Flat match every run -/
theorem quiet_match [Inhabited W] {w'} (ok : X.Ok) (cnt : CountBox X.D X.mde X.P L X.accts X.roles)
    (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (q : X.Quiet L fun _ => w') (l) : ∀ n t p, X.run l n t p → Matched X.mde X.P L w' t p := by
  have gd : ∀ {n t p}, X.run l n t p → p.good X.mde X.P = true ∧ t.inp = replicate t.rq.length .nil ∧ ∀ lt, StrictTotal lt →
      ∃ z : X.Pl, z.lt = lt ∧ X.Side w' t.rq z ∧ LeakEq (L X.roles p.x) (L X.roles z.x) := fun {n t p} r => by
    obtain ⟨_, p1, u, s, p0, q0, s0, s1, e⟩ := Exp.quiet_run ok rd fl q l n; obtain ⟨rfl, x, g⟩ := run_uniq ok.wire r u
    refine ⟨(g _ _).trans s.2.1, u.2.2.2.1.symm.trans (Exp.nils s), fun lt o => ?_⟩
    obtain ⟨z, a, b, c⟩ := fl.ex q0 s1.2.1 s1.2.2 lt o; have k := fl.eq q0 z s1.2.1 b
    exact ⟨z, a, ⟨b.trans s1.1, k.2 (nil_named s1.2.1 c), c⟩, by rw [x, k.1, (fl.eq p0 p1 s0.2.1 (s.1.trans s0.1.symm)).1]; exact e⟩
  intro n; induction n with
  | zero => intro t p r; have g := (gd r).1; obtain ⟨_, f, o⟩ := r; cases f; exact ⟨p, o.1, g, Obs.Iso.refl _, rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
  | succ n ih =>
    intro t p r; have g := gd r; obtain ⟨e, f, o⟩ := r
    cases f with
    | ask f _ _ => exact (ih _ p ⟨e, f, o⟩ :)
    | @mv _ t a i v f _ _ _ =>
      obtain ⟨p0, b1, b2, _⟩ := on_pre o; have r0 : X.run l n t p0 := ⟨b1.trans e, f, b2⟩; have g0 := gd r0
      obtain ⟨y, y1, y2, y3, y4⟩ := ih _ _ r0; obtain ⟨_, c, _⟩ := cnt p0 y g0.1 y2 y3 y4
      obtain ⟨r, r1, _, _, r4, _⟩ := c _ ⟨p0, rfl, g0.1, Obs.Iso.refl _, ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩, rfl⟩
      obtain ⟨z, z1, z2, z3⟩ := g.2.2 _ r.ord
      obtain ⟨_, u, od⟩ := oeq_iff.1 r4; have pr := oeq_pr r4; generalize Z _ _ = S at u od pr
      rw [b2.seen, g0.2.1] at pr; have .cons pi pv := pr
      have nw : ∀ k, ∀ x ∈ (Doc.list (replicate k (Doc.nil : Doc Term))).words, False := fun k x m => let ⟨_, a, b⟩ := wl.1 m; by rw [eq_of_mem_replicate a] at b; cases b
      have ri := dlist_inj (pi.mono (R' := Eq) fun x m => (nw _ x m).elim).eq; rw [append_nil] at ri
      have ni : z.ms.map Move.input = replicate t.rq.length .nil ++ [.nil] := by rw [Exp.nils z2]; simp [replicate_succ']
      obtain ⟨v', V, hv⟩ : ∃ v V, z.w.view.map (·.wire z.lt) = v :: V := by
        obtain ⟨lt, o, ms, u, k⟩ := z
        obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
        · simp at ni
        have z' := k; rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, TwoOrders.run_snoc] at z'
        obtain ⟨_, _, z'⟩ := bind_some z'; obtain ⟨_, _, _, ⟨p2, _⟩, _⟩ := TwoOrders.step_said z'
        exact ⟨_, _, congrArg _ p2⟩
      have oz : On w' ⟨t.rq ++ [a], _ ++ [.nil], v' :: V, []⟩ z := ⟨z2.1, ni, hv⟩
      obtain ⟨z0, d1, d2, _⟩ := on_pre (t := ⟨t.rq, _, V, []⟩) oz
      have hV : V = r.w.view.map (·.wire r.lt) := by
        rw [← (det ok.wire z0 r (d1.trans z1) (d2.1.trans (r1.trans y1).symm) (d2.2.1.trans ri)).2.1, ← d1.trans z1]; exact d2.2.2.symm
      refine ⟨z, z2.1, z2.2.1, z3, oeq_of u (by rw [← b1, z1]; exact od) ?_⟩
      rw [o.seen, oz.seen, g.2.1, hV]; simp only [length_append, length_singleton, ← replicate_succ']
      exact .cons (pr_refl fun x m => (nw _ x m).elim) (pv.mono fun _ _ _ _ => .base)
#print axioms quiet_match
end Exp
end LedgerRules.Law

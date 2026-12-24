import MoulinBinary.WideB
import Small.LowTop
/-! The claim for lowW: simple statements, sequences, branches and loops. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir

variable (G : Globe) (V : Proc → Option (Fn × (Dyn → Processor.K Unit))) (L : List Proc)
/-- As Known, with the code of own for callees. -/
structure Knows (c : Stmt) : Prop where
  calls : ∀ q ∈ c.direct, q ∈ L ∧ (inline q.head q.body = false →
    ∃ i, G.E.P (key q.head.name) = some (.proc (own G.C V q).1) ∧ G.tbl (key q.head.name) = some i ∧ ranked G.tbl i (own G.C V q).1 = true)
  hooks : ∀ x ∈ c.hashes, G.E.P (key (hasher x.1 x.2).head.name) = some (.hook x.1 x.2)
  tabs : ∀ e ∈ c.exprs, ∀ T ∈ e.tables, G.tab T
  outs : c.speaks = true → ∀ k ∈ [1, 2, 3], G.E.P k = some (.out k)
structure World : Prop where
  ok : G.Ok
  vec : ∀ p q g, V p = some (q, g) → VecOk G.C p q g ∨ MapOk p q g
  procs : ∀ p ∈ L, Knows G V L p.body ∧ ∀ T ∈ p.res.tables, G.tab T
def ClaimW (c : Stmt) : Prop :=
  ∀ w x n code f, lowW G.C V c w x n = some (code, f) → Knows G V L c → ∀ dep d bl ρ m s t r, Fit G dep (d.fp + x.frame) code →
    Rel G x n d bl ρ m s → (scalars c = true → Scratch x d bl s) → Big G.E.O G.E.durable c ρ m s.done t r →
    Follows G x n dep d bl ρ code (f d) s t r

variable {G V L}
theorem Knows.left {a b : Stmt} (h : Knows G V L (.seq a b)) : Knows G V L a :=
  ⟨fun q p => h.calls q (List.mem_append_left _ p), fun q p => h.hooks q (List.mem_append_left _ p),
    fun q p => h.tabs q (List.mem_append_left _ p), fun p => h.outs (by simp [Stmt.speaks, p])⟩
theorem Knows.right {a b : Stmt} (h : Knows G V L (.seq a b)) : Knows G V L b :=
  ⟨fun q p => h.calls q (List.mem_append_right _ p), fun q p => h.hooks q (List.mem_append_right _ p),
    fun q p => h.tabs q (List.mem_append_right _ p), fun p => h.outs (by simp [Stmt.speaks, p])⟩
theorem Knows.at_ (hG : G.Ok) {c : Stmt} (hk : Knows G V L c) {x n d bl ρ m} {s : Ir.St} (h : Rel G x n d bl ρ m s) {e : Expr} (he : e ∈ c.exprs) :
    ∀ T ∈ e.tables, TabAt G.C d.base s T := fun T hT => h.dyn.1 ▸ h.mem.tab hG (hk.tabs e he T hT)
theorem simple {c : Stmt} (h : Claim G c) (e : ∀ w x n, lowW G.C V c w x n = lowC G.C c x n) (hd : c.direct = []) : ClaimW G V L c :=
  fun w x n code f a k => h x n code f (e w x n ▸ a) ⟨by rw [hd]; nofun, k.hooks, k.tabs, k.outs⟩

theorem claimW_seq {a b : Stmt} (ha : ClaimW G V L a) (hc : ClaimW G V L b) : ClaimW G V L (.seq a b) := by
  intro w x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, f1, h1, q, f2, h2, rfl, rfl⟩ := h
  obtain ⟨t1, r1, b1, b2⟩ := hb
  obtain ⟨u, b, s1, e1, nl, k⟩ := ha w x n p f1 h1 hk.left dep d bl ρ m s t1 r1 hf.left hr (fun p => hs (by simp [scalars, p])) b1
  cases r1 with
  | none =>
    obtain ⟨rfl, rfl⟩ := b2
    obtain ⟨rfl, k2, k3⟩ := k
    exact ⟨u, true, s1, exec_exit e1, nl, rfl, k2, fun κ => k3 _⟩
  | some z =>
    obtain ⟨m1, k1⟩ := z
    obtain ⟨t2, b2, rfl⟩ := b2
    obtain ⟨rfl, rfl, k3, k4, k5⟩ := k
    exact (hc w x n q f2 h2 hk.right dep d bl ρ m1 s1 t2 r hf.right k3 (fun p => (hs (by simp [scalars, p])).keeps k4.write) b2).after
      e1 nl k4 fun κ => k5 _
theorem claimW_ite (hG : G.Ok) (c : Expr) {a b : Stmt} (ha : ClaimW G V L a) (hc : ClaimW G V L b) : ClaimW G V L (.ite c a b) := by
  intro w0 x n code f h hk dep d bl ρ m s t r hf hr hs hb
  simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨pa, fa, h1, pb, fb, h2, p, k, o1, o2, w, h3, rfl, rfl⟩ := h
  obtain ⟨v, t1, t2, ⟨ev, rfl⟩, hb, rfl⟩ := hb
  obtain ⟨u, s1, e1, k1, x1, x2, ho, w1⟩ := lowT_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 h3 (Nat.le_refl _) (hr.view hG)
    (only_true _) (hk.at_ hG hr (by simp [Stmt.exprs])) ev
  have r1 := hr.same k1 (Nat.le_refl _)
  have ks : Knows G V L (.seq a b) := ⟨hk.calls, hk.hooks, fun e he => hk.tabs e (List.mem_cons_of_mem _ he), hk.outs⟩
  have fs : Fit G dep (d.fp + x.frame) (.seq pa pb) := hf.right
  have br : ∀ {y : Code} {g : Nat → Processor.K Nat} (z : Bool), z = decide (v ≠ 0) → (y = if z then pa else pb) → Follows G x n dep d bl ρ y g s1 t2 r →
      Follows G x n dep d bl ρ (.ite k o1 o2 pa pb) (fun k κ => .put [bit z] (g k κ)) s1 t2 r := fun z hz hy ⟨u2, b, s2, e2, nl, k⟩ => by
    refine ⟨.leak [bit z] :: u2, b, s2, ?_, nl, ?_⟩
    · rw [Ir.exec, if_pos ⟨x1, x2⟩]
      simp only [ho, ← hz]
      cases z <;> simp only [hy, Bool.false_eq_true, if_false, if_true] at e2 ⊢ <;> rw [e2] <;> rfl
    · match r, k with
      | some _, ⟨k1, k2, k3, k4, k5⟩ => exact ⟨k1, k2, k3, k4, fun κ => (k5 κ).put _⟩
      | none, ⟨k1, k2, k3⟩ => exact ⟨k1, k2, fun κ => (k3 κ).put _⟩
  rw [← k1.done] at hb
  by_cases z : v = 0
  · rw [if_pos z] at hb
    refine Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => ?_) (br false (by simp [z]) rfl
      (hc w0 x n pb fb h2 ks.right dep d bl ρ m s1 t2 r fs.right r1 (fun p => (hs (by simp [scalars, p])).keeps k1.write) hb))
    have := Words.shown_turns w1 v fun a => (if a = 0 then do K.put [0]; fb d s.done else do K.put [1]; fa d s.done : Processor.K Nat) κ
    rw [if_pos z] at this; exact this
  · rw [if_neg z] at hb
    refine Follows.plain e1 rfl k1 (Nat.le_refl _) (fun κ => ?_) (br true (by simp [z]) rfl
      (ha w0 x n pa fa h1 ks.left dep d bl ρ m s1 t2 r fs.left r1 (fun p => (hs (by simp [scalars, p])).keeps k1.write) hb))
    have := Words.shown_turns w1 v fun a => (if a = 0 then do K.put [0]; fb d s.done else do K.put [1]; fa d s.done : Processor.K Nat) κ
    rw [if_neg z] at this; exact this
theorem claimW_for (hG : G.Ok) (i : Nat) (lo hi : Expr) {body : Stmt} (hb : ClaimW G V L body) : ClaimW G V L (.for i lo hi body) := by
  intro w0 x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, lo', n1, f1, h1, q, hi', n2, f2, h2, b, e, h3, c, h4, rfl, rfl⟩ := h
  obtain ⟨l, h, t1, t2, t3, ⟨el, rfl⟩, ⟨eh, rfl⟩, it, rfl⟩ := hg
  have nv := hr.nv.2
  obtain ⟨l1, b1, x1, u1, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 lo h1 (by omega) (hr.view hG)
    (only_true _) (hk.at_ hG hr (by simp [Stmt.exprs])) el
  have r1 := hr.same k1 (by omega)
  obtain ⟨l2, b2, x2, u2, s2, e2, k2, v2, w2⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 hi h2 (by omega) (r1.view hG)
    (only_true _) (hk.at_ hG r1 (by simp [Stmt.exprs])) eh
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1 v2
  have r2 := r1.same k2 (by omega)
  have x1 := Nat.lt_of_lt_of_le x1 (lim_64 _)
  have x2 := Nat.lt_of_lt_of_le x2 (lim_64 _)
  have kb : Knows G V L body := ⟨hk.calls, hk.hooks, fun e he => hk.tabs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)), hk.outs⟩
  have v1 := (k2.opd b1).trans v1
  have fb : l < h → Fit G dep (d.fp + x.frame) b := fun lt g hg =>
    hf.right.right g (counted_calls (s := s2) (by omega) g (List.mem_append_right _ hg))
  have ne : lo' ≠ .var (n2 + 1) := fun e => by rw [e] at b1; exact absurd b1 (show ¬n2 + 1 < n1 by omega)
  have dn := k2.done.trans k1.done
  have sc : scalars body = true → Scratch x d bl s2 := fun p => (hs p).keeps (k2.write.trans k1.write)
  have lift : ∀ {m s y v}, Rel G x n d bl ρ m s → Keeps G x n d.fp bl s2 s → n ≤ y →
      Rel G x n d bl ρ m (s.set y v) ∧ Keeps G x n d.fp bl s2 (s.set y v) := fun a b c => ⟨a.same (.set (Nat.le_refl _)) c, b.trans (.of_same (.set (Nat.le_refl _)) c)⟩
  obtain ⟨u0, u, z, s3, e3, w3, k3⟩ := counted_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (i := n2) (n := n2 + 1)
    (l := l) (h := h) (lo := lo') (hi := hi') (body := .seq c b) (s := s2)
    (fun j s u => ∃ m t' t'', Rel G x n d bl ρ m s ∧ Keeps G x n d.fp bl s2 s ∧ t3 = t' ++ t'' ∧ noLeak u = noLeak t' ∧
      Iter (fun j s => Big G.E.O G.E.durable body ρ (s.set i j)) (h - j) j m s.done t'' r ∧
      ∀ κ, Turns (K.rounds (e d) (h - l) s2.done κ) t' u (K.rounds (e d) (h - j) s.done κ))
    (fun s u => r = none ∧ x.top = true ∧ noLeak u = noLeak t3 ∧ ∀ κ, Turns (K.rounds (e d) (h - l) s2.done κ) t3 u .done)
    (by omega) ⟨v1, ne⟩ v2 ⟨x1, x2⟩
    (fun v v' => by
      have a := lift (y := n2 + 1) (v := v) r2 .refl (by omega)
      have a' := lift (y := n2) (v := v') a.1 a.2 (by omega)
      have a'' := lift (y := n2) (v := v') r2 .refl (by omega)
      exact ⟨⟨m, [], t3, a'.1, a'.2, rfl, rfl, dn ▸ it, fun _ => .refl _⟩, ⟨m, [], t3, a''.1, a''.2, rfl, rfl, dn ▸ it, fun _ => .refl _⟩,
        ⟨m, [], t3, r2, .refl, rfl, rfl, dn ▸ it, fun _ => .refl _⟩⟩)
    (fun j s u v ⟨m, t', t'', a, b, c⟩ => ⟨m, t', t'', (lift a b (by omega)).1, (lift a b (by omega)).2, c⟩)
    fun j s u lj jh ⟨m1, t', t'', a1, a2, a3, a4, a5, a6⟩ vj => by
      rw [show h - j = h - (j + 1) + 1 by omega] at a5 a6
      obtain ⟨t4, r4, g4, th⟩ := a5
      obtain ⟨s4, e4, d4, r4', k4⟩ := assign_sound (fp := d.fp) (enter := run G.E dep) (frame := x.frame) (a1.mono (n' := n2 + 2) (by omega)) h4
        (show s.var n2 < 2 ^ 64 by omega)
      simp only [Opd.val, vj] at r4'
      obtain ⟨u5, z, s5, e5, nl, k5⟩ := hb w0 x (n2 + 2) _ e h3 kb dep d bl ρ _ s4 t4 r4 (fb (by omega)) r4' (fun p => (sc p).keeps (k4.write.trans a2.write)) (d4 ▸ g4)
      refine ⟨u5, z, s5, exec_seq e4 e5, ?_⟩
      cases r4 with
      | none =>
        obtain ⟨rfl, rfl⟩ := th
        obtain ⟨rfl, z1, z2⟩ := k5
        exact ⟨rfl, z1, by rw [a3, noLeak_append, noLeak_append, a4, nl], fun κ => a3 ▸ (a6 κ).trans (d4 ▸ z2 _)⟩
      | some r5 =>
        obtain ⟨m5, k6⟩ := r5
        obtain ⟨t6, it6, rfl⟩ := th
        obtain ⟨rfl, rfl, z1, z2, z3⟩ := k5
        have kk := k4.trans z2
        exact ⟨⟨m5, t' ++ t4, t6, a1.back z1, a2.trans (kk.mono (by omega)), by rw [a3, List.append_assoc],
          by rw [noLeak_append, noLeak_append, a4, nl], it6, fun κ => (a6 κ).trans (d4 ▸ z3 _)⟩,
          kk.var _ ⟨by omega, .inr (by omega)⟩, kk.var _ ⟨by omega, .inr (by omega)⟩⟩
  refine Follows.plain e1 rfl k1 (by omega) (fun κ => Words.shown_turns w1 l _)
    (g := fun k κ => f2.shown d fun h => (counted n2 lo' hi' (n2 + 1) (.seq c b)).2 l h fun _ => K.rounds (e d) (h - l) k κ) ?_
  refine Follows.plain e2 rfl k2 (by omega) (fun κ => Words.shown_turns w2 h _)
    (g := fun k κ => (counted n2 lo' hi' (n2 + 1) (.seq c b)).2 l h fun _ => K.rounds (e d) (h - l) k κ) ?_
  cases z
  · obtain ⟨m3, t', t'', a1, a2, rfl, a4, a5, a6⟩ := k3
    rw [show h - max l h = 0 by omega] at a5 a6
    obtain ⟨rfl, rfl⟩ := a5
    exact .last e3 (by rw [noLeak_append, noLeak_leaks, List.append_nil]; exact a4) rfl a1 a2 fun κ =>
      ((w3 _).trans (a6 κ)).cast (List.append_nil _).symm rfl
  · obtain ⟨rfl, a1, a2, a3⟩ := k3
    exact ⟨_, true, s3, e3, by rw [noLeak_append, noLeak_leaks]; exact a2, rfl, a1, fun κ => (w3 _).trans (a3 κ)⟩

end Small.Wide

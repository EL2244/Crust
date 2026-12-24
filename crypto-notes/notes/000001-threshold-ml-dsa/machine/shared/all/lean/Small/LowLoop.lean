import Small.LowR
/-! Counted loops. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {E : Env} {enter : Fn → Nat → Ir.St → Out} {fp frame : Nat}

theorem go_sound {i n l h : Nat} {hv : Opd} {body : Code} (P : Nat → Ir.St → Events → Prop) (Q : Ir.St → Events → Prop)
    (hin : i ≠ n) (ho : hv = .lit h ∨ hv = .var n) (hb : h < 2 ^ 64) (next : ∀ j s u v, P j s u → P j (s.set i v) u)
    (step : ∀ j s u, l ≤ j → j < h → P j s u → s.var i = j → ∃ u' b s', exec E enter fp frame body s = some (u', b, s') ∧
      if b then Q s' (u ++ u') else P (j + 1) s' (u ++ u') ∧ s'.var i = s.var i ∧ s'.var n = s.var n)
    {s : Ir.St} (hl : l < h) (hp : P l s []) (h1 : s.var i = l) (h2 : hv.val s = h) :
    ∃ u b s', exec E enter fp frame (.loop i hv 1 (.seq body (.ins (.alu .add 64 i (.var i) (.lit 1))))) s = some (.leak [h - l] :: u, b, s') ∧
      if b then Q s' u else P h s' u := by
  have key : ∀ F : Ir.St → Out, (∀ s, F s = (exec E enter fp frame (.seq body (.ins (.alu .add 64 i (.var i) (.lit 1)))) s).andThen fun s =>
        if s.var i < 2 ^ 64 ∧ hv.val s < 2 ^ 64 then some ([], false, s) else none) → ∀ cnt j s u, j + cnt + 1 = h → l ≤ j → P j s u →
      s.var i = j → hv.val s = h → ∃ u' b s', rounds F (fun s => s.var i < hv.val s) (cnt + 1) s = some (u', b, s') ∧
      if b then Q s' (u ++ u') else P h s' (u ++ u') := fun F hF cnt => by
    induction cnt using Nat.strongRecOn with
    | ind cnt ih =>
      intro j s u hj lj p vi vh
      obtain ⟨u1, b, s1, e1, k⟩ := step j s u lj (by omega) p vi
      rw [rounds]
      cases b
      · obtain ⟨p1, i1, n1⟩ := k
        have e2 := exec_alu (E := E) (enter := enter) (fp := fp) (frame := frame) (op := .add) (w := 64) (d := i) (a := .var i) (b := .lit 1)
          (s := s1) (by simp only [Opd.val]; omega) (by simp only [Opd.val]; omega) nofun
        have ev : Alu.add.eval 64 (Opd.val s1 (.var i)) (Opd.val s1 (.lit 1)) = j + 1 := by simp only [Opd.val, Alu.eval]; omega
        rw [ev] at e2
        have vh2 : hv.val (s1.set i (j + 1)) = h := by
          rcases ho with rfl | rfl
          · rfl
          · exact (var_set_ne _ _ hin.symm).trans (n1.trans vh)
        have eF : F s = some (u1, false, s1.set i (j + 1)) := by
          have lt : j + 1 < 2 ^ 64 := by omega
          rw [hF, exec_seq e1 e2]
          simp only [Out.andThen, var_set_same, vh2, lt, hb, and_self, if_true]
          simp [loud]
        rw [eF]
        simp only [Out.andThen, var_set_same, vh2]
        cases cnt with
        | zero =>
          rw [if_neg (by simp; omega), if_pos rfl]
          exact ⟨u1 ++ [], false, _, rfl, by rw [List.append_nil, ← hj]; exact next _ _ _ _ p1⟩
        | succ c =>
          obtain ⟨u2, b, s2, e3, k⟩ := ih c (by omega) (j + 1) _ _ (by omega) (by omega) (next _ _ _ (j + 1) p1) (var_set_same ..) vh2
          rw [if_pos (by simp; omega), e3]
          exact ⟨u1 ++ u2, b, s2, rfl, by rw [← List.append_assoc]; exact k⟩
      · rw [hF, exec_exit e1]
        exact ⟨u1, true, s1, rfl, k⟩
  obtain ⟨u, b, s', e, k⟩ := key _ (fun _ => rfl) (h - l - 1) l s [] (by omega) (Nat.le_refl _) hp h1 h2
  refine ⟨u, b, s', ?_, k⟩
  rw [show h - l - 1 + 1 = h - l by omega] at e
  rw [Ir.exec]
  simp only [h1, h2, Nat.add_sub_cancel, Nat.div_one]
  rw [if_pos (by omega), e]; rfl

/-- The loop that counted makes. P j s u: before round j, after the events u of the rounds; Q s u: left by exit. The rounds leave i and
n alone. -/
theorem counted_sound {i n l h : Nat} {lo hi : Opd} {body : Code} {s : Ir.St} (P : Nat → Ir.St → Events → Prop)
    (Q : Ir.St → Events → Prop) (hin : i ≠ n) (hlo : lo.val s = l ∧ lo ≠ .var n) (hhi : hi.val s = h) (hb : l < 2 ^ 64 ∧ h < 2 ^ 64)
    (start : ∀ v v', P l ((s.set n v).set i v') [] ∧ P l (s.set i v') [] ∧ P l s [])
    (next : ∀ j s u v, P j s u → P j (s.set i v) u)
    (step : ∀ j s u, l ≤ j → j < h → P j s u → s.var i = j → ∃ u' b s', exec E enter fp frame body s = some (u', b, s') ∧
      if b then Q s' (u ++ u') else P (j + 1) s' (u ++ u') ∧ s'.var i = s.var i ∧ s'.var n = s.var n) :
    ∃ u0 u b s', exec E enter fp frame (counted i lo hi n body).1 s = some (List.map .leak u0 ++ u, b, s') ∧
      (∀ κ, Turns ((counted i lo hi n body).2 l h κ) [] (u0.map .leak) (κ ())) ∧ if b then Q s' u else P (max l h) s' u := by
  have gen : ∀ hv, (hv = .lit h ∨ hv = .var n) → ∃ u0 u b s', exec E enter fp frame (.seq (.ins (.mov n hi)) (.seq (.ins (.mov i lo))
      (.ite .lt (.var i) (.var n) (.loop i hv 1 (.seq body (.ins (.alu .add 64 i (.var i) (.lit 1))))) .skip))) s = some (List.map .leak u0 ++ u, b, s') ∧
      (∀ κ, Turns ((if l < h then do K.put [1]; K.put [h - l] else K.put [0] : K Unit) κ) [] (u0.map .leak) (κ ())) ∧
      if b then Q s' u else P (max l h) s' u := fun hv ho => by
    have a1 : lo.val (s.set n h) = l := by
      cases lo with
      | lit _ => exact hlo.1
      | var y => exact (var_set_ne _ _ fun e => hlo.2 (by rw [e])).trans hlo.1
    have e1 := exec_mov (E := E) (enter := enter) (fp := fp) (frame := frame) (s := s) n hi
    have e2 := exec_mov (E := E) (enter := enter) (fp := fp) (frame := frame) (s := s.set n h) i lo
    rw [hhi] at e1
    rw [a1] at e2
    have v1 : ((s.set n h).set i l).var i = l := var_set_same ..
    have v2 : ((s.set n h).set i l).var n = h := (var_set_ne _ _ hin.symm).trans (var_set_same ..)
    by_cases z : l < h
    · obtain ⟨u, b, s', e, k⟩ := go_sound P Q hin ho hb.2 next step z (start h l).1 v1 (by rcases ho with rfl | rfl; rfl; exact v2)
      refine ⟨[[1], [h - l]], u, b, s', (exec_seq e1 (exec_seq (u := .leak [1] :: .leak [h - l] :: u) e2 ?_) :), fun κ => by rw [if_pos z]; exact (Turns.put_one _ _).put _,
        by rw [Nat.max_eq_right (Nat.le_of_lt z)]; exact k⟩
      rw [Ir.exec]
      simp only [Opd.val, v1, v2, Cond.holds, z, decide_true, if_true, hb, and_self, e]; rfl
    · refine ⟨[[0]], [], false, (s.set n h).set i l, (exec_seq e1 (exec_seq (u := [.leak [0]]) e2 ?_) :), fun κ => by rw [if_neg z]; exact Turns.put_one _ _,
        by rw [Nat.max_eq_left (by omega)]; exact (start h l).1⟩
      rw [Ir.exec]
      simp only [Opd.val, v1, v2, Cond.holds, z, decide_false, Bool.false_eq_true, if_false, if_true, hb, and_self, exec_skip]; rfl
  unfold counted
  cases lo with
  | var y => cases hi with
    | var z => exact gen _ (.inr rfl)
    | lit z => exact gen _ (.inl (congrArg _ hhi))
  | lit y => cases hi with
    | var z => exact gen _ (.inr rfl)
    | lit z =>
      obtain rfl : y = l := hlo.1
      obtain rfl : z = h := hhi
      by_cases w : y < z <;> simp only [w, if_true, if_false]
      · obtain ⟨u, b, s', e, k⟩ := go_sound P Q hin (.inl rfl) hb.2 next step w (start 0 y).2.1 (var_set_same ..) rfl
        exact ⟨[[z - y]], u, b, s', (exec_seq (exec_mov i (.lit y)) e :), fun κ => Turns.put_one _ _, by rw [Nat.max_eq_right (Nat.le_of_lt w)]; exact k⟩
      · exact ⟨[], [], false, s, exec_skip, fun κ => .refl _, by rw [Nat.max_eq_left (by omega)]; exact (start 0 0).2.2⟩

theorem counted_calls {i n : Nat} {lo hi : Opd} {body : Code} {s : Ir.St} (h : lo.val s < hi.val s) :
    ∀ g ∈ body.calls, g ∈ (counted i lo hi n body).1.calls := fun g hg => by
  unfold counted
  cases lo <;> cases hi <;> simp_all [Code.calls, Opd.val]

variable {G : Globe}
theorem claim_for (hG : G.Ok) (i : Nat) (lo hi : Expr) {body : Stmt} (hb : Claim G body) : Claim G (.for i lo hi body) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨p, lo', n1, f1, h1, q, hi', n2, f2, h2, b, e, h3, c, h4, rfl, rfl⟩ := h
  obtain ⟨l, h, t1, t2, t3, ⟨el, rfl⟩, ⟨eh, rfl⟩, it, rfl⟩ := hg
  have nv := hr.nv.2
  obtain ⟨l1, b1, x1, u1, s1, e1, k1, v1, w1⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 lo h1 (by omega) (hr.view hG)
    (only_true _) (hr.tabs hG hk (by simp [Stmt.exprs])) el
  have r1 := hr.same k1 (by omega)
  obtain ⟨l2, b2, x2, u2, s2, e2, k2, v2, w2⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) hr.dyn.1 hi h2 (by omega) (r1.view hG)
    (only_true _) (r1.tabs hG hk (by simp [Stmt.exprs])) eh
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1 v2
  have r2 := r1.same k2 (by omega)
  have x1 := Nat.lt_of_lt_of_le x1 (lim_64 _)
  have x2 := Nat.lt_of_lt_of_le x2 (lim_64 _)
  have kb : Known G body := ⟨hk.calls, hk.hooks, fun e he => hk.tabs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)), hk.outs⟩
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
      obtain ⟨u5, z, s5, e5, nl, k5⟩ := hb x (n2 + 2) _ e h3 kb dep d bl ρ _ s4 t4 r4 (fb (by omega)) r4' (fun p => (sc p).keeps (k4.write.trans a2.write)) (d4 ▸ g4)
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

end Small

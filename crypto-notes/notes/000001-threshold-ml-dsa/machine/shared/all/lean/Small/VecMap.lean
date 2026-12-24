import Small.VecMapB
import Small.LowEnterA
/-! Procedures that are one loop with one store. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {C : Cfg} {p : Proc} {q : Fn} {g : Dyn → K Unit}

theorem map_fn (hG : G.Ok) (h : lowMap C p = some (q, g)) : FnOk G p q (fun d k => g d >>= fun _ => pure k) := by
  intro dep d bl vs rs m s t r _ _ hd hm ha hv hB
  unfold lowMap at h
  split at h <;> try cases h
  rename_i i lo hi a ix e hbody hres
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨gap, _, c, hc, k, hk, _, hw, ⟨b, v, n1, f⟩, hE, h⟩ := h
  split at hw <;> cases hw
  rename_i hw
  cases h
  obtain ⟨hl, w8, lh, h32, hL, hi', hP, hout, honly, htab⟩ := hw
  obtain ⟨p1, p2, p3, p4, _, p6, p7⟩ := params_ok d.fp ha hv
  refine ⟨p1, ?_⟩
  dsimp only at hE ⊢
  generalize hI : List.filter _ (readsE e).eraseDups = I at hE ⊢
  have hI' : ∀ y ∈ I, y < p.head.vars.length ∧ (p.head.var y).w = (p.head.arr a).w ∧ y ≠ i := fun y hy => by
    rw [← hI] at hy
    simpa [and_assoc] using (List.mem_filter.1 hy).2
  have hP' : ∀ k ∈ (litsE e).eraseDups, k < (p.head.arr a).w.lim := fun k hk => by simpa using List.all_eq_true.1 hP k hk
  generalize (litsE e).eraseDups = P at hE hP' ⊢
  clear hI hP
  have ea : (entered p.head vs m).arrs = m.arrs := by simp [entered, Head.frame, List.isEmpty_iff.1 hl]
  have lies : ∀ b c, (paramAcc p.head.params (1 + p.head.vars.length)).1[b]? = some c →
      Lies bl ((inner p.head rs m).at b) (p.head.arr b).w (p.head.arr b).out (d.ad.getD b 0) := fun b c e => by
    obtain ⟨r, x1, _⟩ := p7 b c e
    rw [at_old x1]; exact ha.lies b r x1
  generalize hn : (paramAcc p.head.params (1 + p.head.vars.length)).2.2 = n at *
  generalize hw : (p.head.arr a).w = w at *
  rw [hbody] at hB
  obtain ⟨_, _, _, _, t3, ⟨e1, rfl⟩, ⟨e2, rfl⟩, hB, rfl⟩ := hB
  cases e1; cases e2
  obtain ⟨S, val, u, s0, rfl, rfl, lu, hS⟩ := iter_put _ hB
  have hR := rounds_of (W := (p.head.writable · = true)) (by simp [Head.writable, hout]) (s0 ▸ ha.alias) (by rw [s0, p2]; exact hi') hk honly hS
  obtain ⟨σ2, b1, b2, b3⟩ := each_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (σ := s) (n0 := n + 1)
    (f := fun y v => spread w v (.var (1 + y))) (P := fun y r => y ∈ I → ∀ l < LN w, lane w.bits l r = (S 0).var y) I
    (Nat.le_refl _) (.refl _ _) fun y hy a σ1 _ k => by
      obtain ⟨q1, q2, _⟩ := hI' y hy
      have e : Opd.val σ1 (.var (1 + y)) = (S 0).var y := by rw [s0]; exact (k.var _ (by omega)).trans (p6 y q1).1
      obtain ⟨σ2, r1, r2, r3⟩ := spread_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (a := a)
        (show Opd.val σ1 (.var (1 + y)) < w.lim by rw [e, ← q2, s0]; exact (p6 y q1).2)
      exact ⟨σ2, r1, r2, fun _ l hl => (r3 l hl).trans e⟩
  obtain ⟨σ3, c1, c2, c3⟩ := each_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (σ := s) (n0 := n + 1)
    (f := fun k v => spread w v (.lit k)) (P := fun k r => ∀ l < LN w, lane w.bits l r = k) P
    (n := n + 1 + 2 * I.length) (by omega) b2 fun k hk a σ1 _ _ => spread_sound (hP' k hk)
  have s4 : Same n s (σ3.set n lo) := ((b2.trans c2 (by omega)).mono (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)
  have h0 : Start ⟨C, w, n, number P (n + 1 + 2 * I.length)⟩ ⟨p.head, 1, (paramAcc p.head.params (1 + p.head.vars.length)).1, gap, gap, false⟩ d bl
      (inner p.head rs m) a i (n + 1 + 2 * I.length + 2 * P.length) (number I (n + 1)) (S 0) (σ3.set n lo) :=
    { inv := fun y z e => by
        obtain ⟨x1, x2, x3⟩ := number_mem (lookup_mem e)
        exact ⟨(hI' y x1).2.2, by show z ≠ n; omega, by omega, trivial, fun l hl => by
          rw [var_set_ne _ _ (by omega), c2.var _ (by omega)]; exact b3 y z (lookup_mem e) x1 l hl⟩
      pool := fun y z e => by
        obtain ⟨x1, x2, x3⟩ := number_mem (lookup_mem e)
        exact ⟨by show z ≠ n; omega, by omega, trivial, fun l hl => by rw [var_set_ne _ _ (by omega)]; exact c3 y z (lookup_mem e) l hl⟩
      iv := ⟨by show n < _; omega, by rw [s0, p2]; exact hi'⟩
      arr := fun b c e => by
        obtain ⟨r, _, x2, _⟩ := p7 b c e
        exact ⟨x2.low.1, (x2.same s4 (Nat.le_refl _)).at_, _, lies b c e⟩
      out := by have := lies a c hc; rwa [hw, hout] at this }
  have pos := LN_pos w
  obtain ⟨R, hR'⟩ : ∃ R, hi - lo = LN w * (R + 1) := by
    have e := Nat.div_add_mod (hi - lo) (LN w)
    rw [show (hi - lo) % LN w = 0 from hL] at e
    cases hq : (hi - lo) / LN w with
    | zero => rw [hq] at e; omega
    | succ R => exact ⟨R, by rw [hq] at e; omega⟩
  have hq : (hi - lo) / LN w = R + 1 := by rw [hR', Nat.mul_div_cancel_left _ pos]
  have sum : lo + (hi - lo) = hi := by omega
  obtain ⟨t, σ5, d1, d2, d3, d4⟩ := map_rounds (enter := run G.E dep) (frame := gap) (lim := d.fp) (r := 0) (u := u) hG hd.1 h0 hR
    (List.isEmpty_iff.1 htab) hc hE (by omega) R (by show LN w * 0 + LN w * (R + 1) = hi - lo; omega)
    (by show _ = LN w * 3 * (R + 1); rw [lu, hR', Nat.mul_right_comm])
    ⟨by show Mem G bl (S 0) _ _; rw [s0]; exact (hm.vars ea).same s4, .refl, ⟨rfl, rfl⟩, fun _ _ _ => rfl, var_set_same ..⟩
  rw [sum] at d1
  have arrs : left m (S (hi - lo)) = ⟨m.vars, (S (hi - lo)).arrs⟩ := by
    have := d2.mem.len
    rw [hm.len] at this
    simp [left, this]
  refine ⟨_, _, rfl, fun v ev => ?_⟩
  rw [hres] at ev ⊢
  cases ev
  refine ⟨lim_pos _, .leak [R + 1] :: t, σ5, ?_, rfl, d2.rest.2.trans s4.done, ?_, (Framed.of_mem s4.mem).trans d2.framed,
    by rw [noLeak_append, noLeak_append, noLeak_leaks]; exact d3, fun κ => ?_⟩
  · refine exec_seq b1 (exec_seq c1 (exec_seq (s' := σ3.set n lo) (t := []) (u := .leak [R + 1] :: t) (exec_mov _ _) ?_))
    have : (hi - lo + LN w - 1) / LN w = R + 1 := by
      rw [hR', show LN w * (R + 1) + LN w - 1 = LN w - 1 + LN w * (R + 1) by omega, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have lt : R + 1 < 2 ^ 64 := by have := Nat.le_mul_of_pos_left (R + 1) pos; omega
    rw [Ir.exec]
    simp only [show Opd.val (σ3.set n lo) (.lit hi) = hi from rfl, var_set_same,
      show (hi - lo + 16 / nb w - 1) / (16 / nb w) = R + 1 from this, lt, if_true]
    exact congrArg (Option.map _) d1
  · rw [arrs, ← d2.rest.1.trans s4.write]
    exact d2.mem.vars rfl
  · show Turns (K.skip 4 _) _ _ _
    rw [show (hi - lo) / (16 / nb w) = R + 1 from hq]
    refine Turns.cast (t := [[], [lo], [], [hi]].map .leak ++ (u.map .leak ++ [[]].map .leak)) (u := [] ++ .leak [R + 1] :: (t ++ [])) ?_
      (by simp [Expr.leak]) (by simp)
    exact (skip_turns [[], [lo], [], [hi]] _).trans (((d4 fun _ => K.skip 1 fun _ => κ s.done).trans (skip_turns [[]] fun _ => κ s.done)).put [R + 1])

theorem lowMap_sound (h : lowMap C p = some (q, g)) : MapOk p q g := by
  intro G h1 h2 dep d bl vs rs m s t r hf ht hd hm ha hv hB
  let G0 : Globe := { G with C := { G.C with vec := fun _ => none }, L := [] }
  obtain ⟨a, m', k', b, c⟩ := map_fn (G := G0) ⟨nofun, nofun, h1, h2⟩ h dep d bl vs rs m s t r hf ht hd
    ⟨hm.size, hm.read, hm.span, hm.safe, hm.fixed, hm.len, hm.blk, hm.apart⟩ ha hv hB
  refine ⟨a, m', k', b, fun v ev => ?_⟩
  obtain ⟨x, u, s', e, y1, y2, y3, y4⟩ := c v ev
  exact ⟨x, u, s', e, y1, y2, ⟨y3.size, y3.read, y3.span, y3.safe, y3.fixed, y3.len, y3.blk, y3.apart⟩, y4⟩
end Small.Vec

import Small.VecSpanB
import Small.VecMap
/-! Procedures that are one loop with one store over a whole array. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {C : Cfg} {p : Proc} {q : Fn} {g : Dyn → K Unit}

theorem low_bits (w : W) (n : Nat) : n &&& (LN w - 1) = n % LN w := by
  cases w
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 2
  · exact Nat.and_two_pow_sub_one_eq_mod n 1
theorem span_fn (hG : G.Ok) (h : lowSpan C p = some (q, g)) : FnOk G p q (fun d k => g d >>= fun _ => pure k) := by
  intro dep d bl vs rs m s t r _ _ hd hm ha hv hB
  unfold lowSpan at h
  split at h <;> try cases h
  rename_i i lo a0 a ix e hbody hres
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨gap, _, c, hc, c0, hc0, k, hk, _, hw, ⟨b, v, n1, f⟩, hE, ⟨b', o, n2, f'⟩, hE', h⟩ := h
  split at hw <;> cases hw
  rename_i hw
  cases h
  obtain ⟨rfl, hl, hi', i64, hP, hout, honly, htab, hfit⟩ := hw
  obtain ⟨p1, p2, p3, p4, _, p6, p7⟩ := params_ok d.fp ha hv
  refine ⟨p1, ?_⟩
  dsimp only at hE hE' ⊢
  generalize hI : List.filter _ (readsE e).eraseDups = I at hE hE' ⊢
  have hI' : ∀ y ∈ I, y < p.head.vars.length ∧ (p.head.var y).w = (p.head.arr a).w ∧ y ≠ i := fun y hy => by
    rw [← hI] at hy
    simpa [and_assoc] using (List.mem_filter.1 hy).2
  have hP' : ∀ k ∈ (litsE e).eraseDups, k < (p.head.arr a).w.lim := fun k hk => by simpa using List.all_eq_true.1 hP k hk
  generalize (litsE e).eraseDups = P at hE hE' hP' ⊢
  clear hI hP
  have ea : (entered p.head vs m).arrs = m.arrs := by simp [entered, Head.frame, List.isEmpty_iff.1 hl]
  have lies : ∀ b c, (paramAcc p.head.params (1 + p.head.vars.length)).1[b]? = some c →
      Lies bl ((inner p.head rs m).at b) (p.head.arr b).w (p.head.arr b).out (d.ad.getD b 0) := fun b c e => by
    obtain ⟨r, x1, _⟩ := p7 b c e
    rw [at_old x1]; exact ha.lies b r x1
  generalize hn : (paramAcc p.head.params (1 + p.head.vars.length)).2.2 = n at *
  rw [hbody] at hB
  obtain ⟨_, len, _, _, t3, ⟨e1, rfl⟩, ⟨e2, rfl⟩, hB, rfl⟩ := hB
  cases e1
  have m0 := hm.vars ea
  obtain ⟨z1, z2, -⟩ := m0.holds (lies a0 c0 hc0)
  have el : ((inner p.head rs m).at a0).len = len := by
    rw [← z1, ← view_arr]; exact Option.some.inj e2
  have l64 : len < 2 ^ 64 := by
    have := z2.end_lt (m0.ends hG)
    have := Nat.le_mul_of_pos_right len (nb_pos (p.head.arr a0).w)
    rw [z1, el] at *; omega
  rw [Nat.sub_zero] at hB
  obtain ⟨S, val, U, s0, rfl, rfl, hS⟩ := iter_words _ hB
  have hR := rounds_of (W := (p.head.writable · = true)) (by simp [Head.writable, hout]) (s0 ▸ ha.5) (by rw [s0, p2]; exact hi') hk honly
    fun l hl => (hS l hl).2
  have out := lies a c hc
  rw [hout] at out
  generalize hw : (p.head.arr a).w = w at hE hI' hP' ⊢
  obtain ⟨σ2, b1, b2, b3⟩ := each_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (σ := s) (n0 := n + 4)
    (f := fun y v => spread w v (.var (1 + y))) (P := fun y r => y ∈ I → ∀ l < LN w, lane w.bits l r = (S 0).var y) I
    (Nat.le_refl _) (.refl _ _) fun y hy a σ1 _ k => by
      obtain ⟨q1, q2, _⟩ := hI' y hy
      have e : Opd.val σ1 (.var (1 + y)) = (S 0).var y := by rw [s0]; exact (k.var _ (by omega)).trans (p6 y q1).1
      obtain ⟨σ2, r1, r2, r3⟩ := spread_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (a := a)
        (show Opd.val σ1 (.var (1 + y)) < w.lim by rw [e, ← q2, s0]; exact (p6 y q1).2)
      exact ⟨σ2, r1, r2, fun _ l hl => (r3 l hl).trans e⟩
  obtain ⟨σ3, c1, c2, c3⟩ := each_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (σ := s) (n0 := n + 4)
    (f := fun k v => spread w v (.lit k)) (P := fun k r => ∀ l < LN w, lane w.bits l r = k) P
    (n := n + 4 + 2 * I.length) (by omega) b2 fun k hk a σ1 _ _ => spread_sound (hP' k hk)
  have s3 : Same n s σ3 := (b2.trans c2 (by omega)).mono (by omega)
  have lead : ∀ b c, (paramAcc p.head.params (1 + p.head.vars.length)).1[b]? = some c →
      Leads c n d.fp s (d.ad.getD b 0) ((inner p.head rs m).at b).len := fun b c e => by
    obtain ⟨r, x1, x2, _⟩ := p7 b c e
    rw [at_old x1]; exact x2
  have L0 := lead a0 c0 hc0
  rw [el] at L0
  have pos := LN_pos w
  have l16 : LN w ≤ 16 := by cases w <;> decide
  have md := Nat.div_add_mod len (LN w)
  have v3 : c0.len.val σ3 = len := (s3.opd L0.low.2).trans L0.len
  have g1 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (op := .and) (w := 64) (d := n + 1) (a := c0.len)
    (b := .lit (LN w - 1)) (s := σ3) (by omega) (by show LN w - 1 < _; omega) nofun
  rw [v3, show Alu.and.eval 64 len (Opd.val σ3 (.lit (LN w - 1))) = len % LN w from low_bits w len] at g1
  have s4 : Same n s (σ3.set (n + 1) (len % LN w)) := s3.trans (.set (Nat.le_refl _)) (by omega)
  have v4 : c0.len.val (σ3.set (n + 1) (len % LN w)) = len := (s4.opd L0.low.2).trans L0.len
  have g2 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap) (op := .sub) (w := 64) (d := n + 1) (a := c0.len)
    (b := .var (n + 1)) (s := σ3.set (n + 1) (len % LN w)) (by omega) (by rw [Opd.val, var_set_same]; omega) nofun
  rw [v4, Opd.val, var_set_same, show Alu.sub.eval 64 len (len % LN w) = LN w * (len / LN w) by simp only [Alu.eval]; omega] at g2
  generalize hσ : ((σ3.set (n + 1) (len % LN w)).set (n + 1) (LN w * (len / LN w))).set n 0 = σ6
  have s6 : Same n s σ6 := hσ ▸ (s4.trans (.set (Nat.le_refl _)) (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)
  have up : ∀ z, n + 4 ≤ z → σ6.var z = σ3.var z := fun z hz => by
    rw [← hσ, var_set_ne _ _ (by omega), var_set_ne _ _ (by omega), var_set_ne _ _ (by omega)]
  have vM : σ6.var (n + 1) = LN w * (len / LN w) := by rw [← hσ, var_set_ne _ _ (by omega), var_set_same]
  have h0 : Start ⟨C, w, n, number P (n + 4 + 2 * I.length)⟩ ⟨p.head, 1, (paramAcc p.head.params (1 + p.head.vars.length)).1, gap, gap, false⟩ d bl
      (inner p.head rs m) a i (n + 4 + 2 * I.length + 2 * P.length) (number I (n + 4)) (S 0) σ6 :=
    { inv := fun y z e => by
        obtain ⟨x1, x2, x3⟩ := number_mem (lookup_mem e)
        exact ⟨(hI' y x1).2.2, by show z ≠ n; omega, by omega, trivial, fun l hl => by
          rw [up z x2, c2.var _ (by omega)]; exact b3 y z (lookup_mem e) x1 l hl⟩
      pool := fun y z e => by
        obtain ⟨x1, x2, x3⟩ := number_mem (lookup_mem e)
        exact ⟨by show z ≠ n; omega, by omega, trivial, fun l hl => by rw [up z (by omega)]; exact c3 y z (lookup_mem e) l hl⟩
      iv := ⟨by show n < _; omega, by rw [s0, p2]; exact hi'⟩
      arr := fun b c e => ⟨(lead b c e).low.1, ((lead b c e).same s6 (Nat.le_refl _)).at_, _, lies b c e⟩
      out := hw ▸ out }
  have hN : Entry ⟨p.head, 1, (paramAcc p.head.params (1 + p.head.vars.length)).1, gap, gap, false⟩ d bl (inner p.head rs m) i n (S 0) σ6 :=
    ⟨⟨hi', i64, by rw [s0, p2]; exact hi', p4⟩, fun y (hy : y < p.head.vars.length) => by rw [s0, s6.var _ (by show 1 + y < n; omega)]; exact p6 y hy, fun b c e => by
      obtain ⟨r, _, _, x3, x4⟩ := p7 b c e
      exact ⟨(lead b c e).same s6 (Nat.le_refl _), x3, x4, _, lies b c e⟩⟩
  have le : LN w * (len / LN w) ≤ len := by omega
  obtain ⟨t5, σ7, d1, d2, d3, d4⟩ := span_lanes (enter := run G.E dep) (frame := gap) (lim := d.fp) (y := n + 1)
    (u := (List.range' 0 (LN w * (len / LN w))).flatMap U) hG hd.1 h0 hR (List.isEmpty_iff.1 htab) hc hE l64 ⟨by omega, by show n + 1 ≠ n; omega, vM⟩
    (length_words _ 0 fun l hl => by obtain ⟨⟨_, _, e⟩, _⟩ := hS l (Nat.lt_of_lt_of_le hl le); rw [e]; rfl)
    ⟨by rw [s0]; exact m0.same s6, .refl, ⟨rfl, rfl⟩, fun _ _ _ => rfl, by rw [← hσ]; exact var_set_same ..⟩
  subst hw
  obtain ⟨t8, σ8, f1, f2, f3, f4⟩ := span_tail (enter := run G.E dep) (frame := gap) (lim := d.fp) (t := n + 2) (y := n + 1) (hi := c0.len) (U := U)
    hG hd.1 hN hR (List.isEmpty_iff.1 htab) hc hfit out hE' ⟨by omega, by omega⟩ ⟨le, l64⟩ (fun l hl => (hS l hl).1)
    ⟨d2.mem, d2.framed, d2.rest, fun z a _ => d2.var z (by omega) (by show z ≠ n; omega)⟩
    ⟨(d2.var _ (by omega) (by show n + 1 ≠ n; omega)).trans vM, by omega⟩
    (by
      rw [← L0.len, ← s6.opd L0.low.2]
      have l := L0.low.2
      cases hc : c0.len with
      | lit _ => rfl
      | var y => rw [hc] at l; exact d2.var y (Nat.lt_of_lt_of_le l (by omega)) (Nat.ne_of_lt l))
  have arrs : left m (S len) = ⟨m.vars, (S len).arrs⟩ := by
    have := f2.mem.len
    rw [hm.len] at this
    simp [left, this]
  refine ⟨_, _, rfl, fun v ev => ?_⟩
  rw [hres] at ev ⊢
  cases ev
  refine ⟨lim_pos _, t5 ++ t8, σ8, ?_, rfl, f2.rest.2.trans s6.done, ?_, (Framed.of_mem s6.mem).trans f2.framed,
    by rw [noLeak_append, noLeak_append, noLeak_append, noLeak_leaks, d3, f3]; rfl, fun κ => ?_⟩
  · have g3 := exec_mov (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := gap)
      (s := (σ3.set (n + 1) (len % LN (p.head.arr a).w)).set (n + 1) (LN (p.head.arr a).w * (len / LN (p.head.arr a).w))) n (.lit 0)
    rw [show Opd.val _ (.lit 0) = 0 from rfl, hσ] at g3
    have all := exec_seq b1 (exec_seq c1 (exec_seq g1 (exec_seq g2 (exec_seq g3 (exec_seq d1 f1)))))
    simp only [loud, Bool.false_eq_true, if_false, List.nil_append] at all
    exact all
  · rw [arrs, ← f2.rest.1.trans s6.write]
    exact f2.mem.vars rfl
  · refine Turns.cast (t := [[], [0], []].map .leak ++ (.leak [len] :: (((List.range' 0 (LN (p.head.arr a).w * (len / LN (p.head.arr a).w))).flatMap U).map .leak ++
      (((List.range' (LN (p.head.arr a).w * (len / LN (p.head.arr a).w)) (len - LN (p.head.arr a).w * (len / LN (p.head.arr a).w))).flatMap U).map .leak ++
        [[]].map .leak)))) (u := [] ++ (t5 ++ (t8 ++ []))) ?_ ?_ (by simp)
    · have k3 := (f4 fun _ => K.skip 1 fun _ => κ s.done).trans (skip_turns [[]] fun _ => κ s.done)
      have k2 := (d4 fun _ => _).trans k3
      exact (skip_turns [[], [0], []] _).trans (Turns.get_leak [len] k2)
    · generalize LN (p.head.arr a).w * (len / LN (p.head.arr a).w) = M at le
      have : List.range' 0 len = List.range' 0 M ++ List.range' M (len - M) := by
        have := List.range'_append_1 (s := 0) (m := M) (n := len - M)
        rw [Nat.zero_add, show M + (len - M) = len by omega] at this
        exact this.symm
      rw [this]
      simp [Expr.leak]

theorem lowSpan_sound (h : lowSpan C p = some (q, g)) : MapOk p q g := by
  intro G h1 h2 dep d bl vs rs m s t r hf ht hd hm ha hv hB
  let G0 : Globe := { G with C := { G.C with vec := fun _ => none }, L := [] }
  obtain ⟨a, m', k', b, c⟩ := span_fn (G := G0) ⟨nofun, nofun, h1, h2⟩ h dep d bl vs rs m s t r hf ht hd
    ⟨hm.size, hm.read, hm.span, hm.safe, hm.fixed, hm.len, hm.blk, hm.apart⟩ ha hv hB
  refine ⟨a, m', k', b, fun v ev => ?_⟩
  obtain ⟨x, u, s', e, y1, y2, y3, y4⟩ := c v ev
  exact ⟨x, u, s', e, y1, y2, ⟨y3.size, y3.read, y3.span, y3.safe, y3.fixed, y3.len, y3.blk, y3.apart⟩, y4⟩
end Small.Vec

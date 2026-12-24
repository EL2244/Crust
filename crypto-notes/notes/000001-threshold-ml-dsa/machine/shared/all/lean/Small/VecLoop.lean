import Small.VecRound
/-! A loop in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {x : Ctx} {n : Nat} {d : Dyn} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat} {dead : List Nat}
  {v0 v : Lang.St} {σ0 σ : Ir.St}

/-- At the entry of the procedure. -/
structure Base (x : Ctx) (n : Nat) (d : Dyn) (v0 : Lang.St) (σ0 : Ir.St) : Prop where
  view : View x n d (fun _ => True) v0 σ0
  other : ∀ a c, x.acc a = some c → (∀ y ∈ c.base, x.vb + x.h.vars.length ≤ y) ∧ ∀ y, c.len = .var y → x.vb + x.h.vars.length ≤ y
  apart : ∀ r ∈ σ0.read ++ σ0.write, apart r (d.fp + x.scr, 16)
  size : d.fp + x.scr + 16 ≤ σ0.mem.size ∧ σ0.mem.size + 2 ^ 33 ≤ 2 ^ 64
/-- Between two statements of the procedure. -/
structure Top (x : Ctx) (n : Nat) (d : Dyn) (v0 : Lang.St) (σ0 : Ir.St) (dead : List Nat) (v : Lang.St) (σ : Ir.St) : Prop where
  vars : ∀ y, y ∉ dead → y < x.h.vars.length → σ.var (x.vb + y) = v.var y ∧ v.var y < (x.h.var y).w.lim
  other : ∀ z, x.vb + x.h.vars.length ≤ z → z < n → σ.var z = σ0.var z
  scr : Scr (d.fp + x.scr) { σ0 with write := (d.fp + x.scr, 16) :: σ0.write } σ
  arrs : v.arrs = v0.arrs ∧ v.vars.size = x.h.vars.length
theorem Top.holds (hb : Base x n d v0 σ0) (h : Top x n d v0 σ0 dead v σ) {a w A} (k : Holds σ0 a w A) : Holds σ a w A := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [h.scr.read, h.scr.write]
    exact inside_mono k.1 fun r hr => by simp only [List.mem_append, List.mem_cons] at hr ⊢; rcases hr with p | p <;> simp [p]
  · obtain ⟨r, hr, p, q⟩ := inside_iff.1 k.1
    have := hb.apart r hr
    have b : (i + 1) * nb w ≤ A.size * nb w := Nat.mul_le_mul_right _ hi
    rw [← k.2 i hi, shl_sh]
    rw [Nat.succ_mul] at b
    exact load_same fun z z1 z2 => by rw [h.scr.mem z (by unfold apart at this; omega)]
theorem Top.ends (hb : Base x n d v0 σ0) (h : Top x n d v0 σ0 dead v σ) : ∀ r ∈ σ.read ++ σ.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64 := fun r hr => by
  rw [h.scr.read, h.scr.write] at hr
  simp only [List.mem_append, List.mem_cons] at hr
  rcases hr with p | rfl | p
  · exact hb.view.ends r (List.mem_append_left _ p)
  · have := hb.size; omega
  · exact hb.view.ends r (List.mem_append_right _ p)
theorem Top.view (hb : Base x n d v0 σ0) (h : Top x n d v0 σ0 dead v σ) : View x n d (· ∉ dead) v σ := by
  refine ⟨h.vars, hb.view.low, fun a c e => ?_, h.ends hb⟩
  obtain ⟨p, q⟩ := hb.view.arr a c e
  obtain ⟨o1, o2⟩ := hb.other a c e
  have : v.arr a = v0.arr a := by simp only [Lang.St.arr, h.arrs.1]
  rw [this]
  refine ⟨⟨?_, ?_, p.low⟩, h.holds hb q⟩
  · rw [← p.at_]
    cases hc : c.base with
    | none => rfl
    | some z => exact congrArg (· + c.disp) (h.other z (o1 z hc) (p.low.1 z hc))
  · rw [← p.len]
    cases hc : c.len with
    | lit _ => rfl
    | var z => exact h.other z (o2 z hc) (by have := p.low.2; rwa [hc] at this)
theorem Top.same (h : Top x n d v0 σ0 dead v σ) (hl : x.vb + x.h.vars.length ≤ n) {σ'} (k : Same n σ σ') : Top x n d v0 σ0 dead v σ' :=
  ⟨fun y p q => by rw [k.var _ (by omega)]; exact h.vars y p q, fun z p q => (k.var z q).trans (h.other z p q),
    h.scr.trans (k.kept (G := fun _ => True)).scr, h.arrs⟩

/-- The sums are added up, one after the other. -/
theorem totals_sound {w : W} {fp scr vb n0 : Nat} (l : List Nat) : ∀ {n σ}, l.Nodup → n0 ≤ n → (∀ y ∈ l, vb + y < n0) →
    inside σ.write (fp + scr) 16 = true → fp + scr + 16 ≤ σ.mem.size →
    ∃ t σ2, exec E enter fp frame (each (fun y v => total w scr (vb + y) v) (number l n)) σ = some (t, false, σ2) ∧ Scr (fp + scr) σ σ2 ∧
      (∀ z < n0, (∀ y ∈ l, z ≠ vb + y) → σ2.var z = σ.var z) ∧
      (∀ y a, (y, a) ∈ number l n → σ2.var (vb + y) = (σ.var (vb + y) + sumTo (fun k => lane w.bits k (σ.var a)) (LN w)) % 2 ^ w.bits) ∧
      noLeak t = [] ∧ ∀ κ, Turns ((number l n).forM (fun _ => K.puts ((fp + scr) :: (List.range (16 / nb w)).map fun k => fp + scr + k <<< sh w)) κ)
        [] t (κ ()) := by
  induction l with
  | nil => intro n σ _ _ _ _ _; exact ⟨[], σ, exec_skip, (Kept.refl (G := fun _ => True) (n := 0)).scr, fun _ _ _ => rfl, nofun, rfl, fun _ => .refl _⟩
  | cons y l ih =>
    intro n σ hn h0 hl hi hs
    have hy := hl y List.mem_cons_self
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.1 hn
    obtain ⟨σ1, a1, a2, a3, a4⟩ := total_sound (E := E) (enter := enter) (frame := frame) (w := w) (y := vb + y) (v := n) (by omega) hi hs
    obtain ⟨t, σ2, b1, b2, b3, b4, b5, b6⟩ := ih (n := n + 2) (σ := σ1) hn2 (by omega) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (by rw [a2.write]; exact hi) (by rw [a2.size]; exact hs)
    refine ⟨_, σ2, exec_seq a1 b1, a2.trans b2, fun z p q => (b3 z p fun u hu => q u (List.mem_cons_of_mem _ hu)).trans
      (a3 z (q y List.mem_cons_self) (by omega)), fun z a hz => ?_, by rw [noLeak_append, noLeak_leaks1, b5]; rfl,
      fun κ => (puts_turns _ _).trans (b6 κ)⟩
    rcases List.mem_cons.1 hz with hz | hz
    · cases hz
      rw [b3 _ hy fun u hu e => hn1 (by rwa [Nat.add_left_cancel e]), a4]
    · obtain ⟨p, q, _⟩ := number_mem hz
      have := hl z (List.mem_cons_of_mem _ p)
      rw [b4 z a hz, a3 (vb + z) (fun e => hn1 (by rwa [← Nat.add_left_cancel e])) (by omega), a3 a (by omega) (by omega)]

theorem vecLoop_sound (hb : d.base = E.base) (B : Base x n d v0 σ0) {w : W} {i lo hi : Nat} {body : Stmt} {p f v' u}
    (h : vecLoop C x dead w i lo hi body n = some (p, f)) (ht : ∀ e ∈ body.exprs, ∀ T ∈ e.tables, TabAt C d.base σ0 T)
    (hT : Top x n d v0 σ0 dead v σ) (hr : prun (.for i (.lit lo) (.lit hi) body) v = some (v', u)) :
    ∃ t σ', exec E enter d.fp frame p σ = some (t, false, σ') ∧
      Top x n d v0 σ0 (i :: (sets body).filter (!(sums w body).contains ·) ++ dead) v' σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns (f d κ) (u.map .leak) t (κ ()) := by
  simp only [vecLoop, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨_, hw, ⟨b, m', n', g⟩, hS, h⟩ := h
  split at hw <;> cases hw
  rename_i hw
  obtain ⟨w8, lh, h32, hL, hi', hg, hnd, hlit⟩ := hw
  cases h
  simp only [number_length] at hS ⊢
  generalize hI : List.filter _ (reads body).eraseDups = I at hS ⊢
  have hI' : ∀ y ∈ I, y < x.h.vars.length ∧ (x.h.var y).w = w ∧ y ≠ i ∧ y ∉ dead ∧ y ∉ sets body := fun y hy => by
    rw [← hI] at hy
    simpa [and_assoc] using (List.mem_filter.1 hy).2
  have hA : ∀ y ∈ sums w body, y < x.h.vars.length ∧ (x.h.var y).w = w ∧ y ≠ i ∧ y ∉ dead := fun y hy => by
    simpa [and_assoc] using List.all_eq_true.1 hg y hy
  have hP : ∀ k ∈ (lits body).eraseDups, k < w.lim := fun k hk => by simpa using List.all_eq_true.1 hlit k (List.mem_eraseDups.1 hk)
  generalize (lits body).eraseDups = P at hS hP ⊢
  clear hI hg hlit
  have low := B.view.low
  obtain ⟨σ1, a1, a2, a3⟩ := each_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ) (n0 := n + 1)
    (f := fun _ v => .ins (.mov v (.lit 0))) (P := fun _ r => r = 0) (sums w body) (Nat.le_refl _) (.refl _ _)
    fun y _ a σ1 _ _ => ⟨_, exec_mov _ _, .set (Nat.le_refl _), var_set_same ..⟩
  obtain ⟨σ2, b1, b2, b3⟩ := each_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ) (n0 := n + 1)
    (f := fun y v => spread w v (.var (x.vb + y))) (P := fun y r => y ∈ I → ∀ l < LN w, lane w.bits l r = v.var y) I
    (n := n + 1 + 2 * (sums w body).length) (by omega) a2 fun y hy a σ1 _ k => by
      obtain ⟨p1, p2, _, p4, _⟩ := hI' y hy
      have e : Opd.val σ1 (.var (x.vb + y)) = v.var y := (k.var _ (by omega)).trans (hT.vars y p4 p1).1
      obtain ⟨σ2, q1, q2, q3⟩ := spread_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (a := a)
        (show Opd.val σ1 (.var (x.vb + y)) < w.lim by rw [e, ← p2]; exact (hT.vars y p4 p1).2)
      exact ⟨σ2, q1, q2, fun _ l hl => (q3 l hl).trans e⟩
  obtain ⟨σ3, c1, c2, c3⟩ := each_sound (E := E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ) (n0 := n + 1)
    (f := fun k v => spread w v (.lit k)) (P := fun k r => ∀ l < LN w, lane w.bits l r = k) P
    (n := n + 1 + 2 * (sums w body).length + 2 * I.length) (by omega) (a2.trans b2 (by omega))
    fun k hk a σ1 _ _ => spread_sound (hP k hk)
  have s3 : Same (n + 1) σ σ3 := (a2.trans b2 (by omega)).trans c2 (by omega)
  have s4 : Same n σ (σ3.set n lo) := (s3.mono (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)
  have T4 := hT.same low s4
  have W4 := T4.view B
  let G : Nat → Prop := fun z => z < n + 1 ∨ n + 1 + 2 * (sums w body).length ≤ z
  have h0 : Before ⟨C, w, n, number P (n + 1 + 2 * (sums w body).length + 2 * I.length)⟩ G x i body (number (sums w body) (n + 1))
      (number I (n + 1 + 2 * (sums w body).length)) (n + 1 + 2 * (sums w body).length + 2 * I.length + 2 * P.length) d lo v (σ3.set n lo) :=
    { sees := ⟨fun y a e => by
          obtain ⟨p, q, r⟩ := number_mem (lookup_mem e)
          exact ⟨by omega, .inr q, fun l hl => by rw [var_set_ne _ _ (by omega), c2.var _ (by omega)]; exact b3 y a (lookup_mem e) p l hl⟩,
        fun y a e => by
          obtain ⟨p, q, r⟩ := number_mem (lookup_mem e)
          exact ⟨by omega, .inr (by omega), fun l hl => by rw [var_set_ne _ _ (by omega)]; exact c3 y a (lookup_mem e) l hl⟩,
        ⟨by show n < _; omega, .inl (Nat.lt_succ_self _), var_set_same ..⟩, nofun,
        fun a c e => ⟨fun b hb => by have := (W4.arr a c e).1.low.1 b hb; exact ⟨by omega, .inl (by omega)⟩, (W4.arr a c e).1.at_, _,
          (W4.arr a c e).2, fun _ _ => rfl⟩, W4.ends, fun z hz => .inr (by omega)⟩
      sums := ⟨fun y a e => by obtain ⟨p, q, r⟩ := number_mem (lookup_mem e); exact ⟨by omega, by simp only [G]; omega⟩,
        fun y z a e e' => number_inj (lookup_mem e) (lookup_mem e')⟩
      apart := fun y a e => by
        have p := (number_mem (lookup_mem e)).1
        exact ⟨number_none fun k => (hI' y k).2.2.2.2 (sums_sets p), (hA y p).2.2.1⟩
      inv := fun y a e => by
        obtain ⟨p, q, r⟩ := number_mem (lookup_mem e)
        exact ⟨(hI' y p).2.2.1, (hI' y p).2.2.2.2, by show a ≠ n; omega⟩
      pool := fun y a e => by obtain ⟨p, q, r⟩ := number_mem (lookup_mem e); show a ≠ n; omega
      base := fun a c e b hb => by have := (W4.arr a c e).1.low.1 b hb; show b ≠ n; omega
      tabs := fun _ T hT' off ho => by
        obtain ⟨e, he, k⟩ := List.mem_flatMap.1 hT'
        exact T4.holds B (ht e he T k off ho)
      size := ⟨hi', Nat.le_of_eq hT.arrs.2.symm⟩ }
  simp only [prun, Expr.eval, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hr
  obtain ⟨⟨v1, u1⟩, hr, rfl, rfl⟩ := hr
  have pos := LN_pos w
  obtain ⟨R, hR⟩ : ∃ R, hi - lo = LN w * (R + 1) := by
    have e := Nat.div_add_mod (hi - lo) (LN w)
    rw [show (hi - lo) % LN w = 0 from hL] at e
    cases hq : (hi - lo) / LN w with
    | zero => rw [hq] at e; omega
    | succ R => exact ⟨R, by rw [hq] at e; omega⟩
  have hq : (hi - lo) / LN w = R + 1 := by rw [hR, Nat.mul_div_cancel_left _ pos]
  rw [hR] at hr
  obtain ⟨t, σ5, d1, d2, d3, d4⟩ := rounds_sound (enter := enter) (frame := frame) (r := 0) (hi := hi) hb hS h0 (by omega) R (by show lo + LN w * 0 + LN w * (R + 1) = hi; omega) hr
    ⟨.refl, var_set_same .., ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun y a e => by
      obtain ⟨p, q, r⟩ := number_mem (lookup_mem e)
      obtain ⟨p1, p2, _, p4⟩ := hA y p
      rw [var_set_ne _ _ (by omega), c2.var _ (by omega), b2.var _ (by omega), a3 y a (lookup_mem e)]
      simp only [lane_nought, sumTo_zero, Nat.add_zero, and_true]
      rw [← lim_eq, ← p2]; exact (hT.vars y p4 p1).2⟩
  have s5 : Same n σ σ5 := s4.trans ⟨d2.kept.mem, d2.kept.read, d2.kept.write, d2.kept.done, fun z hz => d2.kept.var z (by omega)
    ⟨fun y e => by have := (number_mem (lookup_mem e)).2.1; omega, by show z ≠ n; omega⟩⟩ (Nat.le_refl _)
  have T5 := hT.same low s5
  obtain ⟨t', σ6, e1, e2, e3, e4, e5, e6⟩ := totals_sound (E := E) (enter := enter) (frame := frame) (w := w) (fp := d.fp) (scr := x.scr)
    (vb := x.vb) (n0 := n) (sums w body) (n := n + 1) (σ := σ5) hnd (by omega) (fun y hy => by have := (hA y hy).1; omega)
    (by rw [T5.scr.write]; exact inside_self (r := (d.fp + x.scr, 16)) List.mem_cons_self) (by rw [T5.scr.size]; exact B.size.1)
  have loop : exec E enter d.fp frame (.loop n (.lit hi) (16 / nb w) (.seq b (.ins (.alu .add 64 n (.var n) (.lit (16 / nb w)))))) (σ3.set n lo) =
      some (.leak [R + 1] :: t, false, σ5) := by
    have : (hi - lo + LN w - 1) / LN w = R + 1 := by
      rw [hR, show LN w * (R + 1) + LN w - 1 = LN w - 1 + LN w * (R + 1) by omega, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have lt : R + 1 < 2 ^ 64 := by have := Nat.le_mul_of_pos_left (R + 1) pos; omega
    rw [Ir.exec]
    simp only [show Opd.val (σ3.set n lo) (.lit hi) = hi from rfl, var_set_same, show (hi - lo + 16 / nb w - 1) / (16 / nb w) = R + 1 from this, lt, if_true]
    exact congrArg (Option.map _) d1
  refine ⟨_, σ6, exec_seq a1 (exec_seq b1 (exec_seq c1 (exec_seq (exec_mov _ _) (exec_seq loop e1)))), ⟨fun y p q => ?_,
    fun z p q => (e3 z q fun y hy => by have := (hA y hy).1; omega).trans (T5.other z p q), T5.scr.trans e2,
    d2.arrs.1.trans hT.arrs.1, d2.arrs.2.trans hT.arrs.2⟩, by simp only [List.nil_append, noLeak_append, e5]; exact (List.append_nil _).trans d3, fun κ => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_filter, not_or] at p
    by_cases hy : y ∈ sums w body
    · obtain ⟨a, e⟩ := number_lookup hy (n + 1)
      obtain ⟨f1, f2⟩ := d2.sum y a e
      rw [e4 y a (lookup_mem e), (T5.vars y p.2.2 q).1, ← f2, Nat.mod_eq_of_lt f1, (hA y hy).2.1, lim_eq]
      exact ⟨rfl, f1⟩
    · rw [e3 _ (by omega) fun z hz e => hy (by rwa [Nat.add_left_cancel e]), d2.var y p.1 fun k => p.2.1 ⟨k, by simpa using hy⟩]
      exact T5.vars y p.2.2 q
  · rw [show (hi - lo) / (16 / nb w) = R + 1 from hq]
    exact ((skip_turns [[], [lo], [], [hi]] _).trans (((d4 _).trans (e6 κ)).put [R + 1])).cast (by simp [Expr.leak]) (by simp)

end Small.Vec

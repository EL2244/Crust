import NistP.GoSmall.Asm.SixesRuns
import NistP.GoSmall.Trace.Sound
/-! # doubleWords and stepsWords -/
namespace NistP.GoSmall.Asm.Arm.Six
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace SmallBase
set_option maxRecDepth 10000

variable {env : Env} {p : Program} {unit : String} {a : At}

theorem four {α} {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : List α} (h : l₁ ++ (l₂ ++ (l₃ ++ l₄)) = r₁ ++ (r₂ ++ (r₃ ++ r₄))) (a : l₁.length = r₁.length) (b : l₂.length = r₂.length) (c : l₃.length = r₃.length) :
    l₁ = r₁ ∧ l₂ = r₂ ∧ l₃ = r₃ ∧ l₄ = r₄ :=
  let ⟨x, h⟩ := List.append_inj h a; let ⟨y, h⟩ := List.append_inj h b; let ⟨z, h⟩ := List.append_inj h c; ⟨x, y, z, h⟩

abbrev Res (c : ℕ → W) (i : ℕ) (v : F384) : Prop := Residue params384.p (wds c i) v
theorem Res.of {c i u v} (h : Res c i u) (e : u = v) : Res c i v := e ▸ h
theorem cells_get (z : Where) (s : State) (b j) : (cells b j).map (z.get s) = wds (word s.mem z.w) (z.o b + j) := by simp [cells, wds, Nat.add_comm 2, Where.get, Nat.add_assoc]

/-- What a turn leaves in the four places of its results. -/
theorem turn_values {S : Seg} {z s s'} (A : S.After env (meaning sixTable) z s s') {l : Steps} {good} {vs : List F384} {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄}
    (e : S.ends = [j₁, j₂, j₃, j₄].flatMap (cells 0)) (pr : S.program = l.fn 1 vs.length [i₁, i₂, i₃, i₄]) (f : l.fine good vs.length vs.length)
    (o : [i₁, i₂, i₃, i₄].all fun i => vs.length ≤ i && i < vs.length + l.length)
    (h : ∀ i ∈ good, Residue params384.p ((List.range 6).map fun k => (S.ins.map (z.get s)).getD (1 + 6 * i + k) 0) (vs.getD i 0)) :
    let c := word s'.mem z.w; let r := l.run vs
    Res c (z.o 0 + j₁) (r.getD i₁ 0) ∧ Res c (z.o 0 + j₂) (r.getD i₂ 0) ∧ Res c (z.o 0 + j₃) (r.getD i₃ 0) ∧ Res c (z.o 0 + j₄) (r.getD i₄ 0) := by
  obtain ⟨ys, e1, r⟩ := Steps.eval _ f o h
  have := A.ends (by simp [e, cells])
  simp only [List.forall_mem_cons] at r
  rw [e, pr, e1] at this
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, cells_get] at this
  obtain ⟨a, b, c, d⟩ := four this (by simp [wds, r.1.1.1]) (by simp [wds, r.2.1.1.1]) (by simp [wds, r.2.2.1.1.1])
  simp only [Res, a, b, c, d]
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩

theorem double_ins (z : Where) (s : State) : ∀ i ∈ [4, 5, 6, 7], ((List.range 6).map fun k => ((doubleTurn a).ins.map (z.get s)).getD (1 + 6 * i + k) 0) = wds (word s.mem z.w) (z.o 0 + 6 * i) := by
  rw [show (doubleTurn a).ins = x 0 :: (List.range 8).flatMap fun i => cells 0 (6 * i) from (show _ = (doubleTurn ⟨0, 0, 0⟩).ins from rfl).trans (by decide +kernel)]
  simp [List.range_succ, cells, wds, Where.get, Nat.add_assoc]
theorem steps_ins (z : Where) (s : State) : (∀ i ∈ [0, 1, 2, 3], ((List.range 6).map fun k => ((stepsTurn a).ins.map (z.get s)).getD (1 + 6 * i + k) 0) = wds (word s.mem z.w) (z.o 0 + 6 * i)) ∧
    ∀ i ∈ [1, 2], ((List.range 6).map fun k => ((stepsTurn a).ins.map (z.get s)).getD (1 + 6 * (12 + i) + k) 0) = wds (word s.mem z.w) (z.o i) := by
  rw [show (stepsTurn a).ins = x 0 :: ((List.range 13).flatMap (fun i => cells 0 (6 * i)) ++ cells 1 0 ++ cells 2 0) from (show _ = (stepsTurn ⟨0, 0, 0⟩).ins from rfl).trans (by decide +kernel)]
  simp [List.range_succ, cells, wds, Where.get, Nat.add_assoc]

/-- A loop on a state at cell d, with registers `regs k` and values `vals k` when k turns are to go. -/
structure Round (env : Env) (p : Program) (unit : String) (a : At) (i : ℕ) (regs : Prop) (vals : (ℕ → W) → Prop) (g : Shown) (x : State × Task) (s : State) : Prop where
  called : Called env p unit a.entry g x
  mid : Mid env p g x (· ∈ x.2.written) s
  rip : s.rip = env.sym (.code i)
  base : s.reg (A64.xLoc 3) = g.cell g.d + 288
  regs : regs
  vals : vals (word s.mem g.w)

/-! ## doubleWords -/

def dbl (k : ℕ) (v : ℕ → F384) : Plane F384 := (ring _).doubles k ((ring _).plane (v 4) (v 5) (v 6) (v 7))
theorem doubles_succ {α} (A : Ops α) : ∀ k q, A.doubles (k + 1) q = A.double (A.doubles k q)
  | 0, _ => rfl
  | k + 1, q => doubles_succ A k (A.double q)
def Doubled (g : Shown) (x : State × Task) (k : ℕ) (c : ℕ → W) : Prop :=
  ∀ v : ℕ → F384, (∀ i ∈ [4, 5, 6, 7], Res (word x.1.mem g.w) (g.d + 6 * i) (v i)) →
    Res c (g.d + 24) (dbl k v).σ ∧ Res c (g.d + 30) (dbl k v).η ∧ Res c (g.d + 36) (dbl k v).t ∧ Res c (g.d + 42) ((dbl k v).w + (dbl k v).σ)
theorem dbl_e (k v) : (dbl k v).e = (dbl k v).w - (dbl k v).t := by
  cases k with
  | zero => rfl
  | succ k => rw [dbl, doubles_succ]; rfl

theorem double_task {g x} (C : Called env p "doubleWords" a.entry g x) : g.args = [g.cell g.d, .ofNat 64 g.n] ∧ 0 < g.ptrs.length ∧ 1 ≤ g.n ∧ g.n < 2 ^ 16 ∧ (∀ i, i ∈ x.2.written ↔ g.d ≤ i ∧ i < g.d + 48) ∧
    (∀ y ∈ x.2.lanes, ∀ i ∈ y.1.cells, i ∈ x.2.written) ∧ ∀ c, Doubled g x g.n c → x.2.Made params384.p (word x.1.mem g.w) c := by
  obtain ⟨sp, lr, w, ptrs, nums, size⟩ := g; obtain ⟨s0, t⟩ := x
  have e : wordTask _ ptrs nums = some t := C.task
  clear C
  unfold wordTask at e
  split at e <;> simp only [String.reduceEq, false_and, true_and, false_or, true_or, or_self, or_true, if_false, if_true, reduceCtorEq] at e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  rename_i s n
  refine ⟨rfl, Nat.one_pos, c.1, c.2, fun i => ?_, fun y hy i hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hi⟩), fun c' d ν h => ?_⟩
  · simp [Task.written, sixAt, List.range_succ, Shown.d, List.mem_range'_1]; omega
  · have k (i) (hi : i < 4) : Res (word s0.mem w) (s + 24 + 6 * i) (ν (sixAt (s + 24 + 6 * i))) := by
      have := h (sixAt (s + 24 + 6 * i)) (List.mem_flatMap.2 ⟨(sixAt (s + 24 + 6 * 0), .chain (.doubles n) _ 0), List.mem_map.2 ⟨(_, 0), .head _, rfl⟩, List.mem_map_of_mem (List.mem_range.2 hi)⟩)
      rwa [sixAt, List.map_map] at this
    have := d (fun i => ν (sixAt (s + 24 + 6 * (i - 4)))) (by simp only [List.forall_mem_cons]; exact ⟨k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), nofun⟩)
    simp only [List.range_succ (n := 3), List.range_succ (n := 2), List.range_succ (n := 1), List.range_succ (n := 0), List.range_zero, List.nil_append, List.cons_append, List.map, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons,
      Elem.value, Chain.run, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, nofun⟩

theorem count_eval (n : W) : (total (doubleAgain a).control).fn 0 [n] = [Op.eval .sub n 1 0] ++ [gone n] := by
  simp [total, doubleAgain, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, gone]

theorem double (hl : Loaded env p) (h : ∀ S ∈ doubleSegs a, ∃ k, passes p sixTable S k = true) :
    Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p "doubleWords" a.entry g x) (Ends params384.p) := by
  simp only [doubleSegs, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  let I (i : ℕ) (l : Loc) (t k : ℕ) (g : Shown) (x : State × Task) (s : State) := Round env p "doubleWords" a i (s.reg l = .ofNat 64 (g.n - t)) (Doubled g x k) g x s
  have sz {g x} (C : Called env p "doubleWords" a.entry g x) : g.d + 48 ≤ g.size := C.size ▸ reach_lt (i := g.d + 47) (.inl (((double_task C).2.2.2.2.1 _).2 (by omega)))
  have turn {ι : Type} (γ : ι → Shown) (t : ι → ℕ) : Walk env (fun g => Seen env p (γ g)) (fun g => I a.turn (A64.xLoc 0) (t g) (t g) (γ g)) fun g => I a.tail (Loc.v 0 0) (t g) (t g + 1) (γ g) := by
    have sees {o st i} (c : (doubleTurn a).Sees o st i) : o 0 ≤ i ∧ i < o 0 + 48 := by simpa [Seg.Sees, doubleTurn, line] using c
    refine step hl h3 inlines (fun g => (γ g).at fun _ => (γ g).d) (fun _ => []) ?_ ?_
    · intro g x s T
      have r := double_task T.called; have := sz T.called
      refine ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, by simpa [Seg.Lies, doubleTurn, line, Shown.at] using this, T.rip, ?_, rfl, nofun, fun e c => touches c r.2.1 fun st i c => .inl ((r.2.2.2.2.1 i).2 (sees (o := fun _ => (γ g).d) c))⟩
      rintro _ (_ | ⟨_, ⟨⟩⟩); exact T.base
    · intro g x s s' T A
      have r := double_task T.called; have := sz T.called
      refine ⟨T.called, T.mid.next A rfl (fun _ h => h) (fun i c => ⟨(r.2.2.2.2.1 i).2 (sees (o := fun _ => (γ g).d) c), by have := sees (o := fun _ => (γ g).d) c; omega⟩) fun _ h => h, A.rip, A.left _ (.head _),
        (show s'.reg _ = s.reg _ from A.left _ (.tail _ (.head _))).trans T.regs, fun v hv => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := T.vals v hv
      have := turn_values A (l := doubling) (good := [4, 5, 6, 7]) (vs := [0, 0, 0, 0, (dbl (t g) v).σ, (dbl (t g) v).η, (dbl (t g) v).t, (dbl (t g) v).w + (dbl (t g) v).σ]) rfl rfl rfl rfl fun i hi => by
        rw [double_ins _ _ i hi]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl; exacts [a1, a2, a3, a4]
      have e := dbl_e (t g) v
      have s : dbl (t g + 1) v = (ring _).double (dbl (t g) v) := doubles_succ ..
      rw [s]
      generalize dbl (t g) v = q at this e
      simp only [Steps.run, doubling, List.foldl, List.map, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, ops] at this
      refine ⟨this.1.of ?_, this.2.1.of ?_, this.2.2.1.of ?_, this.2.2.2.of ?_⟩ <;> simp only [Ops.double, ring, e] <;> ring
  have f := fun size => bare (S := doubleAgain a) (o := id) ⟨rfl, rfl⟩ size
  have again : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 + 1 < g.1.n ∧ I a.tail (Loc.v 0 0) g.2 (g.2 + 1) g.1 x s) fun g => I a.turn (A64.xLoc 0) (g.2 + 1) (g.2 + 1) g.1 := by
    refine step hl h1 inlines (fun g => g.1.at id) (fun g => [.ofNat 64 (g.1.n - g.2)]) ?_ ?_
    · rintro g x s ⟨lt, T⟩
      have r := double_task T.called
      exact ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, (f _).1, T.rip, nofun, congrArg ([·]) T.regs, by
        rw [count_eval]; exact List.forall_mem_singleton.2 (less_eval (by omega) (by omega)).2, fun e c => touches c r.2.1 fun _ _ c => ((f 0).2 _ _ c).elim⟩
    · rintro g x s s' ⟨lt, T⟩ A
      have r := double_task T.called; have := sz T.called
      have o := A.outs
      rw [show (doubleAgain a).nums.map _ = _ from congrArg ([·]) T.regs, count_eval, (less_eval (by omega) (by omega)).1] at o
      have same (i) (hi : i + 6 ≤ g.1.size) : wds (word s'.mem g.1.w) i = wds (word s.mem g.1.w) i :=
        wds_congr fun j _ _ => A.mem.word T.mid.ok (fun i c => ((f 0).2 _ _ c).elim) (by show _ < g.1.size; omega) ((f 0).2 _ _)
      refine ⟨T.called, T.mid.next A rfl (fun l hl => .tail _ hl) (fun i c => ((f 0).2 _ _ c).elim) fun _ c => c, A.rip, (A.kept _ (.head _)).trans T.base, (List.cons.inj o).1, fun v hv => ?_⟩
      simp only [Res, same _ (by omega : g.1.d + 24 + 6 ≤ _), same _ (by omega : g.1.d + 30 + 6 ≤ _), same _ (by omega : g.1.d + 36 + 6 ≤ _), same _ (by omega : g.1.d + 42 + 6 ≤ _)]
      exact T.vals v hv
  have start : Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p "doubleWords" a.entry g x) (I a.turn (A64.xLoc 0) 0 0) :=
    (head hl inlines h0 rfl fun g x C => ⟨by rw [(double_task C).1]; rfl, (double_task C).2.1⟩).mono (fun _ _ _ h => h) fun g x s ⟨C, M, r, o⟩ => by
      have := sz C
      rw [(double_task C).1] at o
      simp [total, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, Where.get, Arm.x] at o
      have same (i) (hi : i + 6 ≤ g.size) : wds (word s.mem g.w) i = wds (word x.1.mem g.w) i := wds_congr fun j _ _ => M.mem.word M.first nofun (by show _ < g.size; omega) id
      refine ⟨C, ⟨M.first, M.ok, M.aligned, M.mem.mono nofun, M.sp, M.fp, M.lr, M.regs⟩, r, o.1, o.2, fun v hv => ?_⟩
      simp only [List.forall_mem_cons] at hv
      simp only [Res, same _ (by omega : g.d + 24 + 6 ≤ _), same _ (by omega : g.d + 30 + 6 ≤ _), same _ (by omega : g.d + 36 + 6 ≤ _), same _ (by omega : g.d + 42 + 6 ≤ _)]
      exact ⟨hv.1, hv.2.1, hv.2.2.1, by rw [show (dbl 0 v).w + (dbl 0 v).σ = v 7 from sub_add_cancel ..]; exact hv.2.2.2.1⟩
  have w1 : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 < g.1.n - 1 ∧ I a.turn (A64.xLoc 0) g.2 g.2 g.1 x s) fun g => I a.turn (A64.xLoc 0) (g.2 + 1) (g.2 + 1) g.1 :=
    ((keep (turn (fun g : Shown × ℕ => g.1) (·.2)) fun g _ => g.2 + 1 < g.1.n).mono (fun _ _ _ h => ⟨Nat.lt_sub_iff_add_lt.1 h.1, h.2⟩) fun _ _ _ h => h).trans again
  have w2 := Walk.loop (I := fun t => I a.turn (A64.xLoc 0) t t) (fun g => g.n - 1) w1
  refine ((start.trans w2).trans (turn (fun g => g) fun g => g.n - 1)).trans ((back (unit := "doubleWords") (entry := a.entry) (c := Loc.v 0 0) hl inlines h2).mono (fun g x s T => ?_) fun _ _ _ h => h)
  have r := double_task T.called; have := sz T.called; have q := T.regs; have v := T.vals
  rw [show g.n - (g.n - 1) = 1 by omega] at q; rw [show g.n - 1 + 1 = g.n by omega] at v
  exact ⟨T.called, r.2.1, T.mid, T.rip, q, r.2.2.2.2.2.2 _ v, fun y hy i hi => by have := (r.2.2.2.2.1 i).1 (r.2.2.2.2.2.1 y hy i hi); omega⟩

/-! ## stepsWords -/

def stp (n : ℕ) (v x y : ℕ → F384) : ℕ → SmallBase.Turn F384
  | 0 => ⟨v 2, v 3, v 0, v 1, x n * v 2⟩
  | k + 1 => (ring _).turn (stp n v x y k) (y (n - k)) (x (n - k), y (n - k - 1)) (x (n - k - 1))
theorem stp_steps (n v x y) : ∀ k ≤ n, Chain.steps (ring _) x y (n - k) (stp n v x y k) = Chain.steps (ring _) x y n (stp n v x y 0)
  | 0, _ => rfl
  | k + 1, h => by
    rw [← stp_steps n v x y k (by omega), show n - k = n - (k + 1) + 1 by omega, Chain.steps, stp, show n - k = n - (k + 1) + 1 by omega]; rfl
theorem stp_b (n v x y k) : (stp n v x y k).b = x (n - k) * (stp n v x y k).z := by cases k <;> rfl
def Stepped (g : Shown) (x : State × Task) (k : ℕ) (c : ℕ → W) : Prop :=
  ∀ v xs ys : ℕ → F384, (∀ i ∈ [0, 1, 2, 3], Res (word x.1.mem g.w) (g.d + 6 * i) (v i)) → (∀ j < g.n, Res (word x.1.mem g.w) (g.a + 6 * j) (xs (j + 1)) ∧ Res (word x.1.mem g.w) (g.b + 6 * j) (ys j)) → ys g.n = 0 →
    let s := stp g.n v xs ys k
    Res c (g.d + 0) s.X ∧ Res c (g.d + 6) (s.w - ys (g.n - k) * s.e) ∧ Res c (g.d + 12) s.z ∧ Res c (g.d + 18) s.e

theorem mem_run {a n i} : i ∈ ((List.range n).map fun j => sixAt (a + 6 * j)).flatMap (·.cells) ↔ a ≤ i ∧ i < a + 6 * n := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, sixAt]
  exact ⟨by rintro ⟨_, ⟨j, _, rfl⟩, h⟩; obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; have := List.mem_range.1 ‹k ∈ _›; omega,
    fun h => ⟨_, ⟨(i - a) / 6, by omega, rfl⟩, List.mem_map.2 ⟨(i - a) % 6, List.mem_range.2 (by omega), by omega⟩⟩⟩

theorem steps_task {g x} (C : Called env p "stepsWords" a.entry g x) : g.args = [g.cell g.d, g.cell g.a, g.cell g.b, .ofNat 64 g.n] ∧ 0 < g.ptrs.length ∧
    (1 ≤ g.n ∧ (g.d + 78 ≤ g.a ∨ g.a + 6 * g.n ≤ g.d) ∧ (g.d + 78 ≤ g.b ∨ g.b + 6 * g.n ≤ g.d)) ∧ (∀ i, g.a ≤ i ∧ i < g.a + 6 * g.n ∨ g.b ≤ i ∧ i < g.b + 6 * g.n → i ∈ x.2.sources) ∧
    (∀ i, i ∈ x.2.written ↔ g.d ≤ i ∧ i < g.d + 78) ∧ (∀ y ∈ x.2.lanes, ∀ i ∈ y.1.cells, i ∈ x.2.written) ∧ ∀ c, Stepped g x g.n c → x.2.Made params384.p (word x.1.mem g.w) c := by
  obtain ⟨sp, lr, w, ptrs, nums, size⟩ := g; obtain ⟨s0, t⟩ := x
  have e : wordTask _ ptrs nums = some t := C.task
  clear C
  unfold wordTask at e
  split at e <;> simp only [String.reduceEq, false_and, true_and, false_or, true_or, or_self, or_true, if_false, if_true, reduceCtorEq] at e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  rename_i s X Y n
  let l := ((List.range 4).map fun i => sixAt (s + 6 * i)) ++ ((List.range n).map fun i => sixAt (X + 6 * i)) ++ (List.range n).map fun i => sixAt (Y + 6 * i)
  have src (y) (hy : y ∈ l) : y ∈ (List.map (fun x : Trace.Src × ℕ => (x.1, Elem.chain (.plain n) l x.2)) ((List.range 4).map fun i => sixAt (s + 6 * i)).zipIdx).flatMap (·.2.srcs) :=
    List.mem_flatMap.2 ⟨(sixAt (s + 6 * 0), .chain (.plain n) l 0), List.mem_map.2 ⟨(_, 0), .head _, rfl⟩, hy⟩
  refine ⟨rfl, Nat.succ_pos _, c, fun i hi => ?_, fun i => ?_, fun y hy i hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hi⟩), fun c' d ν h => ?_⟩
  · rcases hi with hi | hi <;> obtain ⟨y, hy, hi⟩ := List.mem_flatMap.1 (mem_run.2 hi)
    exacts [List.mem_flatMap.2 ⟨y, src y (List.mem_append_left _ (List.mem_append_right _ hy)), hi⟩, List.mem_flatMap.2 ⟨y, src y (List.mem_append_right _ hy), hi⟩]
  · simp [Task.written, sixAt, List.range_succ, Shown.d, List.mem_range'_1]; omega
  · have get (i j) (e : l[i]? = some (sixAt j)) : Res (word s0.mem w) j ((l.map ν).getD i 0) := by
      have := h _ (src _ (List.mem_of_getElem? e))
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, e]; rwa [sixAt, List.map_map] at this
    have := d (fun i => (l.map ν).getD i 0) (fun j => if j = 0 then 0 else (l.map ν).getD (3 + j) 0) (fun j => (l.map ν).getD (4 + n + j) 0)
      (by simp only [List.forall_mem_cons]; exact ⟨get 0 _ rfl, get 1 _ rfl, get 2 _ rfl, get 3 _ rfl, nofun⟩) (fun j (hj : j < n) => ⟨by
        rw [if_neg j.succ_ne_zero]
        exact get _ (X + 6 * j) (by rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]; simp [hj, show 3 + (j + 1) - 4 = j by omega]),
        get _ (Y + 6 * j) (by rw [List.getElem?_append_right (by simp)]; simp [hj])⟩) (by
        show (l.map ν).getD (4 + n + n) 0 = 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [l]; omega)]; rfl)
    have e := stp_steps n (fun i => (l.map ν).getD i 0) (fun j => if j = 0 then 0 else (l.map ν).getD (3 + j) 0) (fun j => (l.map ν).getD (4 + n + j) 0) n le_rfl
    rw [Nat.sub_self, Chain.steps, stp, if_neg (by omega)] at e
    simp only [Shown.n, List.getD_cons_zero, Nat.sub_self, e] at this
    simp only [List.range_succ (n := 3), List.range_succ (n := 2), List.range_succ (n := 1), List.range_succ (n := 0), List.range_zero, List.nil_append, List.cons_append, List.map, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, Elem.value, Chain.run, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, nofun⟩

theorem steps_eval (n u v : W) : (total (stepsAgain a).control).fn 0 [n, u, v] = [Op.eval .sub n 1 0, u, v] ++ [gone n] := by
  simp [total, stepsAgain, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, gone]

theorem steps (hl : Loaded env p) (h : ∀ S ∈ stepsSegs a, ∃ k, passes p sixTable S k = true) :
    Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p "stepsWords" a.entry g x) (Ends params384.p) := by
  simp only [stepsSegs, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  let I (i : ℕ) (l : ℕ → Loc) (t k : ℕ) (g : Shown) (x : State × Task) (s : State) := Round env p "stepsWords" a i
    ([s.reg (l 0), s.reg (l 1), s.reg (l 2)] = [.ofNat 64 (g.n - t), g.cell (g.a + 6 * (g.n - k)), g.cell (g.b + 6 * (g.n - k))]) (Stepped g x k) g x s
  have sz {g x} (C : Called env p "stepsWords" a.entry g x) : g.d + 78 ≤ g.size ∧ g.a + 6 * g.n ≤ g.size ∧ g.b + 6 * g.n ≤ g.size ∧ g.n < 2 ^ 64 := by
    have r := steps_task C; have := r.2.2.1.1; have := C.entry.nowrap.2.2
    have := reach_lt (.inl ((r.2.2.2.2.1 (g.d + 77)).2 (by omega))); have := reach_lt (.inr (r.2.2.2.1 (g.a + 6 * g.n - 1) (by omega))); have := reach_lt (.inr (r.2.2.2.1 (g.b + 6 * g.n - 1) (by omega)))
    rw [C.size] at *; omega
  have turn {ι : Type} (γ : ι → Shown) (t : ι → ℕ) : Walk env (fun g => Seen env p (γ g)) (fun g x s => t g < (γ g).n ∧ I a.turn A64.xLoc (t g) (t g) (γ g) x s) fun g => I a.tail (Loc.v · 0) (t g) (t g + 1) (γ g) := by
    have sees {o st i} (c : (stepsTurn a).Sees o st i) : o 0 ≤ i ∧ i < o 0 + 78 ∨ st = false ∧ (o 1 ≤ i ∧ i < o 1 + 6 ∨ o 2 ≤ i ∧ i < o 2 + 6) := by
      revert c; cases st <;> simp [Seg.Sees, stepsTurn, line]
    let o (g : ι) (i : ℕ) := if i = 0 then (γ g).d else if i = 1 then (γ g).a + 6 * ((γ g).n - (t g + 1)) else (γ g).b + 6 * ((γ g).n - (t g + 1))
    have o0 (g) : o g 0 = (γ g).d := rfl
    have o1 (g) : o g 1 = (γ g).a + 6 * ((γ g).n - (t g + 1)) := rfl
    have o2 (g) : o g 2 = (γ g).b + 6 * ((γ g).n - (t g + 1)) := rfl
    refine step hl h3 inlines (fun g => (γ g).at (o g)) (fun _ => []) ?_ ?_
    · rintro g x s ⟨lt, T⟩
      have r := steps_task T.called; have := sz T.called; have := r.2.2.1; have q := T.regs; have := o1 g; have := o2 g
      simp only [List.cons.injEq] at q
      refine ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, by simp [Seg.Lies, stepsTurn, line, Shown.at, o0, o1, o2]; omega, T.rip, ?_, rfl, nofun, fun e c => touches c r.2.1 fun st i c => ?_⟩
      · rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
        · exact T.base
        · exact q.2.1.trans ((congrArg _ (by omega)).trans (cell_add (γ g) (o g 1)).symm)
        · exact q.2.2.1.trans ((congrArg _ (by omega)).trans (cell_add (γ g) (o g 2)).symm)
      · have := sees c; rw [o0, o1, o2] at this
        exact this.elim (fun c => .inl ((r.2.2.2.2.1 i).2 c)) fun c => .inr (.inl (r.2.2.2.1 i (by omega)))
    · rintro g x s s' ⟨lt, T⟩ A
      have r := steps_task T.called; have := sz T.called; have := r.2.2.1; have q := T.regs; have := o1 g; have := o2 g
      simp only [List.cons.injEq] at q
      have wr (i) (c : (stepsTurn a).Sees (o g) true i) : (γ g).d ≤ i ∧ i < (γ g).d + 78 := (sees c).resolve_right (by simp)
      have l1 : s'.reg (Loc.v 0 0) = s.reg _ := A.left _ (.tail _ (.head _))
      have l2 : s'.reg (Loc.v 1 0) = _ := (A.left _ (.tail _ (.tail _ (.head _)))).trans (BitVec.add_zero _)
      have l3 : s'.reg (Loc.v 2 0) = _ := (A.left _ (.tail _ (.tail _ (.tail _ (.head _))))).trans (BitVec.add_zero _)
      refine ⟨T.called, T.mid.next A rfl (fun _ h => h) (fun i c => ⟨(r.2.2.2.2.1 i).2 (wr i c), by have := wr i c; omega⟩) fun _ h => h, A.rip, A.left _ (.head _),
        by rw [l1, l2, l3, q.1]; rfl, fun v xs ys hv hx hy => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := T.vals v xs ys hv hx hy
      have old {i} (hi : i + 6 ≤ (γ g).size) (c : i + 6 ≤ (γ g).d ∨ (γ g).d + 78 ≤ i) : wds (word s.mem (γ g).w) i = wds (word x.1.mem (γ g).w) i :=
        wds_congr fun j _ _ => T.mid.mem.word T.mid.first (fun i c => by have := (r.2.2.2.2.1 i).1 c; show _ < (γ g).size; omega) (by show _ < (γ g).size; omega) fun c => by have := (r.2.2.2.2.1 j).1 c; omega
      obtain ⟨b1, b2⟩ := hx ((γ g).n - (t g + 1)) (by omega)
      rw [show (γ g).n - (t g + 1) + 1 = (γ g).n - t g by omega] at b1
      have e := stp_b (γ g).n v xs ys (t g)
      simp only [stp, Nat.sub_sub]
      generalize stp (γ g).n v xs ys (t g) = q at a1 a2 a3 a4 e
      have := turn_values A (l := stepping) (good := [0, 1, 2, 3, 13, 14]) (vs := [q.X, q.w - ys ((γ g).n - t g) * q.e, q.z, q.e, 0, 0, 0, 0, 0, 0, 0, 0, 0, xs ((γ g).n - t g), ys ((γ g).n - (t g + 1))]) rfl rfl rfl rfl fun i hi => by
        have k := steps_ins (a := a) ((γ g).at (o g)) s
        simp only [List.forall_mem_cons] at k
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [k.1.1 ▸ a1, k.1.2.1 ▸ a2, k.1.2.2.1 ▸ a3, k.1.2.2.2.1 ▸ a4, k.2.1 ▸ (old (i := o g 1) (by omega) (by omega)).symm ▸ b1, k.2.2.1 ▸ (old (i := o g 2) (by omega) (by omega)).symm ▸ b2]
      simp only [Steps.run, stepping, List.foldl, List.map, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, ops] at this
      refine ⟨this.1.of ?_, this.2.1.of ?_, this.2.2.1.of ?_, this.2.2.2.of ?_⟩ <;> simp only [Ops.turn, Ops.dbl, ring, e] <;> ring
  have f := fun size => bare (S := stepsAgain a) (o := id) ⟨rfl, rfl⟩ size
  have again : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 + 1 < g.1.n ∧ I a.tail (Loc.v · 0) g.2 (g.2 + 1) g.1 x s) fun g => I a.turn A64.xLoc (g.2 + 1) (g.2 + 1) g.1 := by
    refine step hl h1 inlines (fun g => g.1.at id) (fun g => [.ofNat 64 (g.1.n - g.2), g.1.cell (g.1.a + 6 * (g.1.n - (g.2 + 1))), g.1.cell (g.1.b + 6 * (g.1.n - (g.2 + 1)))]) ?_ ?_
    · rintro g x s ⟨lt, T⟩
      have r := steps_task T.called; have := sz T.called
      exact ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, (f _).1, T.rip, nofun, T.regs, by
        rw [steps_eval]; exact List.forall_mem_singleton.2 (less_eval (by omega) (by omega)).2, fun e c => touches c r.2.1 fun _ _ c => ((f 0).2 _ _ c).elim⟩
    · rintro g x s s' ⟨lt, T⟩ A
      have r := steps_task T.called; have := sz T.called
      have o := A.outs
      rw [show (stepsAgain a).nums.map ((g.1.at id).get s) = _ from T.regs, steps_eval, (less_eval (by omega) (by omega)).1] at o
      have same (i) (hi : i + 6 ≤ g.1.size) : wds (word s'.mem g.1.w) i = wds (word s.mem g.1.w) i :=
        wds_congr fun j _ _ => A.mem.word T.mid.ok (fun i c => ((f 0).2 _ _ c).elim) (by show _ < g.1.size; omega) ((f 0).2 _ _)
      refine ⟨T.called, T.mid.next A rfl (fun l hl => .tail _ hl) (fun i c => ((f 0).2 _ _ c).elim) fun _ c => c, A.rip, (A.kept _ (.head _)).trans T.base, o, fun v xs ys hv hx hy => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := T.vals v xs ys hv hx hy
      have k {i u} (hi : i + 6 ≤ g.1.size) (h : Res (word s.mem g.1.w) i u) : Res (word s'.mem g.1.w) i u := by rwa [Res, same i hi]
      exact ⟨k (by omega) a1, k (by omega) a2, k (by omega) a3, k (by omega) a4⟩
  have start : Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p "stepsWords" a.entry g x) (I a.turn A64.xLoc 0 0) :=
    (head hl inlines h0 rfl fun g x C => ⟨by rw [(steps_task C).1]; rfl, (steps_task C).2.1⟩).mono (fun _ _ _ h => h) fun g x s ⟨C, M, r, o⟩ => by
      have := sz C
      rw [(steps_task C).1] at o
      simp [total, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, Where.get, Arm.x] at o
      have same (i) (hi : i + 6 ≤ g.size) : wds (word s.mem g.w) i = wds (word x.1.mem g.w) i := wds_congr fun j _ _ => M.mem.word M.first nofun (by show _ < g.size; omega) id
      have far (i) : Op.eval .add (g.cell i) (Op.eval .mul (.ofNat 64 g.n) 48#64 0#64) 0#64 = g.cell (i + 6 * (g.n - 0)) := by
        show g.w + _ + BitVec.ofNat 64 _ * .ofNat 64 48 = _; rw [← BitVec.ofNat_mul, plus]; unfold Shown.cell; congr 2; omega
      refine ⟨C, ⟨M.first, M.ok, M.aligned, M.mem.mono nofun, M.sp, M.fp, M.lr, M.regs⟩, r, o.1, by rw [o.2.1, o.2.2.1, o.2.2.2, far, far, Nat.sub_zero], fun v xs ys hv hx hy => ?_⟩
      simp only [List.forall_mem_cons] at hv
      have k {i u} (hi : i + 6 ≤ g.size) (h : Res (word x.1.mem g.w) i u) : Res (word s.mem g.w) i u := by rwa [Res, same i hi]
      exact ⟨k (by omega) hv.1, (k (by omega) hv.2.1).of (by rw [Nat.sub_zero, hy, zero_mul, sub_zero]; rfl), k (by omega) hv.2.2.1, k (by omega) hv.2.2.2.1⟩
  have w1 : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 < g.1.n - 1 ∧ I a.turn A64.xLoc g.2 g.2 g.1 x s) fun g => I a.turn A64.xLoc (g.2 + 1) (g.2 + 1) g.1 :=
    ((keep (turn (fun g : Shown × ℕ => g.1) (·.2)) fun g _ => g.2 + 1 < g.1.n).mono (fun _ _ _ h => ⟨Nat.lt_sub_iff_add_lt.1 h.1, Nat.lt_of_lt_of_le h.1 (Nat.sub_le ..), h.2⟩) fun _ _ _ h => h).trans again
  have w2 := Walk.loop (I := fun t => I a.turn A64.xLoc t t) (fun g => g.n - 1) w1
  have w3 := (turn (fun g => g) fun g => g.n - 1).mono (P' := fun g => I a.turn A64.xLoc (g.n - 1) (g.n - 1) g) (fun g x _ h => ⟨Nat.sub_lt (steps_task h.called).2.2.1.1 Nat.one_pos, h⟩) fun _ _ _ h => h
  refine ((start.trans w2).trans w3).trans ((back (unit := "stepsWords") (entry := a.entry) (c := Loc.v 0 0) hl inlines h2).mono (fun g x s T => ?_) fun _ _ _ h => h)
  have r := steps_task T.called; have := sz T.called; have := r.2.2.1.1; have q := (List.cons.inj T.regs).1; have v := T.vals
  rw [show g.n - (g.n - 1) = 1 by omega] at q; rw [show g.n - 1 + 1 = g.n by omega] at v
  exact ⟨T.called, r.2.1, T.mid, T.rip, q, r.2.2.2.2.2.2 _ v, fun y hy i hi => by have := (r.2.2.2.2.1 i).1 (r.2.2.2.2.2.1 y hy i hi); omega⟩

end NistP.GoSmall.Asm.Arm.Six

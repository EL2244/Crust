import NistP.GoSmall.Asm.Space
import NistP.GoSmall.Check.Strips
/-! # What the checks of Check/Strips.lean give -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

set_option maxHeartbeats 4000000

structure Span where
  (d a b n period pace : Nat)

def Stands (env : Env) (β : Nat → W) (x : List W) (s : State) : Place × Val → Prop
  | (.reg l, v) => v.Is env β x [] (s.reg l)
  | (.cell b k, v) => v.Is env β x [] (word s.mem (β b) k)

theorem same_reg {env p β} {c : Contract} {x y s s' e} (h : c.Post env p β x y s s') (k : same c e = true) (cl : ∀ j, e.2 ≠ .out j) (na : e.2 ≠ .any)
    (b : e.2.Is env β x [] (s.reg e.1)) : s'.reg e.1 = s.reg e.1 := by
  rw [same, Bool.or_eq_true, List.contains_iff_mem] at k
  refine k.elim (free_reg h) fun m => ?_
  have := h.places _ m
  obtain ⟨l, v⟩ := e
  cases v <;> first | exact Eq.trans this b.symm | exact absurd rfl (cl _) | exact absurd rfl na

theorem post_reg {env p β} {c : Contract} {x y s s' l v} (h : c.Post env p β x y s s') (m : (Place.reg l, v) ∈ c.post) : v.Is env β x y (s'.reg l) := h.places _ m

theorem Room.Changed.refine {R : Room} {Q Q' m m'} (h : R.Changed Q m m') (k : ∀ i, Q i → Q' i ∨ Asm.word m' R.w i = Asm.word m R.w i) : R.Changed Q' m m' := fun a => by
  rcases h a with e | e | ⟨i, q, o, ho, e⟩
  exacts [.inl e, .inr (.inl e), (k i q).elim (fun c => .inr (.inr ⟨i, c, o, ho, e⟩)) fun c => .inl (by rw [e, plus, ← byte_word m' _ _ _ ho, ← byte_word m _ _ _ ho, c])]

theorem shl3 (i : Nat) : Op.eval .shl (BitVec.ofNat 64 i) 3 0 = BitVec.ofNat 64 (8 * i) := BitVec.eq_of_toNat_eq (by
  simp [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)

namespace Strip
variable (U : Strip) (g : Span)

def args : List Nat := if U.kind = 0 then [g.d, g.a, g.b, g.n, g.period, g.pace] else if U.kind = 1 then [g.d, g.a, g.b, g.n, U.flag] else [g.d, g.b, g.n, U.flag]
def off (t : Nat) : Nat := if g.period = 1 then 0 else U.width * t % g.period
def pos (t : Nat) : Nat → Nat ⊕ W := fun i => .inl ([g.d + U.width * t, g.a + U.width * t, g.b + U.off g t, U.spill.1].getD i 0)
def Spilt (i : Nat) : Prop := U.spill.1 ≤ i ∧ i < U.spill.1 + U.spill.2
def Written (n i : Nat) : Prop := (∃ k < U.planes, ∃ j < n, i = 1032 * k + (g.d + j)) ∨ U.Spilt i
def Near (i : Nat) : Prop := U.Spilt i ∨ ∃ k < U.planes, ∃ x ∈ [(g.d, g.n), (g.a, g.n), (g.b, min g.period g.n)], 1032 * k + x.1 ≤ i ∧ i < 1032 * k + x.1 + (x.2 + 4)
def elem (m : Mem) (w : W) (i : Nat) : List W := (List.range U.planes).map fun k => word m w (1032 * k + i)

structure Fits (R : Room) : Prop where
  room : g.d + g.n + 4 ≤ 1032 ∧ g.a + g.n + 4 ≤ 1032 ∧ g.b + min g.period g.n + 4 ≤ 1032 ∧ g.period ≤ 1032 ∧ 0 < g.period
  period : g.period = 1 ∨ g.period % U.width = 0 ∨ g.n ≤ g.period
  kind : U.kind ≠ 0 → g.period = if U.single then 1 else 1032
  onA : g.d ≤ g.a ∨ g.a + g.n ≤ g.d
  onB : g.n ≤ U.width ∨ g.d + g.n ≤ g.b ∨ g.b + min g.period g.n ≤ g.d ∨ g.n ≤ g.period ∧ g.d ≤ g.b
  wide : U.width = 8 → 0 < g.n ∧ g.n % 8 = 0
  size : U.spill.1 + U.spill.2 ≤ R.size ∧ 3 * 1032 ≤ R.size
  stack : R.below = 8 * U.below ∧ R.above = 8 * (U.count + 1)

/-- The first n elements are made. -/
structure Upto (R : Room) (m0 : Mem) (n : Nat) (m : Mem) : Prop where
  done : ∀ i < n, U.elem m R.w (g.d + i) = (total U.lane).fn 0 (U.elem m0 R.w (g.a + i) ++ U.elem m0 R.w (g.b + i % g.period))
  mem : R.Changed (U.Written g n) m0 m

structure At (env : Env) (R : Room) (bp mx : W) (m0 : Mem) (t pc : Nat) (s : State) : Prop where
  rip : s.rip = env.sym (.code pc)
  di : s.reg 7 = R.w + .ofNat 64 (8 * (g.d + U.width * t))
  dx : s.reg U.second = R.w + .ofNat 64 (8 * (g.b + U.off g t))
  cx : s.reg 1 = .ofNat 64 (g.n - U.width * t)
  si : U.kind ≠ 2 → s.reg 6 = R.w + .ofNat 64 (8 * (g.a + U.width * t))
  per : U.kind = 0 → s.reg 3 = .ofNat 64 (g.period - 1) ∧ s.reg 9 = R.w + .ofNat 64 (8 * g.b) ∧ s.reg 10 = R.w + .ofNat 64 (8 * (g.b + g.period)) ∧ s.reg 12 = .ofNat 64 g.pace
  r8 : U.spill.2 ≠ 0 → s.reg 8 = R.w + .ofNat 64 (8 * U.spill.1)
  sp : s.reg 4 = R.low + if U.frame then 8 else 0
  fixed : ∀ e ∈ U.fixed, s.reg e.1 = e.2
  bp : (if U.frame then word s.mem R.low 2 else s.reg 5) = bp
  mx : s.reg Loc.mxcsr = if U.guard then 0x1fbf else mx
  mem : U.Upto g R m0 (U.width * t) s.mem

variable {U g} {env : Env} {p : Program} {R : Room} {bp mx : W}

abbrev Goes (env : Env) (p : Program) (U : Strip) (g : Span) (R : Room) (u : Nat → Loc → W) (s : State) (T : List Event) (Q : State → Prop) : Prop :=
  ∃ k s', run env k u s = some (s', T) ∧ Q s' ∧ ∀ e ∈ T, R.Sees env p (U.Near g) (fun _ => False) e

theorem Goes.trans {u s T T' Q Q'} (h : Goes env p U g R u s T Q) (k : ∀ s u, Q s → Goes env p U g R u s T' Q') : Goes env p U g R u s (T ++ T') Q' := by
  obtain ⟨k1, s1, r1, q1, c1⟩ := h
  obtain ⟨k2, s2, r2, q2, c2⟩ := k s1 (fun i => u (i + k1)) q1
  exact ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r1 r2, q2, fun e he => (List.mem_append.1 he).elim (c1 e) (c2 e)⟩

structure Shape (U : Strip) : Prop where
  width : U.width = 4 ∨ U.width = 8
  kind : U.kind = 0 ∨ U.kind = 1 ∨ U.kind = 2
  second : U.second = 2 ∨ U.second = 6 ∧ U.kind = 2
  outs : U.lane.outs.length = U.planes
  plain : noAsserts U.lane = true
  spill : 1032 * U.planes ≤ U.spill.1
  keep : noApps U.keep = true ∧ (U.kept ≠ [] → U.single = true ∧ U.kind ≠ 0)
  settle : U.settle ≠ 0 → U.kind = 0 ∧ 4 ≤ U.spill.2

theorem shape (h : U.shapeOk = true) : Shape U := by
  simp only [shapeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ⟨e, k⟩, z⟩, f, f'⟩, -⟩, -⟩ := h
  exact ⟨a, by omega, c, d, e, f, ⟨k, fun n => by simpa [n] using z⟩, fun n => by simpa [n] using f'⟩

theorem sp_is {t x y} {w : W} : (U.sp p.data.length).Is env (R.bases env p (U.pos g t)) x y w ↔ w = R.low + if U.frame then 8 else 0 := by
  simp only [sp, Val.Is, Room.b_low]
theorem mx_is {β x y i} {w : W} (h : x.getD i 0 = mx) : (U.mxcsr i).Is env β x y w ↔ w = if U.guard then 0x1fbf else mx := by
  unfold mxcsr; split <;> simp only [Val.Is, h]
theorem written_lt (S : Shape U) (F : U.Fits g R) {n} (hn : n ≤ g.n + 4) (i) (h : U.Written g n i) : i < R.size := by
  have := F.size; have := F.room; have := S.spill
  rcases h with ⟨k, hk, j, hj, rfl⟩ | ⟨_, h⟩ <;> omega

theorem first_sound (hl : Loaded env p) (S : Shape U) (F : U.Fits g R) {m k} (ok : U.firstOk p m k = true) :
    ∃ T, ∀ s u, R.Ok env p s.mem → s.rip = env.sym (.code U.entry) → s.reg 4 = R.low + .ofNat 64 R.below → s.reg 5 = bp → s.reg Loc.mxcsr = mx → (U.guard → mx = .ofNat 64 m) →
      (List.range U.count).map (fun i => word s.mem R.low (U.below + 1 + i)) = R.w :: (U.args g).map (.ofNat 64) →
      Goes env p U g R u s T (U.At g env R bp mx s.mem 0 U.block) := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok (total U.lane)
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at q
  obtain ⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := q
  simp only [first, Unit.job] at a1 a2 a3 a4 a5
  obtain ⟨T, V⟩ := piece V a3
  let x : List W := [R.w, .ofNat 64 g.d, .ofNat 64 g.a, .ofNat 64 g.b, .ofNat 64 g.n, .ofNat 64 g.period, .ofNat 64 g.pace, bp, mx]
  refine ⟨T (R.bases env p (U.pos g 0)) (c.pub.map (x.getD · 0)), fun s u ok rip sp hb hm mk given => ?_⟩
  have st := F.stack
  have base : ∀ r ∈ c.regions, r.base = p.data.length := by rw [a2]; intro r hr; split at hr <;> simp at hr <;> rcases hr with rfl | rfl <;> rfl
  have pre : ∀ e ∈ c.pre, Stands env (R.bases env p (U.pos g 0)) x s e := by
    rw [a4]
    simp only [regs, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, Stands, Room.b_low]
    refine ⟨⟨by rw [← st.1]; exact sp.trans (by rw [Room.b_low]), hb, ?_, nofun⟩, ?_⟩
    · split; exacts [hm.trans (mk ‹_›), hm]
    · rcases S.kind with k | k | k <;>
        simp only [given, count, args, k, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true,
          Nat.reduceSub, if_true, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, Strip.given, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, Val.Is, Nat.zero_add, Nat.reduceAdd] at given ⊢ <;>
        simp [given, x]
  obtain ⟨n, s', r, P, E⟩ := V R (U.pos g 0) x s u ok (fun r hr => .inl ⟨base r hr, by
      rw [a2] at hr; cases fr : U.frame <;> simp [fr] at hr <;> rcases hr with rfl | rfl <;> simp [st, below, fr] <;> omega⟩)
    (fun r hr _ _ _ i _ _ b => by have := base r hr; omega) (a1 ▸ rip) (fun l v h => pre _ h) (fun b k v h => pre _ h) (noAsserts_pre q0 _ _)
  have none (b i) : ¬ Covers p.data.length (U.pos g 0) c.regions b i := fun ⟨r, hr, _, _, _, e, _⟩ => by have := base r hr; omega
  have out : ∀ e ∈ U.tracked.zipIdx, s'.reg e.1 = (U.firstRef.eval (total U.lane) x).getD e.2 0 := fun e he => sameFn_sound (Inlines.nil _) q5 x ▸ P.post.places _ (q3 e he)
  have node : [12, 13, 14, 15, 16, 17, 4, 6].map (U.firstRef.nodes (total U.lane).fn x) = [R.w + .ofNat 64 (8 * g.d), R.w + .ofNat 64 (8 * g.a), R.w + .ofNat 64 (8 * g.b),
      R.w + .ofNat 64 (8 * g.b) + .ofNat 64 (8 * g.period), .ofNat 64 g.period - 1, R.w + .ofNat 64 (8 * U.spill.1), .ofNat 64 g.n, .ofNat 64 g.pace] := by
    rw [← shl3 g.d, ← shl3 g.a, ← shl3 g.b, ← shl3 g.period]; rfl
  have one : BitVec.ofNat 64 g.period - 1 = .ofNat 64 (g.period - 1) := BitVec.eq_of_toNat_eq (by have := F.room; simp [BitVec.toNat_sub]; omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, plus, ← Nat.mul_add, one] at node
  have o0 : U.off g 0 = 0 := by simp [off]
  have regs : s'.reg 7 = R.w + .ofNat 64 (8 * g.d) ∧ s'.reg U.second = R.w + .ofNat 64 (8 * g.b) ∧ s'.reg 1 = .ofNat 64 g.n ∧ (U.kind ≠ 2 → s'.reg 6 = R.w + .ofNat 64 (8 * g.a)) ∧
      (U.kind = 0 → s'.reg 3 = .ofNat 64 (g.period - 1) ∧ s'.reg 9 = R.w + .ofNat 64 (8 * g.b) ∧ s'.reg 10 = R.w + .ofNat 64 (8 * (g.b + g.period)) ∧ s'.reg 12 = .ofNat 64 g.pace) ∧
      (U.spill.2 ≠ 0 → s'.reg 8 = R.w + .ofNat 64 (8 * U.spill.1)) := by
    have e : U.firstRef.outs = _ := rfl
    rw [Fn.eval, e] at out
    generalize U.firstRef.nodes (total U.lane).fn x = σ at out node
    rcases S.kind with k | k | k <;> by_cases z : U.spill.2 = 0 <;> simp [tracked, firstRef, k, z, Atom.eval, node] at out ⊢ <;> tauto
  refine ⟨n, s', r, ⟨by have := P.post.rip; rwa [a6] at this, regs.1, by rw [o0]; exact regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, regs.2.2.2.2.2, sp_is.1 (post_reg P.post (q4 (rsp, U.sp p.data.length) List.mem_cons_self)),
    fun e he => P.post.places _ (q4 (e.1, .c e.2) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩))), ?_, (mx_is rfl).1 (post_reg P.post q1), nofun, P.mem.mono fun i h => (none _ i h).elim⟩,
    fun e he => (E e he).mono (fun i h => (none _ i h).elim) fun ⟨_, r, hr, _, _, e, _⟩ => by have := base r hr; omega⟩
  cases fr : U.frame <;> simp only [fr, if_true, if_false, Bool.false_eq_true, List.contains_iff_mem] at q2 ⊢
  · exact (same_reg P.post q2 nofun nofun hb).trans hb
  · have := P.cell _ _ _ q2 ⟨⟨_, 8, 24, true⟩, by rw [a2]; simp [fr], rfl, by simp, by simp⟩
    rwa [Room.b_low] at this

/-- Block t is among those that are run. -/
def Run (U : Strip) (g : Span) (t : Nat) : Prop := t = 0 ∨ U.width * t < g.n

theorem spans (S : Shape U) (F : U.Fits g R) {t} (ht : Run U g t) : U.width * t ≤ g.n ∧ U.width * t + U.width ≤ g.n + 4 ∧ U.off g t + U.wide (g.period == 1) ≤ min g.period g.n + 4 ∧
    (∀ j < U.width, U.width * t + j < g.n → (U.width * t + j) % g.period = U.off g t + if g.period == 1 then 0 else j) ∧
    (U.width * (t + 1) < g.n → U.off g (t + 1) = if g.period ≠ 1 ∧ U.off g t + U.width < g.period then U.off g t + U.width else 0) ∧ U.off g t < g.period := by
  have rm := F.room; have wd := F.wide
  have a : U.width * t ≤ g.n ∧ U.width * t + U.width ≤ g.n + 4 := by unfold Run at ht; rcases S.width with e | e <;> rw [e] at ht wd ⊢ <;> omega
  refine ⟨a.1, a.2, ?_⟩
  by_cases one : g.period = 1
  · simp [off, wide, one, Nat.mod_one]
  simp only [off, wide, one, if_false, beq_iff_eq, ne_eq, not_false_eq_true, true_and, Nat.mul_succ]
  have lt := Nat.mod_lt (U.width * t) rm.2.2.2.2
  have le := Nat.mod_le (U.width * t) g.period
  have add (j) : (U.width * t + j) % g.period = (U.width * t % g.period + j) % g.period := (Nat.mod_add_mod ..).symm
  rcases F.period with e | e | e
  · exact absurd e one
  · have m : U.width * t % g.period % U.width = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero e), Nat.mul_mod_right]
    generalize U.width * t % g.period = o at *
    have top : o + U.width ≤ g.period := by rcases S.width with w | w <;> rw [w] at e m ⊢ <;> omega
    refine ⟨by omega, fun j hj _ => by rw [add, Nat.mod_eq_of_lt (by omega)], fun _ => ?_, lt⟩
    rw [add]; split
    exacts [Nat.mod_eq_of_lt ‹_›, by rw [show o + U.width = g.period by omega, Nat.mod_self]]
  · have o : U.width * t % g.period = U.width * t := Nat.mod_eq_of_lt (by rcases ht with rfl | ht <;> omega)
    rw [o]
    exact ⟨by omega, fun j _ h => Nat.mod_eq_of_lt (by omega), fun h => by rw [if_pos (by omega), Nat.mod_eq_of_lt (by omega)], by omega⟩

theorem mem_rows {b n w r} (h : r ∈ U.rows b n w) : ∃ k < U.planes, r = ⟨b, 8 * (1032 * k), 8 * (1032 * k + n), w⟩ := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h; exact ⟨k, List.mem_range.1 hk, rfl⟩
theorem mem_results {i} (h : i < U.width * U.planes) : (Place.reg (Loc.v (U.res.getD (i / U.width) 0) (i % U.width)), i) ∈ U.results.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]; simp [results, h]
theorem of_results {e} (h : e ∈ U.results.zipIdx) : e.2 < U.width * U.planes ∧ e.1 = .reg (Loc.v (U.res.getD (e.2 / U.width) 0) (e.2 % U.width)) := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  have lt := (List.getElem?_eq_some_iff.1 h).1
  simp only [results, List.length_map, List.length_range] at lt
  simp only [results, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.some.injEq] at h
  exact ⟨lt, h.symm⟩
theorem split {w k j L : Nat} (hk : k < L) (hj : j < w) : (w * k + j) / w = k ∧ (w * k + j) % w = j ∧ w * k + j < w * L := by
  have := Nat.mul_le_mul_left w hk
  rw [Nat.mul_succ] at this
  exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj], by omega⟩

theorem one_eval {single j} (hj : j < U.width) (F : Calls) (x : List W) {k} (hk : k < U.planes) : ((U.one single j).eval F x).getD k 0 =
    (F.fn 0 ((List.range U.planes).map (fun k => x.getD (4 + (U.width * k + j)) 0) ++
      (List.range U.planes).map fun k => x.getD (4 + U.width * U.planes + if single then k else U.width * k + j) 0)).getD k 0 := by
  have lt (k) (hk : k < U.planes) : 4 + U.width * k + j < U.ins ∧ (4 + U.width * U.planes + if single then k else U.width * k + j) < U.ins := by
    have := (split hk hj).2.2; have := Nat.le_mul_of_pos_left U.planes (show 0 < U.width by omega)
    rw [ins, Nat.mul_assoc]; split <;> omega
  have sat := (U.one single j).nodes_sat F x (by simpa [one, wfBody, Stmt.atoms, Atom.lt, forall_and] using ⟨fun k hk => (lt k hk).1, fun k hk => (lt k hk).2⟩)
  have inp := (U.one single j).nodes_in F x
  simp only [Fn.eval]
  generalize (U.one single j).nodes F.fn x = σ at sat inp
  simp only [one, Sat, Stmt.Sat, List.map_append, List.map_map, Function.comp_def, Atom.eval] at sat inp ⊢
  rw [getD_range_map _ _ _ _ hk, sat.1 k hk]
  congr 3 <;> refine List.map_congr_left fun k hk => ?_
  exacts [(inp _ (lt k (List.mem_range.1 hk)).1).trans (by rw [Nat.add_assoc]), inp _ (lt k (List.mem_range.1 hk)).2]

def fence (a b : W) : Bool := ((a.ext 0 32) &&& (b.ext 0 32)).ext 0 32 == 0

theorem bodyRef_eval {single} (F : Calls) (x : List W) (h : U.kind = 0 → single = (x.getD 1 0 == 0)) : ∀ v ∈ (U.bodyRef single (fence (x.getD 3 0) (x.getD 2 0))).eval F x, v ≠ 0 := by
  generalize e : fence (x.getD 3 0) (x.getD 2 0) = z
  have sat := (U.bodyRef single z).nodes_sat F x (by simp [bodyRef, wfBody, Stmt.atoms, Atom.lt, Stmt.width]; unfold ins; omega)
  have inp := (U.bodyRef single z).nodes_in F x
  simp only [Fn.eval]
  generalize (U.bodyRef single z).nodes F.fn x = σ at sat inp
  simp only [bodyRef, Sat, Stmt.Sat, Stmt.width, Atom.eval, Op.eval, Nat.add_assoc, Nat.reduceAdd] at sat inp ⊢
  have n : 4 ≤ U.ins := by unfold ins; omega
  rw [← inp 1 (by omega)] at h
  rw [← inp 2 (by omega), ← inp 3 (by omega)] at e
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := sat
  split
  · have := h ‹_›
    rw [fence, ← s1, ← s2, ← s3, ← s4] at e
    subst this e
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, Atom.eval]
    refine ⟨?_, ?_, nofun⟩ <;> split <;> simp_all [W.ofBool]
  · nofun

theorem noApps_eval {f : Fn} (h : noApps f = true) (F G : Calls) (x : List W) : f.eval F x = f.eval G x := by
  have : Stmt.exec F.fn = fun v s => match s with | .app .. => Stmt.exec F.fn v s | _ => Stmt.exec G.fn v s := by funext v s; cases s <;> rfl
  simp only [Fn.eval, Fn.nodes]
  rw [List.foldl_ext (Stmt.exec F.fn) (Stmt.exec G.fn) _ fun v s hs => ?_]
  have := List.all_eq_true.1 h s hs
  cases s <;> first | rfl | cases this

def calls (U : Strip) (f : Fn) : Calls := ⟨fun i => (if i = 2 then f else if i = 1 then U.keep else U.lane).eval (total U.lane), fun _ _ => True⟩
theorem inlines (S : Shape U) {f : Fn} (h : noApps f = true) : Inlines (U.calls f) (U.table f) := fun i g e y => by
  simp only [table, Trie.get_set] at e
  split_ifs at e <;> first | (cases e; subst_vars; first | exact noApps_eval h _ _ y | exact noApps_eval S.keep.1 _ _ y | exact noAsserts_eval S.plain _ _ y) | simp at e

theorem bs_eval (w0 : 0 < U.width) {σ : Nat → W} {x : List W} (inp : ∀ i < U.ins, σ i = x.getD i 0) : U.bs.map (·.eval σ) = (List.range U.planes).map fun k => x.getD (4 + U.width * U.planes + k) 0 := by
  rw [bs, List.map_map]
  exact List.map_congr_left fun k hk => inp _ (by have := List.mem_range.1 hk; have := Nat.le_mul_of_pos_left U.planes w0; rw [ins, Nat.mul_assoc]; omega)
theorem bs_lt (w0 : 0 < U.width) {n} (h : U.ins ≤ n) : U.bs.all (·.lt n) = true := by
  have := Nat.le_mul_of_pos_left U.planes w0
  simp only [bs, List.all_map, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq]
  intro k hk; rw [ins, Nat.mul_assoc] at h; omega

theorem keeps_eval (w0 : 0 < U.width) (F : Calls) (x : List W) {i} (hi : i < U.kept.length) :
    (U.keeps.eval F x).getD i 0 = (F.fn 1 ((List.range U.planes).map fun k => x.getD (4 + U.width * U.planes + k) 0)).getD i 0 := by
  have sat := U.keeps.nodes_sat F x (by simp only [keeps, wfBody, Stmt.atoms, bs_lt w0 le_rfl]; rfl)
  have inp := U.keeps.nodes_in F x
  simp only [Fn.eval]
  generalize U.keeps.nodes F.fn x = σ at sat inp
  simp only [keeps, Sat, Stmt.Sat, bs_eval w0 inp] at sat
  simp only [keeps, List.map_map, Function.comp_def, Atom.eval]
  rw [getD_range_map _ _ _ _ hi, sat.1 i hi]

theorem after_eval (w0 : 0 < U.width) {f : Fn} (n : f.nIn = U.ins) (x : List W) {k} (hk : k < U.planes) (h : ∀ i < U.kept.length, x.getD (4 + 2 * U.width * U.planes + i) 0 =
    (U.keep.eval (total U.lane) ((List.range U.planes).map fun k => x.getD (4 + U.width * U.planes + k) 0)).getD i 0) :
    (U.after.eval (U.calls f) x).getD k 0 = (f.eval (total U.lane) x).getD k 0 := by
  have sat := U.after.nodes_sat (U.calls f) x (by simp only [after, wfBody, Stmt.atoms, bs_lt w0 le_rfl]; simp [Atom.lt, Stmt.width]; intro i hi; exact decide_eq_true <| hi.trans_le (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  have inp := U.after.nodes_in (U.calls f) x
  rw [Fn.eval]
  generalize U.after.nodes (U.calls f).fn x = σ at sat inp
  simp only [after, Sat, Stmt.Sat, bs_eval w0 inp] at sat
  simp only [after, Stmt.width, List.map_map, List.map_append, Function.comp_def, Atom.eval] at sat inp ⊢
  rw [getD_range_map _ _ _ _ hk, sat.2.1 k hk]
  simp only [calls, if_true]
  refine congrArg (fun l : List W => l.getD k 0) ?_
  have (y z : List W) (e : (List.range U.ins).map (y.getD · 0) = (List.range U.ins).map (z.getD · 0)) : f.eval (total U.lane) y = f.eval (total U.lane) z := by simp only [Fn.eval, Fn.nodes, n, e]
  refine this _ _ (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  by_cases c : i < 4 + 2 * U.width * U.planes
  · rw [← inp i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, c]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have hj : j < U.kept.length := by unfold ins at hi; omega
    rw [h j hj]
    exact .trans (by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hj]) (sat.1 j hj)

/-- The kept words are made. -/
def Kept (U : Strip) (g : Span) (R : Room) (m0 m : Mem) : Prop :=
  ∀ e ∈ U.kept.zipIdx, e.1 < U.spill.2 ∧ word m R.w (U.spill.1 + e.1) = (U.keep.eval (total U.lane) (U.elem m0 R.w g.b)).getD e.2 0

/-- Lane j of the result registers holds element width·t + j. -/
def Ready (U : Strip) (g : Span) (R : Room) (m0 : Mem) (t : Nat) (s : State) : Prop :=
  ∀ k < U.planes, ∀ j < U.width, U.width * t + j < g.n → s.reg (Loc.v (U.res.getD k 0) j) =
    ((total U.lane).fn 0 (U.elem m0 R.w (g.a + (U.width * t + j)) ++ U.elem m0 R.w (g.b + (U.width * t + j) % g.period))).getD k 0

theorem body_sound (hl : Loaded env p) (S : Shape U) (F : U.Fits g R) {t} (ht : Run U g t) {late v k} (ok : U.bodyOk p late v k = true) (first : late = false → t = 0 ∨ U.kept = []) (one : late = true → g.period = 1) (v1 : v.1 = (g.period == 1))
    (v2 : U.kind = 0 → v.2 = fence (.ofNat 64 (g.n - U.width * t)) (.ofNat 64 g.pace)) :
    ∃ T, ∀ m0 s u, R.Ok env p m0 → U.At g env R bp mx m0 t (if late then U.again else U.block) s → (late = true → Kept U g R m0 s.mem) →
      Goes env p U g R u s T fun s' => (U.At g env R bp mx m0 t U.store s' ∧ Ready U g R m0 t s') ∧ Kept U g R m0 s'.mem := by
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok (total U.lane)
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range, Bool.or_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, ⟨q7, q8⟩, q9⟩ := q
  simp only [body, Unit.job, v1] at a1 a2 a3 a4 a5
  obtain ⟨T, V⟩ := piece V a3
  refine ⟨T (R.bases env p (U.pos g t)) [.ofNat 64 (g.period - 1), .ofNat 64 g.pace, 
    .ofNat 64 (g.n - U.width * t)], fun m0 s u ok0 I K => ?_⟩
  obtain ⟨b1, b2, b3, b4, -, -⟩ := spans S F ht
  have st := F.stack; have rm := F.room; have sz := F.size; have sl := S.spill
  have lt := written_lt S F (n := U.width * t) (by omega)
  have ok := I.mem.mem.ok ok0 lt
  generalize hw : U.wide (g.period == 1) = wide at *
  have w0 : 0 < wide ∧ 0 < U.width := by rw [← hw, Strip.wide]; have := S.width; split <;> omega
  have pa : R.bases env p (U.pos g t) (p.data.length + 2) = R.w + .ofNat 64 (8 * (g.a + U.width * t)) := Room.b_space (i := 1) rfl
  have pb : R.bases env p (U.pos g t) (p.data.length + 3) = R.w + .ofNat 64 (8 * (g.b + U.off g t)) := Room.b_space (i := 2) rfl
  have ps : R.bases env p (U.pos g t) (p.data.length + 4) = R.w + .ofNat 64 (8 * U.spill.1) := Room.b_space (i := 3) rfl
  let y := (List.range (2 * U.width * U.planes + U.kept.length)).map fun i => if i < U.width * U.planes then word s.mem R.w (g.a + U.width * t + (1032 * (i / U.width) + i % U.width))
    else if 2 * U.width * U.planes ≤ i then word s.mem R.w (U.spill.1 + U.kept.getD (i - 2 * U.width * U.planes) 0) else word (if late then m0 else s.mem) R.w (g.b + U.off g t + (1032 * ((i - U.width * U.planes) / wide) + (i - U.width * U.planes) % wide))
  let x : List W := mx :: .ofNat 64 (g.period - 1) :: .ofNat 64 g.pace :: .ofNat 64 (g.n - U.width * t) :: y
  have xa (i) (h : i < U.width * U.planes) : x.getD (4 + i) 0 = word s.mem R.w (g.a + U.width * t + (1032 * (i / U.width) + i % U.width)) := by
    rw [Nat.add_comm]; show y.getD i 0 = _
    rw [getD_range_map _ _ _ _ (by rw [Nat.mul_assoc]; omega), if_pos h]
  have xb (i) (h : i < wide * U.planes) : x.getD (4 + U.width * U.planes + i) 0 = word (if late then m0 else s.mem) R.w (g.b + U.off g t + (1032 * (i / wide) + i % wide)) := by
    have : wide * U.planes ≤ U.width * U.planes := Nat.mul_le_mul_right _ (by rw [← hw, Strip.wide]; split <;> omega)
    rw [Nat.add_assoc, Nat.add_comm]; show y.getD _ 0 = _
    rw [getD_range_map _ _ _ _ (by rw [Nat.mul_assoc]; omega), if_neg (by omega), if_neg (by rw [Nat.mul_assoc]; omega), Nat.add_sub_cancel_left]
  have xk (e) (h : e ∈ U.kept.zipIdx) : x.getD (4 + 2 * U.width * U.planes + e.2) 0 = word s.mem R.w (U.spill.1 + e.1) := by
    have h := List.mem_zipIdx_iff_getElem?.1 h
    rw [Nat.add_assoc, Nat.add_comm]; show y.getD _ 0 = _
    rw [getD_range_map _ _ _ _ (by have := (List.getElem?_eq_some_iff.1 h).1; omega), if_neg (by rw [Nat.mul_assoc]; omega), if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, h]; rfl
  have regions : ∀ r ∈ c.regions, U.frame = true ∧ r = ⟨p.data.length, 0, 8, true⟩ ∨ (∃ k < U.planes, r = ⟨p.data.length + 2, 8 * (1032 * k), 8 * (1032 * k + U.width), false⟩) ∨
      (∃ k < U.planes, r = ⟨p.data.length + 3, 8 * (1032 * k), 8 * (1032 * k + wide), false⟩) ∨ U.spill.2 ≠ 0 ∧ r = ⟨p.data.length + 4, 0, 8 * U.spill.2, true⟩ := by
    rw [a2]; intro r hr
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_ite_nil_left, List.mem_singleton] at hr
    rcases hr with ((h | h) | h) | h
    exacts [.inl h, .inr (.inl (mem_rows h.2)), .inr (.inr (.inl (mem_rows h.2))), .inr (.inr (.inr h))]
  have held : ∀ e ∈ U.held p.data.length, e.2.Is env (R.bases env p (U.pos g t)) x [] (s.reg e.1) ∧ (∀ j, e.2 ≠ .out j) ∧ e.2 ≠ .any := by
    intro e he
    simp only [Strip.held, consts, List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_ite_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((((rfl | rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl | rfl | rfl⟩) | ⟨k, rfl⟩) | ⟨e, he, rfl⟩
    exacts [⟨(mx_is rfl).2 I.mx, by unfold mxcsr; split <;> simp⟩, ⟨sp_is.2 I.sp, by simp [sp]⟩, ⟨by simp [Val.Is, pb, I.dx], by simp⟩, ⟨by simp [Val.Is, pa, I.si k], by simp⟩,
      ⟨(I.per k).1, by simp⟩, ⟨(I.per k).2.2.2, by simp⟩, ⟨I.cx, by simp⟩, ⟨by simp [Val.Is, ps, I.r8 k], by simp⟩, ⟨I.fixed e he, by simp⟩]
  have pre : ∀ e ∈ c.pre, Stands env (R.bases env p (U.pos g t)) x s e := by
    rw [a4]
    simp only [regs, cells, List.forall_mem_append, List.forall_mem_map, Stands]
    refine ⟨⟨fun e he => (held e he).1, fun e he => ?_⟩, fun e he => ?_⟩; swap
    · cases late <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he <;> simp only [Val.Is, pb, ps, word_plus]
      exacts [(xb i (List.mem_range.1 hi)).symm, (xk i hi).symm]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_left.1 he).2
    simp only [Stands, Val.Is, pa, word_plus]; exact (xa i (List.mem_range.1 hi)).symm
  obtain ⟨n, s', r, P, E⟩ := V R (U.pos g t) x s u ok (fun r hr => by
      rcases regions r hr with ⟨fr, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨z, rfl⟩
      · exact .inl ⟨rfl, .inl (by simp [st, below, fr])⟩
      · exact .inr ⟨1, rfl, .inl ⟨_, rfl, by dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]; omega⟩⟩
      · exact .inr ⟨2, rfl, .inl ⟨_, rfl, by dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]; omega⟩⟩
      · exact .inr ⟨3, rfl, .inl ⟨_, rfl, by dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]; omega⟩⟩)
    (fun r hr w r' hr' i i' k b b' ne e => by
      rcases regions r hr with ⟨-, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> first | cases w | skip
      · dsimp only at b; omega
      obtain rfl : i = 3 := by dsimp only at b; omega
      cases e
      rcases regions r' hr' with ⟨-, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at b'
      · omega
      · obtain rfl : i' = 1 := by omega
        simp only [pos, List.getD_cons_succ, List.getD_cons_zero]; omega
      · obtain rfl : i' = 2 := by omega
        simp only [pos, List.getD_cons_succ, List.getD_cons_zero]; omega
      · omega) (a1 ▸ I.rip) (fun l v h => pre _ h) (fun b k v h => pre _ h) (conds_pre q0 _ _ (by
      rw [sameFn_sound (Inlines.nil _) q5 x]
      by_cases k : U.kind = 0
      · rw [v2 k]
        refine bodyRef_eval _ x fun _ => v1.trans (Bool.eq_iff_iff.2 ?_)
        simp only [beq_iff_eq, x, List.getD_cons_succ, List.getD_cons_zero, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
        simp; omega
      · simp [Fn.eval, bodyRef, k]))
  have cov (b i) (h : Covers p.data.length (U.pos g t) c.regions b i) : U.Spilt i ∨ b = false ∧ U.Near g i := by
    obtain ⟨r, hr, w, j, k, e, ek, l1, l2⟩ := h
    rcases regions r hr with ⟨-, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at e l1 l2 w
    · omega
    · obtain rfl : j = 1 := by omega
      cases ek; simp only [List.getD_cons_succ, List.getD_cons_zero] at l1 l2
      exact .inr ⟨by simpa using w, .inr ⟨k, hk, _, .tail _ (.head _), by dsimp only; omega⟩⟩
    · obtain rfl : j = 2 := by omega
      cases ek; simp only [List.getD_cons_succ, List.getD_cons_zero] at l1 l2
      exact .inr ⟨by simpa using w, .inr ⟨k, hk, _, .tail _ (.tail _ (.head _)), by dsimp only; omega⟩⟩
    · obtain rfl : j = 3 := by omega
      cases ek; simp only [List.getD_cons_succ, List.getD_cons_zero] at l1 l2
      exact .inl ⟨by omega, by omega⟩
  have ch : R.Changed U.Spilt s.mem s'.mem := P.mem.mono fun i h => (cov _ i h).resolve_right (by simp)
  have keep (l v) (h : (l, v) ∈ U.held p.data.length) : s'.reg l = s.reg l := same_reg P.post (q1 _ h) (held _ h).2.1 (held _ h).2.2 (held _ h).1
  have fr (l) (h : l ∈ [7, 9, 10]) : s'.reg l = s.reg l := free_reg P.post ((q2 l (by simp at h ⊢; tauto)).resolve_right (by simp at h; rcases h with rfl | rfl | rfl <;> simp))
  have qa (l) : noApps (f.pick l) = true := q0
  have old (i k) (hk : k < U.planes) (hi : i < 1032) (out : i < g.d ∨ g.d + U.width * t ≤ i) : word s.mem R.w (1032 * k + i) = word m0 R.w (1032 * k + i) :=
    I.mem.mem.word ok0 lt (by omega) fun c => c.elim (fun ⟨_, _, _, _, e⟩ => by omega) fun c => by have := c.1; omega
  have only (o : g.period = 1) (z : late = true ∨ t = 0) : ((List.range U.planes).map fun k => x.getD (4 + U.width * U.planes + k) 0) = U.elem m0 R.w g.b :=
    List.map_congr_left fun k hk => by
      have hk := List.mem_range.1 hk
      simp only [o, Strip.wide, beq_self_eq_true, if_true] at hw; subst hw
      rw [xb k (by omega), off, if_pos o, Nat.div_one, Nat.mod_one, show g.b + 0 + (1032 * k + 0) = 1032 * k + g.b by omega]
      split; · rfl
      exact old _ k hk (by omega) (by have := z.resolve_left ‹_›; subst this; omega)
  rw [a5] at r E
  refine ⟨n, s', r, ⟨⟨⟨by have := P.post.rip; rwa [a6] at this, (fr 7 (by simp)).trans I.di, (keep U.second (.ptr (p.data.length + 3) 0) (by simp [Strip.held])).trans I.dx, .trans ?_ I.cx,
    fun k => (keep 6 (.ptr (p.data.length + 2) 0) (by simp [Strip.held, k])).trans (I.si k), fun k => ?_, fun k => (keep 8 (.ptr (p.data.length + 4) 0) (by simp [Strip.held, k])).trans (I.r8 k),
    (keep 4 (U.sp p.data.length) (by simp [Strip.held, rsp])).trans I.sp, fun e he => (keep e.1 (.c e.2) (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))).trans (I.fixed e he), .trans ?_ I.bp,
    (keep _ (U.mxcsr 0) (by simp [Strip.held])).trans I.mx, fun i hi => .trans ?_ (I.mem.done i hi), I.mem.mem.trans (ch.mono fun _ => .inr)⟩, fun k hk j hj h => ?_⟩, fun e he => ⟨of_decide_eq_true (q8 e he).1, ?_⟩⟩,
    fun e he => (E e he).mono (fun i h => (cov _ i h).elim .inl (·.2)) fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e⟩
  · exact (q2 1 (by simp)).elim (free_reg P.post) fun k => keep 1 (.inp 3) (by simp [Strip.held, k.1])
  · rw [keep 3 (.inp 1) (by simp [Strip.held, k]), keep 12 (.inp 2) (by simp [Strip.held, k]), fr 9 (by simp), fr 10 (by simp)]; exact I.per k
  · cases z : U.frame <;> simp only [z, if_true, if_false, Bool.false_eq_true, false_or] at q3 ⊢
    · exact free_reg P.post q3
    · refine P.stack 2 (by simp [st, below, z]) fun r hr b _ => ?_
      rcases regions r hr with ⟨-, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at b ⊢ <;> omega
  · exact List.map_congr_left fun k hk => have := List.mem_range.1 hk; ch.word ok (fun i h => lt i (.inr h)) (by omega) fun h => by have := h.1; omega
  · have sp := split hk hj
    have := P.post.places _ (q4 _ (mem_results sp.2.2))
    simp only [Place.Is, Val.Is, sp.1, sp.2.1] at this
    have e := congrArg (·.getD k 0) (sameFn_sound (inlines S (qa _)) (q6 j hj) x)
    have e' : ((if late then U.after else f.pick ((List.range U.planes).map (U.width * · + j))).eval (U.calls (f.pick ((List.range U.planes).map (U.width * · + j)))) x).getD k 0 =
        ((f.pick ((List.range U.planes).map (U.width * · + j))).eval (total U.lane) x).getD k 0 := by
      cases late
      · exact congrArg (·.getD k 0) (noApps_eval (qa _) _ _ x)
      · refine after_eval (f := f.pick _) w0.2 q7 x hk fun i hi => ?_
        have m : (U.kept[i], i) ∈ U.kept.zipIdx := List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)
        rw [xk _ m, (K rfl _ m).2, only (one rfl) (.inl rfl)]
    simp only [e'] at e
    simp only [pick_eval, List.map_map, getD_range_map _ _ _ _ hk, Function.comp, one_eval hj _ _ hk, v1] at e
    rw [this, e]
    show (U.lane.eval (total U.lane) _).getD k 0 = _
    rw [noAsserts_eval S.plain _ ⟨fun _ _ => [], fun _ _ => True⟩]
    have onA := F.onA; have onB := F.onB; have ix := b4 j hj h
    have := Nat.mod_lt (U.width * t + j) rm.2.2.2.2; have := Nat.mod_le (U.width * t + j) g.period
    congr 3 <;> refine List.map_congr_left fun k hk => ?_ <;> have hk := List.mem_range.1 hk <;> have sp := split hk hj
    · rw [xa _ sp.2.2, sp.1, sp.2.1, ← old _ k hk (by omega) (by omega)]; congr 1; omega
    · cases late; swap
      · simp only [one rfl, beq_self_eq_true, if_true, Nat.mod_one, Nat.add_zero]
        simpa [elem, hk] using congrArg (·.getD k 0) (only (one rfl) (.inl rfl))
      have far : g.b + (U.width * t + j) % g.period < g.d ∨ g.d + U.width * t ≤ g.b + (U.width * t + j) % g.period := by
        rcases ht with rfl | ht; · omega
        rcases onB with c | c | c | c
        · have : t = 0 := by by_contra z; have := Nat.le_mul_of_pos_right U.width (Nat.pos_of_ne_zero z); omega
          subst this; omega
        · omega
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [← old _ k hk (by omega) far, ix]
      by_cases o : g.period = 1 <;> simp only [o, Strip.wide, beq_self_eq_true, beq_iff_eq, if_true, if_false] at hw ⊢ <;> subst hw
      · rw [xb k (by omega)]; congr 1; omega
      · rw [xb _ sp.2.2, sp.1, sp.2.1]; congr 1; omega
  · have lt' := of_decide_eq_true (q8 e he).1
    have := P.cell _ _ _ (q8 e he).2.1 ⟨⟨_, 0, 8 * U.spill.2, true⟩, by rw [a2]; exact List.mem_append_right _ (by rw [if_neg (by omega)]; exact .head _), rfl, by simp, by dsimp only; omega⟩
    rw [ps, word_plus] at this
    cases late
    · have ne : U.kept ≠ [] := by rintro z; simp [z] at he
      have i := List.mem_zipIdx_iff_getElem?.1 he
      have i := (List.getElem?_eq_some_iff.1 i).1
      have o : g.period = 1 := by have := F.kind (S.keep.2 ne).2; rwa [if_pos (S.keep.2 ne).1] at this
      have e' := congrArg (·.getD e.2 0) (sameFn_sound (inlines (f := default) S rfl) (q9.resolve_left (by simp [ne])) x)
      simp only [keeps_eval w0.2 _ _ i, only o (.inr ((first rfl).resolve_right ne)), noApps_eval (qa _) _ (total U.lane), pick_eval] at e'
      exact this.trans (.trans (by simp [i]) e')
    · have z := (q8 e he).2.2.resolve_left (by simp)
      have i := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)).1
      refine this.trans (.trans ?_ ((f.nodes_in (total U.lane) x _ (by rw [q7, ins]; omega)).trans ((xk e he).trans (K rfl e he).2)))
      simp [Fn.eval, List.getD_eq_getElem?_getD, z, Atom.eval]

theorem lastRef_eval (F : Calls) (x : List W) : U.lastRef.eval F x =
    let dx := x.getD 2 0 + .ofNat 64 (if U.kind ≠ 0 ∧ U.single then 0 else 8 * U.width)
    [if U.kind = 0 then (if dx.toNat < (x.getD 4 0).toNat then dx else x.getD 3 0) else dx] ++ if U.kind = 2 then [] else [x.getD 1 0 + .ofNat 64 (8 * U.width)] := by
  have sat := U.lastRef.nodes_sat F x rfl
  have inp := U.lastRef.nodes_in F x
  simp only [Fn.eval]
  generalize U.lastRef.nodes F.fn x = σ at sat inp
  rw [← inp 1 (show 1 < 6 by decide), ← inp 2 (show 2 < 6 by decide), ← inp 3 (show 3 < 6 by decide), ← inp 4 (show 4 < 6 by decide)]
  have key (a b c : W) : Op.eval .mux (Op.eval (.borrow 64) a b 0) a c = if a.toNat < b.toNat then a else c := by
    simp only [Op.eval, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]; by_cases h : a.toNat < b.toNat <;> simp [h, W.ofBool]
  simp only [lastRef, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at sat ⊢
  obtain ⟨s0, s1, s2, s3, -⟩ := sat
  rw [s2, key] at s3
  rw [show σ 2 + _ = σ 7 from s1.symm, show σ 1 + _ = σ 6 from s0.symm]
  split <;> split <;> simp [Atom.eval, s3]

/-- The call has returned with all elements made. -/
structure Left (U : Strip) (g : Span) (R : Room) (bp mx : W) (m0 : Mem) (s : State) : Prop where
  rip : s.rip = word m0 R.low U.below
  sp : s.reg 4 = R.low + .ofNat 64 (8 * U.below + 8)
  bp : s.reg 5 = bp
  mx : s.reg Loc.mxcsr = if U.guard then 0x1fbf else mx
  upper : ∀ r l, r < 16 → 2 ≤ l → l < 8 → s.reg (Loc.v r l) = 0
  mem : U.Upto g R m0 g.n s.mem

theorem last_sound (hl : Loaded env p) (S : Shape U) (F : U.Fits g R) {t} (ht : Run U g t) {k} (fn : U.lastFnOk = true) (ok : U.lastOk p (min (g.n - U.width * t) (U.width + 1)) k = true) :
    ∃ T, ∀ m0 s u, R.Ok env p m0 → U.At g env R bp mx m0 t U.store s → Ready U g R m0 t s →
      Goes env p U g R u s T fun s' => (Kept U g R m0 s.mem → Kept U g R m0 s'.mem) ∧ if U.width * (t + 1) < g.n then U.At g env R bp mx m0 (t + 1) U.door s' else Left U g R bp mx m0 s' := by
  generalize hs : U.settles (min (g.n - U.width * t) (U.width + 1)) = se
  have ok : U.lastWith p (min (g.n - U.width * t) (U.width + 1)) k (se && topOf (.ofNat 64 g.pace)) = true := by
    simp only [lastOk, hs, Bool.and_eq_true, Bool.or_eq_true] at ok
    cases se; · exact ok.1
    cases topOf (.ofNat 64 g.pace); exacts [ok.1, ok.2.resolve_left (by simp)]
  obtain ⟨c, f, a1, a2, a3, a4, a5, a6, q, V⟩ := runs_sound hl rfl ok (total U.lane)
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := spans S F ht
  have st := F.stack; have rm := F.room; have sz := F.size; have sl := S.spill
  have more : min (g.n - U.width * t) (U.width + 1) ≤ U.width ↔ ¬ U.width * (t + 1) < g.n := by rw [Nat.mul_succ]; omega
  have sett (h : se = true) : ¬ U.width * (t + 1) < g.n ∧ U.kind = 0 ∧ 4 ≤ U.spill.2 := by
    rw [← hs, settles, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; exact ⟨more.1 h.1, S.settle h.2⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range, more, hs] at q
  obtain ⟨⟨q0, q1⟩, q⟩ := q
  simp only [last, Unit.job, more, hs] at a1 a2 a3 a4 a5 a6
  obtain ⟨T, V⟩ := piece V a3
  let z : List W := [.ofNat 64 (if se then g.pace else g.n - U.width * t), R.w + .ofNat 64 (8 * (g.a + U.width * t)), R.w + .ofNat 64 (8 * (g.b + U.off g t)), R.w + .ofNat 64 (8 * g.b), R.w + .ofNat 64 (8 * (g.b + g.period)), bp]
  refine ⟨T (R.bases env p (U.pos g t)) z, fun m0 s u ok0 I Y => ?_⟩
  have lt := written_lt S F (n := U.width * t) (by omega)
  have ok := I.mem.mem.ok ok0 lt
  have w0 : 0 < U.width := by have := S.width; omega
  have pd : R.bases env p (U.pos g t) (p.data.length + 1) = R.w + .ofNat 64 (8 * (g.d + U.width * t)) := Room.b_space (i := 0) rfl
  have ps : R.bases env p (U.pos g t) (p.data.length + 4) = R.w + .ofNat 64 (8 * U.spill.1) := Room.b_space (i := 3) rfl
  let y := (List.range (2 * (U.width * U.planes))).map fun i => if i < U.width * U.planes then s.reg (Loc.v (U.res.getD (i / U.width) 0) (i % U.width))
    else word s.mem R.w (g.d + U.width * t + (1032 * ((i - U.width * U.planes) / U.width) + (i - U.width * U.planes) % U.width))
  let x : List W := z ++ word s.mem R.low U.below :: y
  have xa (i) (h : i < U.width * U.planes) : x.getD (7 + i) 0 = s.reg (Loc.v (U.res.getD (i / U.width) 0) (i % U.width)) := by
    rw [Nat.add_comm]; show y.getD i 0 = _
    rw [getD_range_map _ _ _ _ (by omega), if_pos h]
  have xb (i) (h : i < U.width * U.planes) : x.getD (7 + U.width * U.planes + i) 0 = word s.mem R.w (g.d + U.width * t + (1032 * (i / U.width) + i % U.width)) := by
    rw [Nat.add_assoc, Nat.add_comm]; show y.getD _ 0 = _
    rw [getD_range_map _ _ _ _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have regions : ∀ r ∈ c.regions, U.frame = true ∧ r = ⟨p.data.length, 16, 24, false⟩ ∨ r = ⟨p.data.length, 8 * U.below, 8 * U.below + 8, false⟩ ∨
      (∃ k < U.planes, r = ⟨p.data.length + 1, 8 * (1032 * k), 8 * (1032 * k + U.width), true⟩) ∨ se = true ∧ r = ⟨p.data.length + 4, 0, 32, true⟩ := by
    rw [a2]; intro r hr
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h
    exacts [.inr (.inr (.inr h)), .inl h, .inr (.inl h), .inr (.inr (.inl (mem_rows h)))]
  have fix (e) (he : e ∈ (rsp, U.sp p.data.length) :: U.consts) : e.2.Is env (R.bases env p (U.pos g t)) x [] (s.reg e.1) ∧ (∀ j, e.2 ≠ .out j) ∧ e.2 ≠ .any := by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨sp_is.2 I.sp, by simp [sp]⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he; exact ⟨I.fixed d hd, by simp⟩
  have pre : ∀ e ∈ c.pre, Stands env (R.bases env p (U.pos g t)) x s e := by
    rw [a4]; intro e he
    simp only [regs, cells, moving, List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_ite_nil_left, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at he
    rcases he with ((⟨e, ⟨k, rfl | rfl⟩ | (((rfl | rfl | rfl) | (rfl | ⟨k, rfl⟩) | ⟨k, rfl | rfl⟩) | he), rfl⟩ | ⟨k, rfl⟩) | rfl | ⟨e, he, rfl⟩) | ⟨i, hi, rfl⟩
    · exact (I.per (sett k).2.1).2.2.2.trans (by simp [x, z, k])
    · simp [Stands, Val.Is, ps, I.r8 (by have := (sett k).2.2; omega)]
    · exact (fix _ List.mem_cons_self).1
    · simp [Stands, Val.Is, pd, I.di]
    · show Val.Is _ _ _ _ _ _
      split
      · exact I.cx.trans (congrArg _ (by rw [Nat.mul_succ] at *; omega))
      · rename_i h; exact I.cx.trans (by simp [x, z, show se = false from Bool.eq_false_iff.2 fun k => h (sett k).1])
    · exact I.dx
    · exact I.si k
    · exact (I.per k).2.1
    · exact (I.per k).2.2.1
    · exact (fix _ (List.mem_cons_of_mem _ he)).1
    · have := I.bp; rw [if_pos k] at this; simp only [Stands, Room.b_low]; exact this
    · simp only [Stands, Room.b_low]; rfl
    · rw [(of_results he).2]; exact (xa _ (of_results he).1).symm
    · simp only [Stands, Val.Is, pd, word_plus]; exact (xb i hi).symm
  simp only [lastFnOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range'_1] at fn
  have cnt (h : U.width * (t + 1) < g.n) := holdsAt_sound (fn.2 (g.n - U.width * t) (by rw [Nat.mul_succ] at h; omega)) fn.1.1.1 (by omega) (total U.lane) (x := x)
    (by simp [x, z, show se = false from Bool.eq_false_iff.2 fun k => (sett k).1 h])
  obtain ⟨n, s', r, P, E⟩ := V R (U.pos g t) x s u ok (fun r hr => by
      rcases regions r hr with ⟨fr, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | ⟨k, rfl⟩
      · exact .inl ⟨rfl, .inl (by simp [st, below, fr])⟩
      · exact .inl ⟨rfl, .inr ⟨rfl, by dsimp only; omega⟩⟩
      · exact .inr ⟨0, rfl, .inl ⟨_, rfl, by dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]; omega⟩⟩
      · exact .inr ⟨3, rfl, .inl ⟨_, rfl, by have := (sett k).2.2; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]; omega⟩⟩)
    (fun r hr w r' hr' i i' k b b' ne e => by
      rcases regions r hr with ⟨-, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> rcases regions r' hr' with ⟨-, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at b b' <;> try omega
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 3 := by omega
        cases e; simp only [pos, List.getD_cons_succ, List.getD_cons_zero]; omega
      · obtain ⟨rfl, rfl⟩ : i = 3 ∧ i' = 0 := by omega
        cases e; simp only [pos, List.getD_cons_succ, List.getD_cons_zero]; omega)
    (a1 ▸ I.rip) (fun l v h => pre _ h) (fun b k v h => pre _ h) (by
      split at q <;> simp only [Bool.and_eq_true, beq_iff_eq] at q
      · cases se; exacts [noAsserts_pre q.1.1 _ _, byTop_pre q.1.1 _ _ rfl]
      · exact q.1.1.1.1.1.1 ▸ (cnt (not_not.1 ‹_›)).1)
  have cov (b i) (h : Covers p.data.length (U.pos g t) c.regions b i) : (∃ k < U.planes, ∃ j < U.width, i = 1032 * k + (g.d + (U.width * t + j))) ∨ se = true ∧ U.Spilt i := by
    obtain ⟨r, hr, w, j, k, e, ek, l1, l2⟩ := h
    rcases regions r hr with ⟨-, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | ⟨h, rfl⟩ <;> dsimp only at e l1 l2 <;> try omega
    · obtain rfl : j = 0 := by omega
      cases ek; simp only [List.getD_cons_zero] at l1 l2
      exact .inl ⟨k, hk, i - (1032 * k + (g.d + U.width * t)), by omega, by omega⟩
    · obtain rfl : j = 3 := by omega
      cases ek; simp only [List.getD_cons_succ, List.getD_cons_zero] at l1 l2
      exact .inr ⟨h, by have := (sett h).2.2; unfold Spilt; omega⟩
  have cell (k) (hk : k < U.planes) (j) (hj : j < U.width) : word s'.mem R.w (1032 * k + (g.d + (U.width * t + j))) =
      if U.width * t + j < g.n then s.reg (Loc.v (U.res.getD k 0) j) else word s.mem R.w (1032 * k + (g.d + (U.width * t + j))) := by
    have sp := split hk hj
    have := P.cell _ _ _ (q1 _ sp.2.2) ⟨⟨_, 8 * (1032 * k), 8 * (1032 * k + U.width), true⟩, by
      rw [a2]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))), rfl, by rw [sp.1, sp.2.1]; dsimp only; omega⟩
    simp only [Val.Is, pd, word_plus, sp.1, sp.2.1] at this
    rw [show 1032 * k + (g.d + (U.width * t + j)) = g.d + U.width * t + (1032 * k + j) by omega, this]
    split
    · rw [if_pos (by omega), xa _ sp.2.2, sp.1, sp.2.1]
    · rw [if_neg (by omega), ← Nat.add_assoc, xb _ sp.2.2, sp.1, sp.2.1]
  have up (m) (h1 : m ≤ g.n) (h2 : m = g.n ∧ g.n ≤ U.width * t + U.width ∨ m = U.width * t + U.width) : U.Upto g R m0 m s'.mem := by
    have ch : R.Changed (fun i => (∃ k < U.planes, ∃ j, U.width * t + j < m ∧ i = 1032 * k + (g.d + (U.width * t + j))) ∨ U.Spilt i) s.mem s'.mem := P.mem.refine fun i h => by
      obtain ⟨k, hk, j, hj, rfl⟩ | h := cov _ i h
      swap; · exact .inl (.inr h.2)
      by_cases c : U.width * t + j < g.n
      exacts [.inl (.inl ⟨k, hk, j, by omega, rfl⟩), .inr (by rw [cell k hk j hj, if_neg c])]
    refine ⟨fun i hi => ?_, (I.mem.mem.mono fun i h => h.imp_left fun ⟨k, hk, j, hj, e⟩ => ⟨k, hk, j, by omega, e⟩).trans (ch.mono fun i h => h.imp_left fun ⟨k, hk, j, hj, e⟩ => ⟨k, hk, _, hj, e⟩)⟩
    by_cases c : i < U.width * t
    · exact .trans (List.map_congr_left fun k hk => have := List.mem_range.1 hk
        ch.word ok (fun _ h => by rcases h with ⟨_, _, _, _, e⟩ | ⟨_, _⟩ <;> omega) (by omega) fun h => by rcases h with ⟨_, _, _, _, e⟩ | ⟨_, _⟩ <;> omega) (I.mem.done i c)
    · obtain ⟨j, rfl⟩ : ∃ j, i = U.width * t + j := ⟨i - U.width * t, by omega⟩
      refine List.ext_getElem (by simp [elem, total, Fn.eval, S.outs]) fun k hk hk' => ?_
      have hk : k < U.planes := by simpa [elem] using hk
      have := Y k hk j (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD (l := Calls.fn _ _ _), List.getElem?_eq_getElem hk', Option.getD_some] at this
      simp only [elem, List.getElem_map, List.getElem_range]
      rw [cell k hk j (by omega), if_pos (by omega), this]; rfl
  have stack (i) (hi : 8 * i + 8 ≤ R.below) := P.stack i hi fun r hr b w => by
    rcases regions r hr with ⟨-, rfl⟩ | rfl | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> first | (dsimp only at b; omega) | cases w
  have rip := P.post.rip
  rw [a6] at rip
  rw [a5] at r E
  refine ⟨n, s', r, ⟨fun K e he => ⟨(K e he).1, .trans (P.mem.word ok (fun i h => by rcases cov _ i h with ⟨_, _, _, _, rfl⟩ | ⟨-, _, _⟩ <;> omega) (by have := (K e he).1; omega)
    fun h => by
      rcases cov _ _ h with ⟨_, _, _, _, e⟩ | ⟨h, -⟩; · omega
      exact (S.keep.2 (by rintro e; simp [e] at he)).2 (sett h).2.1) (K e he).2⟩, ?_⟩, fun e he => (E e he).mono (fun i h => ?_) fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e⟩
  · by_cases h : U.width * (t + 1) < g.n <;> simp only [h, not_true, not_false_eq_true, if_true, if_false, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne] at q rip ⊢
    · obtain ⟨⟨⟨⟨⟨⟨rfl, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := q
      have e := sameFn_sound (Inlines.nil (total U.lane)) fn.1.2 x
      rw [pick_eval, lastRef_eval] at e
      simp only [show x.getD 1 0 = z.getD 1 0 from rfl, show x.getD 2 0 = z.getD 2 0 from rfl, show x.getD 3 0 = z.getD 3 0 from rfl, show x.getD 4 0 = z.getD 4 0 from rfl] at e
      simp only [z, List.getD_cons_succ, List.getD_cons_zero, plus] at e
      have keep (e) (he) := same_reg P.post (q3 e he) (fix e he).2.1 (fix e he).2.2 (fix e he).1
      have o := b5 h
      rw [Nat.mul_succ] at h
      have out : s'.reg 1 = (U.lastFn.eval (total U.lane) x).getD 0 0 ∧ s'.reg U.second = (U.lastFn.eval (total U.lane) x).getD 1 0 ∧
          (U.kind ≠ 2 → s'.reg 6 = (U.lastFn.eval (total U.lane) x).getD 2 0) :=
        ⟨post_reg P.post (q7 (1, 0) (by simp)), post_reg P.post (q7 (U.second, 1) (by simp)), fun k => post_reg P.post (q7 (6, 2) (by simp [k]))⟩
      have nw := ok0.space
      refine ⟨rip, ?_, out.2.1.trans ?_, out.1.trans (((cnt (by rw [Nat.mul_succ]; exact h)).2 0 (by simp)).trans (show BitVec.ofNat 64 _ = _ by congr 1; rw [Nat.mul_succ]; omega)), fun k => (out.2.2 k).trans ?_, fun k => ?_,
        fun k => (free_reg P.post q4).trans (I.r8 k), (keep _ List.mem_cons_self).trans I.sp,
        fun e he => (keep (e.1, .c e.2) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩))).trans (I.fixed e he), .trans ?_ I.bp, (free_reg P.post q0).trans I.mx, up _ (by rw [Nat.mul_succ]; omega) (.inr (Nat.mul_succ ..))⟩
      · have := post_reg P.post q6
        simp only [Val.Is, pd, plus] at this
        rw [this, Nat.mul_succ]; congr 2; omega
      · have this := congrArg (·.headD 0) e
        simp only [apply_ite (List.map _), List.map_cons, apply_ite (fun l : List W => l.headD 0), List.cons_append, List.headD_cons, ite_self] at this
        rw [this, o]
        by_cases k : U.kind = 0
        · simp only [k, ne_eq, not_true, false_and, if_true, if_false]
          have := S.width
          rw [toNat_plus (by omega), toNat_plus (by omega)]
          by_cases one : g.period = 1
          · rw [if_neg (by omega), if_neg (by omega)]; rfl
          · split
            · rw [if_pos (by omega)]; congr 2; omega
            · rw [if_neg (by omega)]; rfl
        · have kd := F.kind k
          have : U.off g t ≤ U.width * t := by unfold off; split; exacts [Nat.zero_le _, Nat.mod_le ..]
          cases z : U.single <;> simp only [z, k, ne_eq, not_false_eq_true, true_and, if_true, if_false, Bool.false_eq_true] at kd ⊢
          · rw [if_pos (by omega)]; congr 2; omega
          · rw [if_neg (by omega)]; congr 2; omega
      · have := congrArg (·.getD 1 0) e
        simp only [k, if_false, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.map_cons] at this
        rw [this, Nat.mul_succ]; congr 2; omega
      · have q5 := q5.resolve_left (not_not.2 k)
        rw [free_reg P.post q5.1.1.1, free_reg P.post q5.1.1.2, same_reg P.post q5.1.2 nofun nofun (I.per k).2.1, same_reg P.post q5.2 nofun nofun (I.per k).2.2.1]; exact I.per k
      · cases z : U.frame <;> simp only [z, if_true, if_false, Bool.false_eq_true, false_or] at q2 ⊢
        exacts [free_reg P.post q2, stack 2 (by simp [st, below, z])]
    · obtain ⟨⟨-, q2⟩, q3⟩ := q
      rw [Nat.mul_succ] at h
      refine ⟨rip.trans (I.mem.mem.stack ok0 lt (by omega) (by omega)), by simpa [Val.Is, Room.b_low, rsp] using post_reg P.post (q3 _ List.mem_cons_self), ?_, (free_reg P.post q0).trans I.mx,
        fun r l hr l1 l2 => ?_, up _ le_rfl (.inl ⟨rfl, by omega⟩)⟩
      · have := I.bp
        cases z : U.frame <;> simp only [z, if_true, if_false, Bool.false_eq_true, List.contains_iff_mem] at q2 this
        exacts [(free_reg P.post q2).trans this, post_reg P.post q2]
      · have := post_reg P.post (q3 _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨6 * r + (l - 2), List.mem_range.2 (by omega), rfl⟩)))
        rwa [show (6 * r + (l - 2)) / 6 = r by omega, show 2 + (6 * r + (l - 2)) % 6 = l by omega] at this
  · obtain ⟨k, hk, j, hj, rfl⟩ | h := cov _ i h
    exacts [.inr ⟨k, hk, _, List.mem_cons_self, by dsimp only; omega⟩, .inl h.2]

theorem loop_sound (hl : Loaded env p) (ok : U.ok p = true) (F : U.Fits g R) : ∀ r t, g.n - U.width * t = r → Run U g t →
    ∃ T, ∀ m0 s u, R.Ok env p m0 → U.At g env R bp mx m0 t (if t = 0 then U.block else U.door) s → (t ≠ 0 → Kept U g R m0 s.mem) → Goes env p U g R u s T (Left U g R bp mx m0) := by
  simp only [Strip.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sh, -⟩, fn, la⟩, bd, lt⟩ := ok
  have S := shape sh
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro t hr ht
    obtain ⟨_, b⟩ := allWith_spec bd (g.period == 1, U.kind == 0 && fence (.ofNat 64 (g.n - U.width * t)) (.ofNat 64 g.pace)) (by
      unfold variants; split
      · cases g.period == 1 <;> cases (_ && _ : Bool) <;> simp
      · have := F.kind ‹_›
        cases z : U.single <;> simp_all)
    obtain ⟨TB, B⟩ : ∃ T, ∀ m0 s u, R.Ok env p m0 → U.At g env R bp mx m0 t (if t = 0 then U.block else U.door) s → (t ≠ 0 → Kept U g R m0 s.mem) →
        Goes env p U g R u s T fun s' => (U.At g env R bp mx m0 t U.store s' ∧ Ready U g R m0 t s') ∧ Kept U g R m0 s'.mem := by
      by_cases c : t = 0 ∨ U.kept = []
      · obtain ⟨T, B⟩ := body_sound (bp := bp) (mx := mx) hl S F ht b (fun _ => c) nofun rfl fun k => by simp [k]
        exact ⟨T, fun m0 s u o I _ => B m0 s u o (by rcases c with c | c <;> simpa [c, door] using I) nofun⟩
      · rw [not_or] at c
        have o : g.period = 1 := by have := F.kind (S.keep.2 c.2).2; rwa [if_pos (S.keep.2 c.2).1] at this
        obtain ⟨T, B⟩ := body_sound (bp := bp) (mx := mx) (late := true) hl S F ht ((Bool.or_eq_true _ _ ▸ lt).resolve_left (by simp [c.2])) nofun (fun _ => o) (by simp [o]) fun k => absurd k (S.keep.2 c.2).2
        exact ⟨T, fun m0 s u o I K => B m0 s u o (by simpa [c.1, c.2, door] using I) fun _ => K c.1⟩
    obtain ⟨_, l⟩ := allWith_spec la (min (g.n - U.width * t) (U.width + 1)) (by
      unfold cases; split
      · have := F.wide ‹_›; unfold Run at ht; simp only [*] at *; simp; omega
      · simp)
    obtain ⟨TL, L⟩ := last_sound (bp := bp) (mx := mx) hl S F ht fn l
    by_cases h : U.width * (t + 1) < g.n
    · obtain ⟨TR, X⟩ := ih _ (by have := S.width; rw [← hr, Nat.mul_succ] at *; omega) (t + 1) rfl (.inr h)
      exact ⟨_, fun m0 s u o I K => ((B m0 s u o I K).trans (Q' := fun s => Kept U g R m0 s.mem ∧ if U.width * (t + 1) < g.n then U.At g env R bp mx m0 (t + 1) U.door s else Left U g R bp mx m0 s) fun s u q => (L m0 s u o q.1.1 q.1.2).imp fun _ => .imp fun _ z => ⟨z.1, ⟨z.2.1.1 q.2, z.2.1.2⟩, z.2.2⟩).trans
        fun s u q => X m0 s u o (by have := q.2; rwa [if_pos h] at this) fun _ => q.1⟩
    · exact ⟨_, fun m0 s u o I K => (B m0 s u o I K).trans fun s u q => (L m0 s u o q.1.1 q.1.2).imp fun _ => .imp fun _ z => ⟨z.1, by have := z.2.1.2; rwa [if_neg h] at this, z.2.2⟩⟩

theorem flags {w : W} (h : w ||| 0x3f = 0x1fbf) : w.toNat / 64 = 126 := by
  have := congrArg (fun x : W => (x >>> 6).toNat) h
  simpa [BitVec.ushiftRight_or_distrib, Nat.shiftRight_eq_div_pow] using this

theorem sound (hl : Loaded env p) (ok : U.ok p = true) (F : U.Fits g R) : ∃ T, ∀ s u, R.Ok env p s.mem → s.rip = env.sym (.code U.entry) → s.reg 4 = R.low + .ofNat 64 R.below →
    s.reg 5 = bp → s.reg Loc.mxcsr = mx → (U.guard → mx ||| 0x3f = 0x1fbf) → (List.range U.count).map (fun i => word s.mem R.low (U.below + 1 + i)) = R.w :: (U.args g).map (.ofNat 64) →
    Goes env p U g R u s T (Left U g R bp mx s.mem) := by
  have ok' := ok
  simp only [Strip.ok, startOk, Bool.and_eq_true] at ok'
  obtain ⟨_, f⟩ := allWith_spec ok'.1.1.2 (if U.guard then mx.toNat % 64 else 0) (List.mem_range.2 (by split <;> omega))
  obtain ⟨T1, A⟩ := first_sound (bp := bp) (mx := mx) hl (shape ok'.1.1.1) F f
  obtain ⟨T2, B⟩ := loop_sound (bp := bp) (mx := mx) hl ok F _ 0 rfl (.inl rfl)
  exact ⟨_, fun s u o a b c d e k => (A s u o a b c d (fun h => BitVec.eq_of_toNat_eq (by
    have := flags (e h)
    rw [if_pos h, BitVec.toNat_ofNat]; omega)) k).trans fun s' u q => B s.mem s' u o q nofun⟩

def abi (U : Strip) : Abi := { a64 := false, guard := U.guard, below := 8 * U.below }

/-- What the task asks of a run of the unit on g. -/
structure Serves (U : Strip) (g : Span) (V : Trace.Vector) (m : ℕ) (unit : String) (t : Trace.Task) : Prop where
  fits : ∀ R : Room, R.size = V.size → R.below = 8 * U.below → R.above = 8 * (U.count + 1) → U.Fits g R
  written : ∀ i, U.Written g g.n i → i ∈ t.written
  near : ∀ i, U.Near g i → t.Near i
  does : ∀ (x y : Mem) w, (∀ i < g.n, U.elem y w (g.d + i) = U.lane.eval (total U.lane) (U.elem x w (g.a + i) ++ U.elem x w (g.b + i % g.period))) → V.Does m unit (U.args g) (word x w) (word y w)

/-- STATUS: units that pass the checks of Check/Strips.lean and serve all tasks perform them. -/
theorem performs (hl : Loaded env p) {label A V m unit entry} {l : List Strip} (e : p.labels.lookup label = some entry) (ok : ∀ U ∈ l, U.ok p = true ∧ U.entry = entry ∧ U.abi = A)
    (h : ∀ args t, V.task unit (fun _ => 0) args = some t → ∃ U ∈ l, ∃ g, args = U.args g ∧ Serves U g V m unit t) : Performs env p label A V m unit := by
  have (sh : List W) (w : W) (args : List ℕ) : ∃ T, ∀ t s u, A.shown s = sh → V.task unit (fun _ => 0) args = some t → A.Entry env p entry V.size w (args.map (.ofNat 64)) s →
      ∃ k s', run env k u s = some (s', T) ∧ A.Back s s' ∧ V.Does m unit args (word s.mem w) (word s'.mem w) ∧
        (∀ x, s'.mem x = s.mem x ∨ Among (s.reg A.sp - .ofNat 64 A.below) A.own x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧ ∀ e ∈ T, A.Touches env p t w (s.reg A.sp) args.length e := by
    cases a : V.task unit (fun _ => 0) args with
    | none => exact ⟨[], nofun⟩
    | some t =>
      obtain ⟨U, hU, g, rfl, Z⟩ := h _ _ a
      obtain ⟨o, rfl, rfl⟩ := ok U hU
      have S := shape (U := U) (by simp only [Strip.ok, Bool.and_eq_true] at o; exact o.1.1.1)
      have len : (U.args g).length + 1 = U.count := by rcases S.kind with k | k | k <;> simp [args, count, k]
      obtain ⟨T, B⟩ := sound (bp := sh.getD 1 0) (mx := sh.getD 2 0) hl o (Z.fits (U.abi.room V.size w (sh.getD 0 0) (U.args g).length) rfl rfl (by rw [← len]; rfl))
      refine ⟨T, fun _ s u hs ht E => ?_⟩
      cases ht; subst hs
      have ok := E.ok
      rw [List.length_map] at ok
      have low (i) : word s.mem (s.reg 4 - .ofNat 64 (8 * U.below)) (U.below + i) = word s.mem (s.reg 4) i := by rw [← word_plus, BitVec.sub_add_cancel]
      obtain ⟨k, s', r, L, c⟩ := B s u ok.1 E.rip ok.2.symm rfl rfl E.mxcsr (by
        refine .trans ?_ E.given
        rw [List.length_map, len]
        exact List.map_congr_left fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1]; exact low _)
      refine ⟨k, s', r, ⟨L.rip.trans (low 0), L.sp.trans ?_, L.bp, L.mx.trans ?_, L.upper⟩, Z.does _ _ _ fun i hi => (L.mem.done i hi).trans (noAsserts_eval S.plain _ _ _),
        fun x => (L.mem.mem x).imp_right (Or.imp_right fun ⟨i, a, b⟩ => ⟨i, Z.written i a, b⟩), fun e he => ((c e he).mono Z.near id).touches⟩
      · show s.reg 4 - .ofNat 64 (8 * U.below) + _ = _
        rw [← plus, BitVec.sub_add_cancel]; rfl
      · show _ = if U.guard then _ else _
        split; exacts [(E.mxcsr ‹_›).symm, rfl]
  choose T h using this
  exact ⟨entry, e, T, fun args t w s u => h _ w args t s u rfl⟩

end Strip
end NistP.GoSmall.Asm

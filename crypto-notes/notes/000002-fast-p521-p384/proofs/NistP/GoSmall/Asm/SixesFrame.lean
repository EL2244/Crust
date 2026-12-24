import NistP.GoSmall.Asm.Served
import NistP.GoSmall.Asm.Elements
import NistP.GoSmall.Check.Sixes
/-! # The units of words384: from the call to the pieces -/
namespace NistP.GoSmall.Asm.Arm.Six
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace
set_option maxRecDepth 10000

structure Shown where
  (sp lr w : W)
  (ptrs nums : List ℕ)
  size : ℕ

def Shown.args (g : Shown) : List W := g.ptrs.map (fun i => g.w + .ofNat 64 (8 * i)) ++ g.nums.map (.ofNat 64)
def Shown.at (g : Shown) (o : ℕ → ℕ) : Where := ⟨g.sp - 32, 3, g.args.length + 2, g.w, g.size, o⟩

variable {env : Env} {p : Program} {m : ℕ} {unit : String} {entry : ℕ} {table : Trie Fn} {F : Calls}

structure Called (env : Env) (p : Program) (unit : String) (entry : ℕ) (g : Shown) (x : State × Task) : Prop where
  task : wordTask unit g.ptrs g.nums = some x.2
  size : g.size = x.2.reach
  entry : Given env p entry g.size g.w g.args x.1
  sp : x.1.reg A64.spLoc = g.sp
  lr : x.1.reg (A64.xLoc 30) = g.lr

abbrev Seen (env : Env) (p : Program) (g : Shown) (x : State × Task) : Event → Prop := framedArm.Touches env p x.2 g.w g.sp (g.ptrs.length + g.nums.length - 1)
def Ends (m : ℕ) (g : Shown) (x : State × Task) (s : State) : Prop :=
  framedArm.Back x.1 s ∧ x.2.Made m (word x.1.mem g.w) (word s.mem g.w) ∧ (g.at id).room.Changed (· ∈ x.2.written) x.1.mem s.mem

theorem serves_of {label} (l : p.labels.lookup label = some entry) (h : Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p unit entry g x) (Ends m)) : Serves env p label m unit := by
  obtain ⟨T, h⟩ := h
  refine ⟨entry, l, fun v w ptrs nums => T ⟨v.getD 0 0, v.getD 1 0, w, ptrs, nums, ((wordTask unit ptrs nums).map (·.reach)).getD 0⟩, fun ptrs nums t w s u ht E => ?_⟩
  simp only [Abi.shown, framedArm, if_true, List.map, List.getD_cons_zero, List.getD_cons_succ, ht, Option.map_some, Option.getD_some]
  obtain ⟨k, s', r, ⟨q1, q2, q3⟩, e⟩ := h ⟨_, _, w, ptrs, nums, t.reach⟩ (s, t) s u ⟨rfl, ht, rfl, E, rfl, rfl⟩
  exact ⟨k, s', r, q1, q2, q3, e⟩

theorem reach_lt {t : Task} {i} (h : i ∈ t.written ∨ i ∈ t.sources) : i < t.reach := by
  have : ∀ l : List ℕ, i ∈ l → i < l.foldr (fun i k => max (i + 1) k) 0 := fun l h => by
    induction h with
    | head => simp only [List.foldr_cons]; omega
    | tail _ _ ih => simp only [List.foldr_cons]; omega
  exact this _ (List.mem_append.2 h)

/-- Within the frame, after writing to cells with the property Q. -/
structure Mid (env : Env) (p : Program) (g : Shown) (x : State × Task) (Q : ℕ → Prop) (s : State) : Prop where
  first : (g.at id).room.Ok env p x.1.mem
  ok : (g.at id).room.Ok env p s.mem
  aligned : (g.sp - 32).toNat % 16 = 0
  mem : (g.at id).room.Changed Q x.1.mem s.mem
  sp : s.reg A64.spLoc = g.sp - 32 + 16
  fp : word s.mem (g.sp - 32) 1 = x.1.reg (A64.xLoc 29)
  lr : word s.mem (g.sp - 32) 2 = g.lr
  regs : ∀ l ∈ steady, s.reg l = x.1.reg l

variable {g : Shown} {x : State × Task} {s s' : State} {S : Seg} {o : ℕ → ℕ} {Q Q' : ℕ → Prop}

theorem Mid.next (h : Mid env p g x Q s) (A : S.After env F (g.at o) s s') (n : S.saves = false) (k : ∀ l ∈ framed, l ∈ S.kept)
    (w : ∀ i, S.Sees o true i → Q' i ∧ i < g.size) (q : ∀ i, Q i → Q' i) : Mid env p g x Q' s' :=
  ⟨h.first, A.mem.ok h.ok fun i c => (w i c).2, h.aligned, (h.mem.mono q).trans (A.mem.mono fun i c => (w i c).1), (A.kept _ (k _ (by decide))).trans h.sp, (A.frame n 1 (show 1 < 3 by decide)).trans h.fp,
    (A.frame n 2 (show 2 < 3 by decide)).trans h.lr, fun r hr => (A.kept r (k r (.tail _ (.tail _ hr)))).trans (h.regs r hr)⟩

theorem touches {e} (h : S.Touch env p (g.at o) e) (l : 0 < g.ptrs.length) (n : ∀ st i, S.Sees o st i → x.2.Near i) : Seen env p g x e := by
  rcases h with h | h | h | h | ⟨i, k, a, b⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (.inl ⟨h.1, ?_⟩)))
    have := h.2
    simp only [Shown.at, Where.room, Shown.args, List.length_append, List.length_map] at this
    refine Abi.above (A := framedArm) ?_
    rwa [show 8 * (g.ptrs.length + g.nums.length - 1 + 2) + framedArm.saved = 8 * (g.ptrs.length + g.nums.length + 2) by show _ + 8 = _; omega]
  · exact .inr (.inr (.inr (.inr ⟨i, k, a, fun j hj => .inl (n _ _ (b j hj))⟩)))
  · exact h.elim

theorem step {ι σ : Type} (hl : Loaded env p) (h : ∃ k, passes p table S k = true) (hF : Inlines F table) (z : ι → Where) (nums : ι → List W)
    {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop}
    (pre : ∀ g x s, P g x s → ((z g).room.Ok env p s.mem ∧ (z g).sp.toNat % 16 = 0 ∧ S.below = (z g).below ∧ S.stack ≤ (z g).stack) ∧ S.Lies (z g).o (z g).size ∧ s.rip = env.sym (.code S.entry) ∧
      (∀ e ∈ S.given, (z g).Is env [] e.2 ((z g).get s e.1)) ∧ S.nums.map ((z g).get s) = nums g ∧ (∀ a ∈ ((total S.control).fn 0 (nums g)).drop S.outs.length, a ≠ 0) ∧
      ∀ e, S.Touch env p (z g) e → A g x e)
    (post : ∀ g x s s', P g x s → S.After env F (z g) s s' → Q g x s') : Walk env A P Q :=
  h.elim fun _ h => Seg.walk' hl h hF z nums pre fun g x s s' a b => post g x s s' a ⟨b.rip, b.outs, b.left, b.kept, b.pieces, b.ends, b.mem, b.frame⟩

theorem keep {ι σ : Type} {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop} (h : Walk env A P Q) (B : ι → σ → Prop) : Walk env A (fun g x s => B g x ∧ P g x s) fun g x s => B g x ∧ Q g x s :=
  h.imp fun _ h g x s u k => (h g x s u k.2).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨k.1, h.2.1⟩, h.2.2⟩

theorem bare (h : S.flats = [] ∧ S.wins = []) (size) : S.Lies o size ∧ ∀ st i, ¬ S.Sees o st i := by
  simp only [Seg.Lies, Seg.Sees, h]; simp

/-- The head makes the frame. -/
theorem head (hl : Loaded env p) (hF : Inlines F table) {a : At} {n outs control} (h : ∃ k, passes p table (enter a n outs control) k = true) (len : control.outs.length = outs.length)
    (ln : ∀ g x, Called env p unit a.entry g x → g.args.length = n ∧ 0 < g.ptrs.length) :
    Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p unit a.entry g x) fun g x s => Called env p unit a.entry g x ∧ Mid env p g x (fun _ => False) s ∧
      s.rip = env.sym (.code a.turn) ∧ outs.map ((g.at id).get s) = (total control).fn 0 g.args := by
  have f := fun size => bare (S := enter a n outs control) (o := id) ⟨rfl, rfl⟩ size
  have low (g : Shown) : g.sp - 32 + .ofNat 64 (8 * 4) = g.sp := BitVec.sub_add_cancel ..
  have nums {g x} (C : Called env p unit a.entry g x) : (enter a n outs control).nums.map ((g.at id).get x.1) = g.args := by
    have := C.entry.given
    rw [(ln g x C).1, C.sp] at this
    rw [← this]
    simp only [enter, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    show word _ (g.sp - _) (5 + i) = _
    conv_rhs => rw [← low g, word_plus]
    congr 1; omega
  have nat {g x} (C : Called env p unit a.entry g x) : (g.sp - 32).toNat = g.sp.toNat - 32 := by
    have b := C.entry.nowrap.1
    rw [C.sp] at b
    have := g.sp.isLt
    rw [BitVec.toNat_sub]; simp; omega
  have al {g x} (C : Called env p unit a.entry g x) : (g.sp - 32).toNat % 16 = 0 := by
    have a := C.entry.aligned; have b := C.entry.nowrap.1
    rw [C.sp] at a b; rw [nat C]; omega
  have ok {g x} (C : Called env p unit a.entry g x) : (g.at id).room.Ok env p x.1.mem := by
    have d := C.entry.data; have w := C.entry.nowrap; have b := C.entry.apart
    rw [C.sp] at d w b
    exact ⟨d.less (by decide : 8 * 3 ≤ 32), by simp only [Shown.at, Where.room, nat C]; omega, w.2.2, (show 32 + 8 * (g.args.length + 1) = 8 * 3 + 8 * (g.args.length + 2) by omega) ▸ b⟩
  have le (l) : ((total control).fn 0 l).length = outs.length := (List.length_map ..).trans len
  refine step hl h hF (fun g => g.at id) (·.args) ?_ ?_
  · rintro g x _ ⟨rfl, C⟩
    refine ⟨⟨ok C, al C, rfl, (ln g x C).1 ▸ le_rfl⟩, (f _).1, C.entry.rip, ?_, nums C, ?_, fun e h => touches h (ln g x C).2 fun _ _ c => ((f 0).2 _ _ c).elim⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩); exact C.sp.trans (low g).symm
    · rw [List.drop_of_length_le (by simp [le, enter])]; nofun
  · rintro g x _ s ⟨rfl, C⟩ A
    have outs' := A.outs
    rw [nums C, List.take_of_length_le (by simp [le, enter])] at outs'
    have ins (j) : ((enter a n outs control).ins.map ((g.at id).get x.1)).getD (n + j) 0 = [x.1.reg (A64.xLoc 29), x.1.reg (A64.xLoc 30)].getD j 0 := by
      simp only [Seg.ins, enter, List.map_append, List.getD_eq_getElem?_getD, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]; simp [Seg.els, line, Arm.x, Where.get]
    have l1 : s.reg A64.spLoc = g.sp - 32 + 16 := A.left (sp, .ptr 0 16) (.head _)
    have l2 : word s.mem (g.sp - 32) 1 = _ := A.left (.cell 0 1, .inp n) (.tail _ (.head _))
    have l3 : word s.mem (g.sp - 32) 2 = _ := A.left (.cell 0 2, .inp (n + 1)) (.tail _ (.tail _ (.head _)))
    exact ⟨C, ⟨ok C, A.mem.ok (ok C) fun _ c => ((f 0).2 _ _ c).elim, al C, A.mem.mono fun _ c => ((f 0).2 _ _ c).elim, l1, l2.trans (ins 0), (l3.trans (ins 1)).trans C.lr, A.kept⟩, A.rip, outs'⟩

theorem less_eval {n : ℕ} (a : 2 ≤ n) (b : n < 2 ^ 64) : Op.eval .sub (.ofNat 64 n) 1 0 = .ofNat 64 (n - 1) ∧ Op.eval .ltu (Op.eval .eqz (Op.eval .sub (.ofNat 64 n) 1 0) 0 0) 1 0 ≠ 0 := by
  have e : BitVec.ofNat 64 n - 1 = .ofNat 64 (n - 1) := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; omega)
  have z : BitVec.ofNat 64 (n - 1) ≠ 0 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  refine ⟨e, ?_⟩
  show W.ofBool ((W.ofBool (BitVec.ofNat 64 n - 1 = 0)).toNat < (1 : W).toNat) ≠ 0
  rw [e, decide_eq_false z]; decide

/-- The return. -/
theorem back (hl : Loaded env p) (hF : Inlines F table) {a : At} {c more} (h : ∃ k, passes p table (leave a (.reg c) more) k = true) :
    Walk env (Seen env p) (fun g x s => Called env p unit entry g x ∧ 0 < g.ptrs.length ∧ Mid env p g x (· ∈ x.2.written) s ∧ s.rip = env.sym (.code a.tail) ∧ s.reg c = 1 ∧
      x.2.Made m (word x.1.mem g.w) (word s.mem g.w) ∧ ∀ y ∈ x.2.lanes, ∀ i ∈ y.1.cells, i < g.size) (Ends m) := by
  have f := fun size => bare (S := leave a (.reg c) more) (o := id) ⟨rfl, rfl⟩ size
  refine step hl h hF (fun g => g.at id) (fun g => [1, g.lr]) ?_ ?_
  · rintro g x s ⟨C, l, M, r, c1, -⟩
    refine ⟨⟨M.ok, M.aligned, rfl, Nat.le_add_left ..⟩, (f _).1, r, ?_, ?_, ?_, fun e h => touches h l fun _ _ c => ((f 0).2 _ _ c).elim⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩); exact M.sp
    · show [s.reg c, word s.mem (g.sp - 32) 2] = _; rw [c1, M.lr]
    · simp [total, leave, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, W.ofBool, List.range_succ, line]
  · rintro g x s s' ⟨C, -, M, -, -, d, lt⟩ A
    have r : s'.rip = word s.mem (g.sp - 32) 2 := A.rip
    have l1 : s'.reg A64.spLoc = g.sp - 32 + 32 := A.left (sp, .ptr 0 32) (.head _)
    have l2 : s'.reg (A64.xLoc 29) = word s.mem (g.sp - 32) 1 := A.left (Arm.x 29, .inp 2) (.tail _ (.head _))
    have l3 : s'.reg (A64.xLoc 30) = word s.mem (g.sp - 32) 2 := A.left (Arm.x 30, .inp 1) (.tail _ (.tail _ (.head _)))
    have k : ∀ l ∈ steady, s'.reg l = x.1.reg l := fun l hl => (A.kept l hl).trans (M.regs l hl)
    simp only [steady, List.forall_mem_cons] at k
    refine ⟨⟨r.trans (M.lr.trans C.lr.symm), ?_⟩, fun ν h y hy => ?_, M.mem.trans (A.mem.mono fun _ c => ((f 0).2 _ _ c).elim)⟩
    · simp only [List.forall_mem_cons]
      exact ⟨l1.trans ((BitVec.sub_add_cancel g.sp 32).trans C.sp.symm), k.1, k.2.1, l2.trans M.fp, l3.trans (M.lr.trans C.lr.symm), k.2.2.1, k.2.2.2.1, nofun⟩
    · rw [List.map_congr_left (f := word s'.mem g.w) (g := word s.mem g.w) fun i hi => A.mem.word M.ok (fun _ c => ((f 0).2 _ _ c).elim) (lt y hy i hi) ((f 0).2 _ _)]
      exact d ν h y hy

end NistP.GoSmall.Asm.Arm.Six

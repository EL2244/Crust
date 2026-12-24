import NistP.GoSmall.Asm.Elements
/-! # Units with a frame: from the call to the pieces -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- What an observer knows. -/
structure Shown where
  (sp lr w : W)
  args : List ℕ

def abi (sve : ℕ) : Abi := { a64 := true, below := 32, fixed := [(186, .ofNat 64 sve)] }
def Shown.at (g : Shown) (size : ℕ) (o : ℕ → ℕ) : Where := ⟨g.sp - .ofNat 64 32, 3, g.args.length + 3, g.w, size, o⟩

variable {env : Env} {p : Program} {V : Vector} {m : ℕ} {A : Abi} {unit : String} {entry : ℕ}

structure Called (env : Env) (p : Program) (A : Abi) (V : Vector) (unit : String) (entry : ℕ) (g : Shown) (x : State × Task) : Prop where
  task : V.task unit (fun _ => 0) g.args = some x.2
  entry : A.Entry env p entry V.size g.w (g.args.map (.ofNat 64)) x.1
  sp : x.1.reg A64.spLoc = g.sp
  lr : x.1.reg (A64.xLoc 30) = g.lr

abbrev Seen (env : Env) (p : Program) (A : Abi) (g : Shown) (x : State × Task) : Event → Prop := A.Touches env p x.2 g.w g.sp g.args.length

theorem performs_of {label} (a : A.a64 = true) (l : p.labels.lookup label = some entry)
    (h : Walk env (Seen env p A) (fun g x s => s = x.1 ∧ Called env p A V unit entry g x) fun g x s => A.Back x.1 s ∧ V.Does m unit g.args (word x.1.mem g.w) (word s.mem g.w) ∧
      (A.room V.size g.w g.sp g.args.length).Changed (· ∈ x.2.written) x.1.mem s.mem) : Performs env p label A V m unit := by
  obtain ⟨T, h⟩ := h
  refine ⟨entry, l, fun v w args => T ⟨v.getD 0 0, v.getD 1 0, w, args⟩, fun args t w s u ht E => ?_⟩
  simp only [Abi.shown, Abi.sp, a, if_true, List.map, List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨k, s', r, ⟨q1, q2, q3⟩, e⟩ := h ⟨_, _, w, args⟩ (s, t) s u ⟨rfl, ht, E, rfl, rfl⟩
  exact ⟨k, s', r, q1, q2, q3, e⟩

/-- Within the frame. -/
structure Mid (env : Env) (p : Program) (sve : ℕ) (V : Vector) (g : Shown) (x : State × Task) (s : State) : Prop where
  ok : (g.at V.size id).room.Ok env p s.mem
  aligned : (g.sp - .ofNat 64 32).toNat % 16 = 0
  mem : (g.at V.size id).room.Changed (· ∈ x.2.written) x.1.mem s.mem
  sp : s.reg A64.spLoc = g.sp - .ofNat 64 32 + 16
  fp : word s.mem (g.sp - .ofNat 64 32) 1 = x.1.reg (A64.xLoc 29)
  lr : word s.mem (g.sp - .ofNat 64 32) 2 = g.lr
  regs : ∀ l ∈ steady, s.reg l = x.1.reg l
  space : s.reg (A64.xLoc 3) = g.w
  flag : word s.mem g.w 186 = .ofNat 64 sve

variable {sve : ℕ} {g : Shown} {x : State × Task} {s s' : State} {S : Seg} {F : Calls} {o : ℕ → ℕ}

theorem Mid.next (h : Mid env p sve V g x s) (f : S.Fits o 190 V.size) (A : S.After env F (g.at V.size o) s s') (n : S.saves = false) (k : ∀ l ∈ framed, l ∈ S.kept)
    (l : (Arm.x 3, Val.ptr 1 0) ∈ S.left) (v : S.flats.all fun r => !r.2.2 || 186 < r.1 || r.2.1 ≤ 186) (w : ∀ i, S.Sees o true i → i ∈ x.2.written) : Mid env p sve V g x s' :=
  ⟨A.mem.ok h.ok fun _ => sees_lt (z := g.at V.size o) f, h.aligned, h.mem.trans (A.mem.mono w), (A.kept _ (k _ (by decide))).trans h.sp, (A.frame n 1 (show 1 < 3 by decide)).trans h.fp,
    (A.frame n 2 (show 2 < 3 by decide)).trans h.lr, fun r hr => (A.kept r (k r (.tail _ (.tail _ hr)))).trans (h.regs r hr), (A.left _ l).trans (BitVec.add_zero _),
    (flat_spared (z := g.at V.size o) h.ok f A (by decide) v).trans h.flag⟩

theorem touches {e} (h : S.Touch env p (g.at V.size o) e) (n : ∀ st i, S.Sees o st i → x.2.Near i ∨ st = false ∧ i = 186) : Seen env p (abi sve) g x e := by
  rcases h with h | h | h | h | ⟨i, k, a, b⟩ | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨h.1, Abi.above (A := abi sve) h.2⟩))),
    .inr (.inr (.inr (.inr ⟨i, k, a, fun j hj => (n _ _ (b j hj)).imp_right fun c => ⟨c.1, by simp [abi, c.2]⟩⟩))), h.elim]

variable {K : Kind} {table : Trie Fn}

theorem Seg.Passes.walk {ι σ : Type} (hl : Loaded env p) (h : S.Passes p table) (hF : Inlines F table) (z : ι → Where) (nums : ι → List W) (zero : Nat)
    {A : ι → σ → Event → Prop} {P Q : ι → σ → State → Prop}
    (pre : ∀ g x s, P g x s → ((z g).room.Ok env p s.mem ∧ (z g).sp.toNat % 16 = 0 ∧ S.below = (z g).below ∧ S.stack ≤ (z g).stack) ∧ S.Fits (z g).o zero (z g).size ∧ s.rip = env.sym (.code S.entry) ∧
      (∀ e ∈ S.given, (z g).Is env [] e.2 ((z g).get s e.1)) ∧ S.nums.map ((z g).get s) = nums g ∧ (∀ a ∈ ((total S.control).fn 0 (nums g)).drop S.outs.length, a ≠ 0) ∧
      ∀ e, S.Touch env p (z g) e → A g x e)
    (post : ∀ g x s s', P g x s → S.After env F (z g) s s' → Q g x s') : Walk env A P Q :=
  h.elim fun _ h => Seg.walk hl h hF z nums zero pre fun g x s s' a b => post g x s s' a ⟨b.rip, b.outs, b.left, b.kept, b.pieces, b.ends, b.mem, b.frame⟩

/-- The head makes the frame. -/
theorem head (hl : Loaded env p) (hF : Inlines F table) {exit n outs control} (h : (K.head entry exit n outs control).Passes p table) (sz : 190 + 680 * K.limbs ≤ V.size)
    (len : ∀ g x, Called env p (abi K.sve) V unit entry g x → g.args.length = n) (three : outs.head? = some 3 ∧ control.outs.length = outs.length ∧ control.outs.head? = some (.n 0) ∧ control.nIn = n + 1) :
    Walk env (Seen env p (abi K.sve)) (fun g x s => s = x.1 ∧ Called env p (abi K.sve) V unit entry g x) fun g x s => Called env p (abi K.sve) V unit entry g x ∧ Mid env p K.sve V g x s ∧
      s.rip = env.sym (.code exit) ∧ outs.map (fun r => s.reg (A64.xLoc r)) = (total control).fn 0 (g.w :: g.args.map (.ofNat 64)) ∧ ∀ i < V.size, word s.mem g.w i = word x.1.mem g.w i := by
  have f : (K.head entry exit n outs control).Fits id 190 V.size := ⟨sz, nofun, nofun, nofun⟩
  have no (st i) : ¬ (K.head entry exit n outs control).Sees id st i := by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  have low (g : Shown) : g.sp - .ofNat 64 32 + .ofNat 64 (8 * 4) = g.sp := BitVec.sub_add_cancel ..
  have nums {g x} (C : Called env p (abi K.sve) V unit entry g x) : (K.head entry exit n outs control).nums.map ((g.at V.size id).get x.1) = g.w :: g.args.map (.ofNat 64) := by
    have := C.entry.given
    simp only [List.length_map, len g x C, abi, Abi.sp, if_true, C.sp] at this
    rw [← this]
    simp only [Kind.head, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    show word _ (g.sp - _) (5 + i) = _
    conv_rhs => rw [← low g, word_plus]
    congr 1; omega
  have al {g x} (C : Called env p (abi K.sve) V unit entry g x) : (g.sp - .ofNat 64 32).toNat % 16 = 0 := by
    have a := C.entry.aligned.1 rfl; have b := C.entry.nowrap.1
    simp only [abi, Abi.sp, if_true, C.sp] at a b
    have := g.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ok {g x} (C : Called env p (abi K.sve) V unit entry g x) : (g.at V.size id).room.Ok env p x.1.mem := by
    have := C.entry.ok.1
    simp only [abi, Abi.sp, if_true, C.sp, List.length_map] at this
    exact this
  have ln (l) : ((total control).fn 0 l).length = outs.length := (List.length_map ..).trans three.2.1
  refine h.walk hl hF (fun g => g.at V.size id) (fun g => g.w :: g.args.map (.ofNat 64)) 190 ?_ ?_
  · rintro g x _ ⟨rfl, C⟩
    refine ⟨⟨ok C, al C, rfl, (len g x C).symm ▸ le_rfl⟩, f, C.entry.rip, ?_, nums C, ?_, fun e h => touches h fun _ _ c => (no _ _ c).elim⟩
    · rintro _ (_ | ⟨_, ⟨⟩⟩); exact C.sp.trans (low g).symm
    · rw [List.drop_of_length_le (by simp [ln, Kind.head])]; nofun
  · rintro g x _ s ⟨rfl, C⟩ A
    have outs' := A.outs
    rw [nums C, List.take_of_length_le (by simp [ln, Kind.head])] at outs'
    have same (i) (hi : i < V.size) := word_spared (ok C) f A hi (no _ _)
    have ins (j) : ((K.head entry exit n outs control).ins.map ((g.at V.size id).get x.1)).getD (n + 1 + j) 0 = [x.1.reg (A64.xLoc 29), x.1.reg (A64.xLoc 30)].getD j 0 := by
      simp only [Seg.ins, Kind.head, List.map_append, List.getD_eq_getElem?_getD, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]; simp [Seg.els, Kind.seg, Arm.x, Where.get]
    replace outs' : outs.map (fun r => s.reg (A64.xLoc r)) = (total control).fn 0 (g.w :: g.args.map (.ofNat 64)) := .trans (by simp [Kind.head, Arm.x, Where.get]) outs'
    have l1 : s.reg A64.spLoc = g.sp - .ofNat 64 32 + 16 := A.left (sp, .ptr 0 16) (.head _)
    have l2 : word s.mem (g.sp - .ofNat 64 32) 1 = _ := A.left (.cell 0 1, .inp (n + 1)) (.tail _ (.head _))
    have l3 : word s.mem (g.sp - .ofNat 64 32) 2 = _ := A.left (.cell 0 2, .inp (n + 2)) (.tail _ (.tail _ (.head _)))
    have i0 := ins 0; have i1 := ins 1
    rw [Nat.add_zero] at i0; rw [Nat.add_assoc] at i1
    have fl : word x.1.mem g.w 186 = .ofNat 64 K.sve := C.entry.fixed (186, _) (.head _)
    refine ⟨C, ⟨A.mem.ok (ok C) fun _ c => (no _ _ c).elim, al C, A.mem.mono fun _ c => (no _ _ c).elim, l1, l2.trans i0, (l3.trans i1).trans C.lr, A.kept, ?_, (same 186 (by omega)).trans fl⟩, A.rip, outs', same⟩
    have := congrArg List.head? outs'
    simp only [total, Fn.eval, List.head?_map, three.1, three.2.2.1, Option.map_some, Option.some.injEq, Atom.eval, Fn.nodes] at this
    rw [this, foldl_exec_old _ _ _ _ (by simp [three.2.2.2])]; simp [three.2.2.2]

/-- What the last piece gives. -/
theorem Mid.back (h : Mid env p sve V g x s) (C : x.1.reg A64.spLoc = g.sp ∧ x.1.reg (A64.xLoc 30) = g.lr) (A : S.After env F (g.at V.size o) s s') (w : ∀ i, S.Sees o true i → i ∈ x.2.written)
    (e : S.exit = .inp 1 ∧ S.kept = steady ∧ (∃ c r, S.ins = c :: .cell 0 2 :: .cell 0 1 :: r) ∧ ∀ y ∈ [(Arm.sp, Val.ptr 0 32), (Arm.x 29, .inp 2), (Arm.x 30, .inp 1)], y ∈ S.left) :
    (abi sve).Back x.1 s' ∧ ((abi sve).room V.size g.w g.sp g.args.length).Changed (· ∈ x.2.written) x.1.mem s'.mem := by
  obtain ⟨e1, e2, ⟨c, r, e3⟩, e4⟩ := e
  have r := A.rip; have l1 := A.left _ (e4 _ (.head _)); have l2 := A.left _ (e4 _ (.tail _ (.head _))); have l3 := A.left _ (e4 _ (.tail _ (.tail _ (.head _))))
  rw [e3] at r l1 l2 l3; rw [e1] at r
  replace r : s'.rip = word s.mem (g.sp - .ofNat 64 32) 2 := r
  replace l1 : s'.reg A64.spLoc = g.sp - .ofNat 64 32 + .ofNat 64 32 := l1
  replace l2 : s'.reg (A64.xLoc 29) = word s.mem (g.sp - .ofNat 64 32) 1 := l2
  replace l3 : s'.reg (A64.xLoc 30) = word s.mem (g.sp - .ofNat 64 32) 2 := l3
  rw [BitVec.sub_add_cancel, ← C.1] at l1; rw [h.fp] at l2; rw [h.lr, ← C.2] at r l3
  have k : ∀ l ∈ steady, s'.reg l = x.1.reg l := fun l hl => (A.kept l (e2 ▸ hl)).trans (h.regs l hl)
  simp only [steady, List.forall_mem_cons] at k
  refine ⟨(if_pos rfl).mpr ⟨r, ?_⟩, h.mem.trans (A.mem.mono w)⟩
  simp only [List.forall_mem_cons]
  exact ⟨l1, k.1, k.2.1, l2, l3, k.2.2.1, k.2.2.2.1, nofun⟩

theorem more_eval {n : ℕ} (a : 2 ≤ n) (b : n < 2 ^ 64) : (total Kind.more).fn 0 [.ofNat 64 n] = [.ofNat 64 (n - 1), 1] := by
  have e : BitVec.ofNat 64 n - 1 = .ofNat 64 (n - 1) := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; omega)
  have z : BitVec.ofNat 64 (n - 1) ≠ 0 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  show [BitVec.ofNat 64 n - 1, W.ofBool ((W.ofBool (BitVec.ofNat 64 n - 1 = 0)).toNat < (1 : W).toNat)] = _
  rw [e, decide_eq_false z]; rfl
theorem done_eval (w : W) : (total Kind.done).fn 0 [.ofNat 64 1, w] = [1] := by
  simp [total, Kind.done, Kind.o, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, W.ofBool, List.range_succ]
theorem shl3 (i : ℕ) : Op.eval .shl (BitVec.ofNat 64 i) 3 0 = BitVec.ofNat 64 (8 * i) := BitVec.eq_of_toNat_eq (by simp [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)

end NistP.GoSmall.Asm.Arm

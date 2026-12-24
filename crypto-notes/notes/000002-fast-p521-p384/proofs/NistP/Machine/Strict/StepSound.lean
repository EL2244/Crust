import NistP.Machine.Strict.MemSound
import Isa.Sym.StepSound
/-! # One step of the checker against one step of the plain and of the watched run -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The fixed facts of one call. -/
structure Run where
  env : Env
  p : Program
  g : Sig
  s : State                  -- the state at the call, from which the watched run starts
  a : Writes
  T : Array (Array Nat)      -- the marks at the end of the check

namespace Run

def F (R : Run) : W := R.g.floor R.s.reg

def X (R : Run) : Ctx := ⟨R.env, R.F, R.s.reg, R.s.mem.word (R.s.reg rsp) 8 0⟩

def at_ (R : Run) (o : Nat) : W := R.F + BitVec.ofNat 64 o

def OnStk (R : Run) (x : W) : Prop := Within x R.F (R.g.stack + 8)

/-- Bytes outside the stack that others may write. -/
def Sh (R : Run) (x : W) : Prop := ¬ R.OnStk x ∧ R.g.Open R.env R.p R.s.reg (R.s.reg rsp) x

open Classical in
/-- Memory outside the stack as others leave it, before step k. -/
noncomputable def seen (R : Run) : Nat → Mem
  | 0 => R.s.mem
  | k + 1 => fun x => if R.Sh x ∧ R.a k x ≠ none then (R.a k x).getD 0 else R.seen k x

/-- The mark of the first input that holds `x`. -/
def mark (R : Run) (x : W) : Nat :=
  match R.g.args.zipIdx.find? (fun e => !e.1.out && decide (Within x (R.s.reg (argReg e.2)) e.1.size)) with
  | some e => (R.T.getD e.2 #[]).getD (x - R.s.reg (argReg e.2)).toNat 0
  | none => 0

/-- The memory of the plain run at the call. -/
noncomputable def m (R : Run) : Mem := fun x => R.seen (R.mark x) x

end Run

/-- The configuration is that of the run. -/
structure Fits (C : Cfg) (R : Run) : Prop where
  p : C.p = R.p
  g : C.g = R.g
  code : C.code = R.p.code.toArray
  sems : C.sems = R.p.code.toArray.map sem
  data : C.data = R.p.data.toArray
  once : C.once = R.g.alias
  loaded : Loaded R.env R.p


/-! ## Unfolding a step -/

theorem stepCore_spec {C : Cfg} {S : St} {i : Instr} {μ : Micro} {sp : Nat} {r : Out} (h : stepCore C S i μ sp = some r) :
    ∃ ld regs1, access C S sp i μ.acc = some (ld, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1) ∧
      (∀ e ∈ μ.leaks ++ μ.require, (evalV C S.pc S.regs ld e).isJunk = false) ∧
      setsV C S.pc S.regs ld μ.sets S.regs = some regs1 ∧ nextV C S ld i μ.next = some (r.2.2.2.2.2.1, r.2.2.2.2.2.2) ∧
      undefV μ.undef regs1 = some r.1 := by
  unfold stepCore at h
  cases ha : access C S sp i μ.acc with
  | none => rw [ha] at h; cases h
  | some q =>
    obtain ⟨ld, stk, marks, wrote, low⟩ := q
    rw [ha] at h
    simp only at h
    split at h
    · cases h
    · rename_i hl
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hl
      cases hs : setsV C S.pc S.regs ld μ.sets S.regs with
      | none => rw [hs] at h; cases h
      | some regs1 =>
        cases hn : nextV C S ld i μ.next with
        | none => rw [hs, hn] at h; cases h
        | some q =>
          obtain ⟨pc, calls⟩ := q
          rw [hs, hn] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨regs, hu, rfl⟩ := h
          exact ⟨ld, regs1, rfl, hl, hs, hn, hu⟩

theorem step_spec {C : Cfg} {S S' : St} (h : step C S = some S') :
    ∃ i μ sp r, C.code[S.pc]? = some i ∧ C.sems[S.pc]? = some (some μ) ∧ S.sp = some sp ∧ S.done = false ∧
      sp ≤ C.g.stack ∧ S.low ≤ sp + pageSize ∧ stepCore C S i μ sp = some r ∧ after C S i μ sp r = some S' := by
  unfold step at h
  cases hc : C.code[S.pc]? with
  | none => rw [hc] at h; cases h
  | some i =>
    cases hs : C.sems[S.pc]? with
    | none => rw [hc, hs] at h; cases h
    | some oμ =>
      cases oμ with
      | none => rw [hc, hs] at h; cases h
      | some μ =>
        cases hp : S.sp with
        | none => rw [hc, hs, hp] at h; cases h
        | some sp =>
          rw [hc, hs, hp] at h
          simp only at h
          split at h
          · cases h
          · rename_i hn
            simp only [not_or, Nat.not_lt, Bool.not_eq_true] at hn
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨r, hr, ha⟩ := h
            exact ⟨i, μ, sp, r, rfl, rfl, rfl, hn.1, hn.2.1, by omega, hr, ha⟩

theorem St.sp_of_regs {S1 S2 : St} (h : S1.regs = S2.regs) : S1.sp = S2.sp := by simp only [St.sp, h]

theorem after_spec {C : Cfg} {S S' : St} {i : Instr} {μ : Micro} {sp : Nat} {r : Out} (h : after C S i μ sp r = some S') :
    S'.regs = r.1 ∧ S'.pc = r.2.2.2.2.2.1.getD 0 ∧ S'.t = S.t + 1 ∧ S'.marks = r.2.2.1 ∧ S'.wrote = r.2.2.2.1 ∧
      S'.calls = r.2.2.2.2.2.2 ∧ S'.low = r.2.2.2.2.1 ∧
      S'.wide = (stOf S i μ r).wide ∧ S'.flags = (stOf S i μ r).flags ∧ S'.done = r.2.2.2.2.2.1.isNone ∧
      (r.2.2.2.2.2.1 = none → S'.sp = some (C.g.stack + 8) ∧ S'.stk = r.2.1) ∧
      (r.2.2.2.2.2.1 ≠ none → ∃ sp', S'.sp = some sp' ∧ sp' ≤ C.g.stack ∧
        S'.stk = staleFrom r.2.1 (redLine sp) (max (redLine sp) (redLine sp'))) := by
  unfold after at h
  cases hs : (stOf S i μ r).sp with
  | none => rw [hs] at h; cases h
  | some sp' =>
    rw [hs] at h
    dsimp only at h
    by_cases hn : r.2.2.2.2.2.1 = none
    · have hn' : r.2.2.2.2.2.1.isNone = true := by rw [hn]; rfl
      rw [if_pos hn'] at h
      by_cases he : sp' = C.g.stack + 8
      · rw [if_pos he] at h
        cases h
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨?_, rfl⟩, fun h => absurd hn h⟩
        rw [hs, he]
      · rw [if_neg he] at h; cases h
    · have hn' : ¬ r.2.2.2.2.2.1.isNone = true := by cases e : r.2.2.2.2.2.1 <;> simp_all
      rw [if_neg hn'] at h
      by_cases hle : sp' ≤ C.g.stack
      · rw [if_pos hle] at h
        cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h hn,
          fun _ => ⟨sp', (St.sp_of_regs rfl).trans hs, hle, rfl⟩⟩
      · rw [if_neg hle] at h; cases h


/-! ## Registers -/

theorem getReg_set! (regs : Array V) (l l' : Loc) (v : V) (h : l < regs.size) :
    getReg (regs.set! l v) l' = if l = l' then v else getReg regs l' := by
  unfold getReg
  rw [getD_set!]
  by_cases e : l = l'
  · subst e; simp [h]
  · simp [e]

theorem setAll_cons (r : Loc → W) (l : Loc) (v : W) (rest : List (Loc × W)) :
    setAll r ((l, v) :: rest) = setAll (fun x => if x = l then v else r x) rest := rfl

theorem setsV_sound {C : Cfg} {X : Ctx} (K : C.Ok X) {i : Nat} {regs ld : Array V} {r r' : Loc → W} {f f' : Nat → W}
    (hr : RegsR X regs r r') (hl : LdR X ld f f') :
    ∀ (l : List (Loc × E)) (out out' : Array V) (q q' : Loc → W), setsV C i regs ld l out = some out' → RegsR X out q q' →
      RegsR X out' (setAll q (l.map fun p => (p.1, p.2.eval X.env.sym (X.env.sym (.code (i + 1))) r f)))
        (setAll q' (l.map fun p => (p.1, p.2.eval X.env.sym (X.env.sym (.code (i + 1))) r' f')))
  | [], out, out', q, q', h, ho => by simp only [setsV, Option.some.injEq] at h; subst h; exact ho
  | (l0, e0) :: rest, out, out', q, q', h, ho => by
    simp only [setsV] at h
    split at h
    · rename_i hl0
      simp only [List.map_cons, setAll_cons]
      refine setsV_sound K hr hl rest _ out' _ _ h ?_
      intro l
      rw [getReg_set! _ _ _ _ hl0]
      by_cases e : l0 = l
      · subst e; simp only [if_true]; exact evalV_sound K hr hl e0
      · simp only [e, if_false, show ¬ l = l0 from fun h => e h.symm]; exact ho l
    · cases h

theorem undefV_sound {X : Ctx} (u : Loc → W) :
    ∀ (l : List Loc) (out out' : Array V) (q q' : Loc → W), undefV l out = some out' → RegsR X out q q' →
      RegsR X out' (setAll q (l.map fun x => (x, u x))) (setAll q' (l.map fun x => (x, u x)))
  | [], out, out', q, q', h, ho => by simp only [undefV, Option.some.injEq] at h; subst h; exact ho
  | l0 :: rest, out, out', q, q', h, ho => by
    simp only [undefV] at h
    split at h
    · rename_i hl0
      simp only [List.map_cons, setAll_cons]
      refine undefV_sound u rest _ out' _ _ h ?_
      intro l
      rw [getReg_set! _ _ _ _ hl0]
      by_cases e : l0 = l
      · subst e; simp only [if_true]; show _ = _; rfl
      · simp only [e, if_false, show ¬ l = l0 from fun h => e h.symm]; exact ho l
    · cases h

theorem setsV_size {C : Cfg} {i : Nat} {regs ld : Array V} :
    ∀ (l : List (Loc × E)) (out out' : Array V), setsV C i regs ld l out = some out' → out'.size = out.size
  | [], _, _, h => by simp only [setsV, Option.some.injEq] at h; rw [h]
  | (l0, e0) :: rest, out, out', h => by
    simp only [setsV] at h
    split at h
    · rw [setsV_size rest _ _ h, Array.size_set!]
    · cases h

theorem undefV_size : ∀ (l : List Loc) (out out' : Array V), undefV l out = some out' → out'.size = out.size
  | [], _, _, h => by simp only [undefV, Option.some.injEq] at h; rw [h]
  | l0 :: rest, out, out', h => by
    simp only [undefV] at h
    split at h
    · rw [undefV_size rest _ _ h, Array.size_set!]
    · cases h


/-! ## The next instruction -/

def Ctx.calls (X : Ctx) (l : List Nat) : List W := l.map (fun j => X.env.sym (.code j))

theorem nextV_sound {C : Cfg} {X : Ctx} (K : C.Ok X) {S : St} {ld : Array V} {i : Instr} {nx : Next}
    {r r' : Loc → W} {f f' : Nat → W} (hr : RegsR X S.regs r r') (hl : LdR X ld f f')
    {pc : Option Nat} {calls : List Nat} (h : nextV C S ld i nx = some (pc, calls)) :
    ∃ tgt, Sym.nextRip (X.env.sym (.code (S.pc + 1))) (E.eval X.env.sym (X.env.sym (.code (S.pc + 1))) r f) nx = tgt ∧
      Sym.nextRip (X.env.sym (.code (S.pc + 1))) (E.eval X.env.sym (X.env.sym (.code (S.pc + 1))) r' f') nx = tgt ∧
      (∀ j, pc = some j → tgt = X.env.sym (.code j)) ∧ (pc = none → tgt = X.ret ∧ calls = []) ∧
      shadow i (X.env.sym (.code (S.pc + 1))) tgt (X.calls S.calls ++ [X.ret]) =
        some (X.calls calls ++ (if pc = none then [] else [X.ret])) := by
  have ev := fun e => evalV_sound (i := S.pc) K hr hl e
  cases nx with
  | fall =>
    simp only [nextV] at h
    split at h
    · cases h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [not_or] at hn
      refine ⟨_, rfl, rfl, fun j hj => (by cases hj; rfl), fun h => (by cases h), ?_⟩
      simp [shadow, hn.1, hn.2]
  | jump t =>
    simp only [nextV] at h
    have et := ev t
    split at h
    · rename_i j hj
      rw [hj] at et
      obtain ⟨e1, e2⟩ := et
      simp only [Ctx.β, BitVec.add_zero] at e1
      rw [e1] at e2
      refine ⟨X.env.sym (.code j), e1, e2, ?_⟩
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun j' hj' => (by cases hj'; rfl), fun h => (by cases h), ?_⟩
        simp [shadow, hc, Ctx.calls]
      · rename_i hc
        split at h
        · rename_i hr'
          split at h
          · rename_i hh
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨fun j' hj' => (by cases hj'; rfl), fun h => (by cases h), ?_⟩
            obtain ⟨rest, hs⟩ : ∃ rest, S.calls = j :: rest := by
              cases e : S.calls with
              | nil => rw [e] at hh; cases hh
              | cons a rest => rw [e] at hh; simp at hh; exact ⟨rest, by rw [hh]⟩
            simp [shadow, hc, hr', hs, Ctx.calls]
          · cases h
        · rename_i hnr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun j' hj' => (by cases hj'; rfl), fun h => (by cases h), ?_⟩
          simp [shadow, hc, hnr]
    · rename_i hj
      rw [hj] at et
      obtain ⟨e1, e2⟩ := et
      simp only [Ctx.β, BitVec.add_zero] at e1
      rw [e1] at e2
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨X.ret, e1, e2, fun j h => (by cases h), fun _ => ⟨rfl, rfl⟩, ?_⟩
        simp [shadow, hc.1, hc.2, Ctx.calls]
      · cases h
    · cases h
  | branch c t =>
    simp only [nextV] at h
    split at h
    · cases h
    · rename_i hn
      simp only [not_or] at hn
      have ec := ev c
      split at h
      · rename_i v hv
        rw [hv] at ec
        obtain ⟨c1, c2⟩ := ec
        split at h
        · rename_i h0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨_, ?_, ?_, fun j hj => (by cases hj; rfl), fun h => (by cases h), ?_⟩
          · simp [Sym.nextRip, c1, h0]
          · simp [Sym.nextRip, c2, h0]
          · simp [shadow, hn.1, hn.2]
        · rename_i h0
          have et := ev t
          split at h
          · rename_i j hj
            rw [hj] at et
            obtain ⟨e1, e2⟩ := et
            simp only [Ctx.β, BitVec.add_zero] at e1
            rw [e1] at e2
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨X.env.sym (.code j), ?_, ?_, fun j' hj' => (by cases hj'; rfl), fun h => (by cases h), ?_⟩
            · simp only [Sym.nextRip, c1, e1]; rw [if_neg h0]
            · simp only [Sym.nextRip, c2, e2]; rw [if_neg h0]
            · simp [shadow, hn.1, hn.2]
          · cases h
      · cases h


/-! ## Memory -/

/-- What the precondition gives. -/
structure Run.Ok (R : Run) : Prop where
  room : R.F.toNat + R.g.stack + 8 ≤ 2 ^ 64
  hrsp : R.s.reg Isa.rsp = R.at_ R.g.stack
  args : ∀ i a, R.g.args[i]? = some a → (R.s.reg (argReg i)).toNat + a.size ≤ 2 ^ 64 ∧
    Apart (R.s.reg (argReg i)) a.size R.F (R.g.stack + if a.out then 8 else 0)
  data : ∀ j d, R.p.data[j]? = some d → (R.env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    Apart (R.env.sym (.data j)) d.size R.F R.g.stack ∧
    ∀ i a, R.g.args[i]? = some a → a.out = true → Apart (R.env.sym (.data j)) d.size (R.s.reg (argReg i)) a.size
  outs : ∀ i j a b, R.g.args[i]? = some a → R.g.args[j]? = some b → i ≠ j → a.out = true → (b.out = true ∨ R.g.alias = false) →
    Apart (R.s.reg (argReg i)) a.size (R.s.reg (argReg j)) b.size
  ret : ∀ x, Within x (R.s.reg Isa.rsp) 8 → ¬ InData R.env R.p x

/-- The stack, the memory outside it and the constant data in the plain (mP) and the watched (mH) run, before step k;
th: the bytes that others have written last. -/
structure MemInv (R : Run) (stk : Array Cell) (wrote : Bool) (k : Nat) (mP mH : Mem) (th : W → Prop) : Prop where
  ssize : stk.size = R.g.stack + 8
  stk : ∀ o, o < R.g.stack + 8 → Cell.R R.X (stk.getD o .junk) (mP (R.at_ o)) (mH (R.at_ o)) (th (R.at_ o))
  out1 : wrote = false → ∀ x, ¬ R.OnStk x →
    mH x = R.seen k x ∧ mP x = R.m x ∧ (th x ↔ ∃ τ, τ < k ∧ R.Sh x ∧ R.a τ x ≠ none)
  out2 : wrote = true → ∀ x, ¬ R.OnStk x → (¬ th x → mH x = mP x) ∧ (th x → R.Sh x)
  data : ∀ j d, R.p.data[j]? = some d → ∀ o, o < d.size → mP (R.env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o

theorem Cell.R.congr {X : Ctx} {c : Cell} {x y : Byte} {t t' : Prop} (h : Cell.R X c x y t) (e : t ↔ t') : Cell.R X c x y t' := by
  rw [← propext e]; exact h

theorem Run.at_toNat (R : Run) (RO : R.Ok) {o : Nat} (h : o < R.g.stack + 8) : (R.at_ o).toNat = R.F.toNat + o := by
  unfold Run.at_
  have := RO.room
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

theorem Run.onStk_at (R : Run) (RO : R.Ok) {o : Nat} (h : o < R.g.stack + 8) : R.OnStk (R.at_ o) := by
  unfold Run.OnStk Within
  rw [R.at_toNat RO h]; omega

/-- A byte of the stack is at an offset. -/
theorem Run.onStk_cases (R : Run) (RO : R.Ok) {x : W} (h : R.OnStk x) : ∃ o, o < R.g.stack + 8 ∧ x = R.at_ o := by
  unfold Run.OnStk Within at h
  refine ⟨x.toNat - R.F.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [R.at_toNat RO (by omega)]; omega

theorem sub_at {R : Run} (RO : R.Ok) {o o' : Nat} (h : o < R.g.stack + 8) (h' : o' < R.g.stack + 8) :
    (R.at_ o' - R.at_ o).toNat = if o ≤ o' then o' - o else 2 ^ 64 + o' - o := by
  have := RO.room
  have e1 := R.at_toNat RO h; have e2 := R.at_toNat RO h'
  rw [BitVec.toNat_sub, e1, e2]
  split <;> omega

theorem touch_stack {R : Run} (RO : R.Ok) {o size : Nat} {x : W} (hs : o + size ≤ R.g.stack + 8)
    (ht : (x - R.at_ o).toNat < size) : R.OnStk x := by
  unfold Run.OnStk Within
  have := RO.room
  have e1 := R.at_toNat RO (o := o) (by omega)
  have hx : x = R.at_ o + (x - R.at_ o) := by bv_omega
  rw [hx, BitVec.toNat_add, e1]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem stack_store {R : Run} (RO : R.Ok) {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote k mP mH th) {o size : Nat} (hos : o + size ≤ R.g.stack) {ws : List V} {wP wH : List W}
    (hw : ∀ j, V.R R.X (ws.getD j (.c 0)) (wP.getD j 0) (wH.getD j 0)) :
    MemInv R (storeStk stk o size ws) wrote k (mP.write (R.at_ o) size wP) (mH.write (R.at_ o) size wH)
      (fun x => th x ∧ ¬ ((x - R.at_ o).toNat < size)) := by
  have room := RO.room
  refine ⟨by rw [storeStk_size, M.ssize], fun o' ho' => ?_, fun hw' x hx => ?_, fun hw' x hx => ?_, fun j d hd q hq => ?_⟩
  · rw [storeStk_getD _ _ _ _ _ (by rw [M.ssize]; omega)]
    simp only [Mem.write, sub_at RO (o := o) (by omega) ho']
    by_cases hin : o ≤ o' ∧ o' < o + size
    · rw [if_pos hin, if_pos hin.1, if_pos (by omega), if_pos (by omega)]
      rw [Abi.byteOf_cell wP, Abi.byteOf_cell wH]
      exact cellOf_R (hw _) _ _
    · rw [if_neg hin]
      have hnt : ¬ ((if o ≤ o' then o' - o else 2 ^ 64 + o' - o) < size) := by split <;> omega
      rw [if_neg hnt, if_neg hnt]
      exact (M.stk o' ho').congr (by simp [sub_at RO (o := o) (by omega) ho', hnt])
  · have hnt : ¬ ((x - R.at_ o).toNat < size) := fun ht => hx (touch_stack RO (by omega) ht)
    obtain ⟨a, b, c⟩ := M.out1 hw' x hx
    refine ⟨by simp only [Mem.write, hnt, if_false]; exact a, by simp only [Mem.write, hnt, if_false]; exact b, ?_⟩
    simp only [hnt, not_false_eq_true, and_true]; exact c
  · have hnt : ¬ ((x - R.at_ o).toNat < size) := fun ht => hx (touch_stack RO (by omega) ht)
    obtain ⟨a, b⟩ := M.out2 hw' x hx
    simp only [Mem.write, hnt, if_false, not_false_eq_true, and_true]
    exact ⟨a, b⟩
  · have hnt : ¬ ((R.env.sym (.data j) + BitVec.ofNat 64 q - R.at_ o).toNat < size) := by
      intro ht
      have hon := touch_stack RO (by omega) ht
      obtain ⟨e1, e2, -⟩ := RO.data j d hd
      unfold Run.OnStk Within at hon
      have ht2 : (R.env.sym (.data j) + BitVec.ofNat 64 q).toNat = (R.env.sym (.data j)).toNat + q := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
      have e3 : (R.env.sym (.data j) + BitVec.ofNat 64 q - R.at_ o).toNat < size := ht
      have e4 := R.at_toNat RO (o := o) (by omega)
      rw [BitVec.toNat_sub, ht2, e4] at e3
      unfold Apart at e2
      omega
    simp only [Mem.write, hnt, if_false]; exact M.data j d hd q hq


/-! ## Others' writes -/

/-- Others write byte x before step t, while the stack pointer is at offset sp. -/
def Run.hit (R : Run) (t sp : Nat) (x : W) : Prop := R.g.Open R.env R.p R.s.reg (R.at_ sp) x ∧ R.a t x ≠ none

theorem open_outside {R : Run} (RO : R.Ok) {sp : Nat} {x : W} (hx : ¬ R.OnStk x) :
    R.g.Open R.env R.p R.s.reg (R.at_ sp) x ↔ R.Sh x := by
  unfold Run.Sh Sig.Open
  have hw : ¬ Within x (R.g.floor R.s.reg) (R.g.stack + 8) := hx
  simp only [hw, false_implies, true_and, hx, not_false_eq_true, RO.hrsp]

theorem hit_outside {R : Run} (RO : R.Ok) {t sp : Nat} {x : W} (hx : ¬ R.OnStk x) :
    R.hit t sp x ↔ R.Sh x ∧ R.a t x ≠ none := by
  unfold Run.hit; rw [open_outside RO hx]

open Classical in
theorem seen_succ (R : Run) (t : Nat) (x : W) :
    R.seen (t + 1) x = if R.Sh x ∧ R.a t x ≠ none then (R.a t x).getD 0 else R.seen t x := by
  simp only [Run.seen]

open Classical in
theorem adversary {R : Run} (RO : R.Ok) {stk : Array Cell} {wrote : Bool} {t : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote t mP mH th) {sp : Nat} (hsp : sp ≤ R.g.stack)
    (hbelow : ∀ o, o + redZone < sp → (stk.getD o .junk).firm = false) :
    MemInv R stk wrote (t + 1) mP (fun x => if R.hit t sp x then (R.a t x).getD 0 else mH x) (fun x => R.hit t sp x ∨ th x) := by
  have room := RO.room
  refine ⟨M.ssize, fun o ho => ?_, fun hw x hx => ?_, fun hw x hx => ?_, M.data⟩
  · by_cases hh : R.hit t sp (R.at_ o)
    · have hb : o + redZone < sp := by
        have h2 := hh.1.2.1 (R.onStk_at RO ho)
        rw [R.at_toNat RO ho, R.at_toNat RO (by omega)] at h2; omega
      have hf := hbelow o hb
      generalize stk.getD o .junk = c at hf ⊢
      cases c with
      | stale => exact fun h => absurd (Or.inl hh) h
      | junk => trivial
      | same => simp [Cell.firm] at hf
      | byte _ => simp [Cell.firm] at hf
      | part _ _ _ => simp [Cell.firm] at hf
    · simp only [hh, if_false, false_or]; exact M.stk o ho
  · obtain ⟨a, b, c⟩ := M.out1 hw x hx
    refine ⟨?_, b, ?_⟩
    · rw [seen_succ]
      by_cases hh : R.hit t sp x
      · rw [if_pos hh, if_pos ((hit_outside RO hx).1 hh)]
      · rw [if_neg hh, if_neg (fun h => hh ((hit_outside RO hx).2 h)), a]
    · rw [hit_outside RO hx, c]
      constructor
      · rintro (h | ⟨τ, hτ, h⟩)
        · exact ⟨t, by omega, h⟩
        · exact ⟨τ, by omega, h⟩
      · rintro ⟨τ, hτ, h⟩
        by_cases e : τ = t
        · subst e; exact .inl h
        · exact .inr ⟨τ, by omega, h⟩
  · obtain ⟨a, b⟩ := M.out2 hw x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [not_or] at h
      simp only [h.1, if_false]; exact a h.2
    · rcases h with h | h
      · exact ((hit_outside RO hx).1 h).1
      · exact b h


theorem seen_const (R : Run) {x : W} {k : Nat} (h : ∀ τ, τ < k → ¬ (R.Sh x ∧ R.a τ x ≠ none)) :
    ∀ τ, τ ≤ k → R.seen τ x = R.s.mem x
  | 0, _ => rfl
  | τ + 1, hτ => by rw [seen_succ, if_neg (h τ (by omega))]; exact seen_const R h τ (by omega)

/-- Bytes outside the stack that others may not write are the same in both runs. -/
theorem MemInv.closed {R : Run} {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote k mP mH th) {x : W} (hx : ¬ R.OnStk x) (hs : ¬ R.Sh x) : mH x = mP x := by
  cases hw : wrote
  · obtain ⟨a, b, -⟩ := M.out1 hw x hx
    have hc := seen_const R (x := x) (k := k + R.mark x) (fun τ _ h => hs h.1)
    rw [a, b, Run.m, hc _ (by omega), hc _ (by omega)]
  · obtain ⟨a, b⟩ := M.out2 hw x hx
    exact a (fun h => hs (b h))

theorem MemInv.ret {R : Run} {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote k mP mH th) (hret : ∀ j, j < 8 → stk.getD (R.g.stack + j) .junk = .part .ret 0 j)
    {j : Nat} (hj : j < 8) : mH (R.at_ (R.g.stack + j)) = mP (R.at_ (R.g.stack + j)) := by
  have := M.stk (R.g.stack + j) (by omega)
  rw [hret j hj] at this
  exact this.2

/-- Stores to an output. -/
theorem out_store {R : Run} (RO : R.Ok) {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote k mP mH th) {i : Nat} {a : Arg} (ha : R.g.args[i]? = some a) (hout : a.out = true)
    {o size : Nat} (hos : o + size ≤ a.size) (hsz : 0 < size) {wP wH : List W} (hw : ∀ j, wH.getD j 0 = wP.getD j 0)
    (hmark : wrote = false → ∀ x, R.mark x ≤ k) :
    MemInv R stk true k (mP.write (R.s.reg (argReg i) + BitVec.ofNat 64 o) size wP)
      (mH.write (R.s.reg (argReg i) + BitVec.ofNat 64 o) size wH)
      (fun x => th x ∧ ¬ ((x - (R.s.reg (argReg i) + BitVec.ofNat 64 o)).toNat < size)) := by
  have room := RO.room
  obtain ⟨aw, ap⟩ := RO.args i a ha
  simp only [hout, if_true] at ap
  obtain ⟨A, hAd⟩ : ∃ A, A = R.s.reg (argReg i) + BitVec.ofNat 64 o := ⟨_, rfl⟩
  rw [← hAd]
  have hA : A.toNat = (R.s.reg (argReg i)).toNat + o := by
    rw [hAd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  -- a touched byte lies in the output
  have inside : ∀ x, (x - A).toNat < size → x.toNat = A.toNat + (x - A).toNat := by
    intro x hx
    have : A.toNat + size ≤ 2 ^ 64 := by omega
    bv_omega
  refine ⟨M.ssize, fun o' ho' => ?_, fun h => (by cases h), fun _ x hx => ?_, fun j d hd q hq => ?_⟩
  · have hnt : ¬ ((R.at_ o' - A).toNat < size) := by
      intro ht
      have := inside _ ht
      rw [R.at_toNat RO ho'] at this
      unfold Apart at ap; omega
    simp only [Mem.write, hnt, if_false, not_false_eq_true, and_true]
    exact M.stk o' ho'
  · by_cases ht : (x - A).toNat < size
    · simp only [Mem.write, ht, if_true, not_true_eq_false, and_false, false_implies, not_false_eq_true, true_and, and_true]
      intro _
      rw [Abi.byteOf_cell wH, Abi.byteOf_cell wP, hw]
    · simp only [Mem.write, ht, if_false, not_false_eq_true, and_true]
      cases hwr : wrote
      · obtain ⟨e1, e2, e3⟩ := M.out1 hwr x hx
        refine ⟨fun hth => ?_, fun hth => ?_⟩
        · have none : ∀ τ, τ < k → ¬ (R.Sh x ∧ R.a τ x ≠ none) := fun τ hτ h => hth (e3.2 ⟨τ, hτ, h⟩)
          have hc := seen_const R none
          rw [e1, e2, Run.m, hc _ (Nat.le_refl _), hc _ (hmark hwr x)]
        · obtain ⟨τ, -, h⟩ := e3.1 hth; exact h.1
      · exact M.out2 hwr x hx
  · have hnt : ¬ ((R.env.sym (.data j) + BitVec.ofNat 64 q - A).toNat < size) := by
      intro ht
      have := inside _ ht
      obtain ⟨d1, -, d3⟩ := RO.data j d hd
      have := d3 i a ha hout
      have ht2 : (R.env.sym (.data j) + BitVec.ofNat 64 q).toNat = (R.env.sym (.data j)).toNat + q := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
      unfold Apart at this; omega
    simp only [Mem.write, hnt, if_false]; exact M.data j d hd q hq


/-! ## Inputs and their marks -/

theorem countP_zipIdx_one {α} (p : α × Nat → Bool) : ∀ (l : List α) (k j : Nat) (b : α),
    l[j]? = some b → p (b, k + j) = true → 1 ≤ (l.zipIdx k).countP p
  | [], _, _, _, h, _ => by simp at h
  | c :: r, k, 0, b, hj, pb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    rw [List.zipIdx_cons, List.countP_cons]; simp only [Nat.add_zero] at pb; rw [if_pos pb]; omega
  | c :: r, k, j + 1, b, hj, pb => by
    rw [List.getElem?_cons_succ] at hj
    rw [List.zipIdx_cons, List.countP_cons]
    have := countP_zipIdx_one p r (k + 1) j b hj (by rw [show k + 1 + j = k + (j + 1) by omega]; exact pb)
    omega

theorem countP_zipIdx_two {α} (p : α × Nat → Bool) : ∀ (l : List α) (k i j : Nat) (a b : α), i < j →
    l[i]? = some a → l[j]? = some b → p (a, k + i) = true → p (b, k + j) = true → 2 ≤ (l.zipIdx k).countP p
  | [], _, _, _, _, _, _, h, _, _, _ => by simp at h
  | c :: r, k, 0, j, a, b, hij, hi, hj, pa, pb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    rw [List.zipIdx_cons, List.countP_cons]; simp only [Nat.add_zero] at pa; rw [if_pos pa]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hj
    have := countP_zipIdx_one p r (k + 1) j' b hj (by rw [show k + 1 + j' = k + (j' + 1) by omega]; exact pb)
    omega
  | c :: r, k, i + 1, j, a, b, hij, hi, hj, pa, pb => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hi hj
    rw [List.zipIdx_cons, List.countP_cons]
    have := countP_zipIdx_two p r (k + 1) i j' a b (by omega) hi hj
      (by rw [show k + 1 + i = k + (i + 1) by omega]; exact pa) (by rw [show k + 1 + j' = k + (j' + 1) by omega]; exact pb)
    omega

theorem holders_two {g : Sig} {reg : Loc → W} {out : Bool} {x : W} {i j : Nat} {a b : Arg} (hi : g.args[i]? = some a)
    (hj : g.args[j]? = some b) (hij : i ≠ j) (ha : a.out = out) (hb : b.out = out)
    (wa : Within x (reg (argReg i)) a.size) (wb : Within x (reg (argReg j)) b.size) : 2 ≤ g.holders reg out x := by
  unfold Sig.holders
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact countP_zipIdx_two _ _ 0 i j a b h hi hj (by simp [ha, wa]) (by simp [hb, wb])
  · exact countP_zipIdx_two _ _ 0 j i b a h hj hi (by simp [hb, wb]) (by simp [ha, wa])

theorem mark_eq {R : Run} {x : W} {i : Nat} {a : Arg} (ha : R.g.args[i]? = some a) (hin : a.out = false)
    (hw : Within x (R.s.reg (argReg i)) a.size) (h1 : R.g.holders R.s.reg false x ≤ 1) :
    R.mark x = (R.T.getD i #[]).getD (x - R.s.reg (argReg i)).toNat 0 := by
  unfold Run.mark
  split
  · rename_i e he
    have hp := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    by_cases e2 : e.2 = i
    · rw [e2]
    · exact absurd (holders_two hm ha e2 hp.1 hin hp.2 hw) (by omega)
  · rename_i hn
    have := List.find?_eq_none.1 hn (a, i) (List.mem_zipIdx_iff_getElem?.2 ha)
    simp [hin, hw] at this



/-! ## Accesses -/

theorem ldR_nil (X : Ctx) : LdR X #[] (fun _ => 0) (fun _ => 0) := fun _ => ⟨rfl, rfl⟩

theorem addr_of {C : Cfg} {X : Ctx} (K : C.Ok X) {S : St} {r r' : Loc → W} (hr : RegsR X S.regs r r') {x : Access} {b : Base} {o : W}
    (hv : evalV C S.pc S.regs #[] x.addr = .p b o) :
    x.addr.eval X.env.sym (X.env.sym (.code (S.pc + 1))) r (fun _ => 0) = X.β b + o ∧
      x.addr.eval X.env.sym (X.env.sym (.code (S.pc + 1))) r' (fun _ => 0) = X.β b + o := by
  have := evalV_sound (i := S.pc) K hr (ldR_nil X) x.addr
  rw [hv] at this
  exact ⟨this.1, this.2.trans this.1⟩

theorem stores_R {C : Cfg} {X : Ctx} {S : St} {x : Access} {ld : Array V} {evP evH : E → W}
    (hev : ∀ e, V.R X (evalV C S.pc S.regs ld e) (evP e) (evH e)) :
    ∀ j, V.R X ((storesV C S x ld).getD j (.c 0)) ((x.store.map evP).getD j 0) ((x.store.map evH).getD j 0) := by
  intro j
  simp only [storesV, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.store[j]? with
  | none => exact ⟨rfl, rfl⟩
  | some e => exact hev e

theorem stores_eq {C : Cfg} {X : Ctx} {S : St} {x : Access} {ld : Array V} {evP evH : E → W}
    (hev : ∀ e, V.R X (evalV C S.pc S.regs ld e) (evP e) (evH e)) (hj : (storesV C S x ld).all (!·.isJunk) = true) :
    ∀ j, (x.store.map evH).getD j 0 = (x.store.map evP).getD j 0 := by
  intro j
  simp only [storesV, List.all_map, List.all_eq_true, Function.comp_apply, Bool.not_eq_true'] at hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hs : x.store[j]? with
  | none => rfl
  | some e => exact (hev e).eq (hj e (List.mem_of_getElem? hs))


def ldOf (m : Mem) (A : W) (x : Access) : Nat → W := if x.load then m.word A x.size else fun _ => 0
def memOf (m : Mem) (A : W) (x : Access) (ev : E → W) : Mem := if x.store.isEmpty then m else m.write A x.size (x.store.map ev)
def touchOf (A : W) (x : Access) (y : W) : Prop := x.store.isEmpty = false ∧ (y - A).toNat < x.size

/-- The lowest byte of the stack touched, as the watched run keeps it. -/
def lowOf (R : Run) (low : Nat) (A : W) (x : Access) (i : Instr) : Nat :=
  if (0 < x.size ∧ Within A R.F R.g.stack) ∧ i.mask = 0 then min (R.F.toNat + low) A.toNat else R.F.toNat + low

theorem MemInv.congr {R : Run} {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th th' : W → Prop}
    (M : MemInv R stk wrote k mP mH th) (e : ∀ y, th y ↔ th' y) : MemInv R stk wrote k mP mH th' := by
  have : th = th' := funext fun y => propext (e y)
  subst this; exact M

theorem accStk_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) {S : St} {sp : Nat} {i : Instr} {x : Access} {o : W}
    {ld : Array V} {stk' : Array Cell} {marks' : Array (Array Nat)} {wrote' : Bool} {low' : Nat}
    (h : accStk C S sp i x o = some (ld, stk', marks', wrote', low')) {mP mH : Mem} {th : W → Prop}
    (M : MemInv R S.stk S.wrote (S.t + 1) mP mH th) (hlow : S.low ≤ R.g.stack) :
    LdR R.X ld (ldOf mP (R.F + o) x) (ldOf mH (R.F + o) x) ∧
      (∀ evP evH, (∀ e, V.R R.X (evalV C S.pc S.regs ld e) (evP e) (evH e)) →
        MemInv R stk' wrote' (S.t + 1) (memOf mP (R.F + o) x evP) (memOf mH (R.F + o) x evH)
          (fun y => th y ∧ ¬ touchOf (R.F + o) x y)) ∧
      lowOf R S.low (R.F + o) x i = R.F.toNat + low' ∧
      (0 < x.size ∧ Within (R.F + o) R.F R.g.stack → R.F.toNat + S.low ≤ (R.F + o).toNat + pageSize) ∧
      low' ≤ R.g.stack ∧ marks' = S.marks ∧ wrote' = S.wrote := by
  have hg : C.g.stack = R.g.stack := by rw [FC.g]
  unfold accStk at h
  rw [hg] at h
  by_cases hc : o.toNat + x.size ≤ (if x.store.isEmpty then R.g.stack + 8 else R.g.stack) ∧ o.toNat < R.g.stack + 8 ∧
      redLine sp ≤ o.toNat ∧ (0 < x.size → o.toNat < R.g.stack → S.low ≤ o.toNat + pageSize)
  · rw [if_pos hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    have room := RO.room
    obtain ⟨h1, h0, h2, h3⟩ := hc
    have hos : o.toNat + x.size ≤ R.g.stack + 8 := by
      by_cases hE : x.store.isEmpty = true
      · rw [if_pos hE] at h1; exact h1
      · rw [if_neg hE] at h1; omega
    have hat : R.F + o = R.at_ o.toNat := by unfold Run.at_; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have cells : ∀ q, q < x.size → Cell.R R.X (S.stk.getD (o.toNat + q) .junk) (mP (R.F + o + BitVec.ofNat 64 q))
        (mH (R.F + o + BitVec.ofNat 64 q)) (th (R.F + o + BitVec.ofNat 64 q)) := by
      intro q hq
      rw [hat, Run.at_, Abi.add_ofNat]
      exact M.stk _ (by omega)
    have hA : (R.F + o).toNat = R.F.toNat + o.toNat := by rw [hat]; exact R.at_toNat RO (by omega)
    have hwith : Within (R.F + o) R.F R.g.stack ↔ o.toNat < R.g.stack := by
      unfold Within; rw [hA]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · unfold ldOf
      by_cases hl : x.load = true
      · simp only [hl, if_true]; exact loadStk_sound cells
      · simp only [hl, Bool.false_eq_true, if_false]; exact ldR_nil _
    · intro evP evH hev
      unfold memOf
      by_cases he : x.store.isEmpty = true
      · simp only [he, if_true]
        exact M.congr (fun y => by simp [touchOf, he])
      · simp only [he, Bool.false_eq_true, if_false]
        have hs : o.toNat + x.size ≤ R.g.stack := by simpa [he] using h1
        have := stack_store RO M hs (stores_R (x := x) hev)
        rw [← hat] at this
        exact this.congr (fun y => by simp only [touchOf, he, Bool.false_eq_true, false_and, and_false]; simp [he])
    · unfold lowOf
      by_cases hc : 0 < x.size ∧ i.mask = 0 ∧ o.toNat < R.g.stack
      · rw [if_pos ⟨⟨hc.1, hwith.2 hc.2.2⟩, hc.2.1⟩, if_pos hc, hA]; omega
      · rw [if_neg (fun h => hc ⟨h.1.1, h.2, hwith.1 h.1.2⟩), if_neg hc]
    · intro hc
      rw [hA]; have := h3 hc.1 (hwith.1 hc.2); omega
    · by_cases hc : 0 < x.size ∧ i.mask = 0 ∧ o.toNat < R.g.stack
      · rw [if_pos hc]; omega
      · rw [if_neg hc]; exact hlow
  · rw [if_neg hc] at h; cases h


theorem data_fits {R : Run} {C : Cfg} (FC : Fits C R) (j : Nat) : C.data[j]? = R.p.data[j]? := by
  rw [FC.data]; simp

theorem args_fits {R : Run} {C : Cfg} (FC : Fits C R) (i : Nat) : C.g.args[i]? = R.g.args[i]? := by
  rw [FC.g]

theorem off_add (B : W) (o : W) (q : Nat) : B + o + BitVec.ofNat 64 q = B + BitVec.ofNat 64 (o.toNat + q) := by
  rw [BitVec.add_assoc]; congr 1; bv_omega

/-- A byte of a data block lies outside the stack. -/
theorem data_outside {R : Run} (RO : R.Ok) {j : Nat} {d : Data} (hd : R.p.data[j]? = some d) {q : Nat} (hq : q < d.size) :
    ¬ R.OnStk (R.env.sym (.data j) + BitVec.ofNat 64 q) ∧ ¬ R.Sh (R.env.sym (.data j) + BitVec.ofNat 64 q) := by
  obtain ⟨d1, d2, -⟩ := RO.data j d hd
  have room := RO.room
  have ht : (R.env.sym (.data j) + BitVec.ofNat 64 q).toNat = (R.env.sym (.data j)).toNat + q := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  have hin : InData R.env R.p (R.env.sym (.data j) + BitVec.ofNat 64 q) := ⟨j, d, hd, by unfold Within; omega⟩
  refine ⟨fun h => ?_, fun h => h.2.1 hin⟩
  unfold Run.OnStk Within at h
  unfold Apart at d2
  rw [ht] at h
  by_cases hs : (R.env.sym (.data j)).toNat + q < R.F.toNat + R.g.stack
  · omega
  · apply RO.ret _ _ hin
    rw [RO.hrsp]; unfold Within; rw [R.at_toNat RO (by omega), ht]; omega

theorem accDat_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) {S : St} {i : Instr} {x : Access} {j : Nat} {o : W}
    {ld : Array V} {stk' : Array Cell} {marks' : Array (Array Nat)} {wrote' : Bool} {low' : Nat}
    (h : accDat C S x j o = some (ld, stk', marks', wrote', low')) {mP mH : Mem} {th : W → Prop}
    (M : MemInv R S.stk S.wrote (S.t + 1) mP mH th) (hlow : S.low ≤ R.g.stack) :
    LdR R.X ld (ldOf mP (R.env.sym (.data j) + o) x) (ldOf mH (R.env.sym (.data j) + o) x) ∧
      (∀ evP evH, (∀ e, V.R R.X (evalV C S.pc S.regs ld e) (evP e) (evH e)) →
        MemInv R stk' wrote' (S.t + 1) (memOf mP (R.env.sym (.data j) + o) x evP) (memOf mH (R.env.sym (.data j) + o) x evH)
          (fun y => th y ∧ ¬ touchOf (R.env.sym (.data j) + o) x y)) ∧
      lowOf R S.low (R.env.sym (.data j) + o) x i = R.F.toNat + low' ∧
      (0 < x.size ∧ Within (R.env.sym (.data j) + o) R.F R.g.stack → R.F.toNat + S.low ≤ (R.env.sym (.data j) + o).toNat + pageSize) ∧
      low' ≤ R.g.stack ∧ marks' = S.marks ∧ wrote' = S.wrote := by
  unfold accDat at h
  rw [data_fits FC] at h
  cases hd : R.p.data[j]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    by_cases hc : x.store = [] ∧ x.load = true ∧ o.toNat + x.size ≤ d.size
    · rw [if_pos hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hs, hl, hsz⟩ := hc
      have hE : x.store.isEmpty = true := by simp [hs]
      have bytes : ∀ q, q < x.size → mP (R.env.sym (.data j) + o + BitVec.ofNat 64 q) = byteOf d.words (o.toNat + q) ∧
          mH (R.env.sym (.data j) + o + BitVec.ofNat 64 q) = byteOf d.words (o.toNat + q) := by
        intro q hq
        rw [off_add]
        have hP := M.data j d hd (o.toNat + q) (by omega)
        obtain ⟨n1, n2⟩ := data_outside RO hd (q := o.toNat + q) (by omega)
        exact ⟨hP, (M.closed n1 n2).trans hP⟩
      have nolow : ¬ (0 < x.size ∧ Within (R.env.sym (.data j) + o) R.F R.g.stack) := by
        rintro ⟨h1, h2⟩
        have := (data_outside RO hd (q := o.toNat) (by omega)).1
        apply this
        rw [show R.env.sym (.data j) + BitVec.ofNat 64 o.toNat = R.env.sym (.data j) + o by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
        unfold Run.OnStk Within at *; omega
      refine ⟨?_, fun evP evH _ => ?_, ?_, ?_, hlow, rfl, rfl⟩
      · unfold ldOf; simp only [hl, if_true]; exact loadData_sound bytes
      · unfold memOf; simp only [hE, if_true]; exact M.congr (fun y => by simp [touchOf, hE])
      · unfold lowOf; rw [if_neg (fun h => nolow h.1)]
      · intro h; exact absurd h nolow
    · rw [if_neg hc] at h; cases h


theorem sames_sound {X : Ctx} {mP mH : Mem} {A : W} {size : Nat}
    (h : ∀ q, q < size → mH (A + BitVec.ofNat 64 q) = mP (A + BitVec.ofNat 64 q)) :
    LdR X (sames size) (mP.word A size) (mH.word A size) := by
  intro k
  unfold sames
  by_cases hk : k < (size + 7) / 8
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_pos hk]
    show _ = _
    simp only [Mem.word]
    congr 1
    apply Abi.readNat_congr
    intro j hj
    rw [Abi.add_ofNat]
    exact h (8 * k + j) (by omega)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_neg hk]
    have : min 8 (size - 8 * k) = 0 := by omega
    simp only [Mem.word, this, Mem.readNat, Option.getD_none]
    exact ⟨rfl, rfl⟩

theorem arg_byte {R : Run} (RO : R.Ok) {i : Nat} {a : Arg} (ha : R.g.args[i]? = some a) {q : Nat} (hq : q < a.size) :
    ((R.s.reg (argReg i) + BitVec.ofNat 64 q) - R.s.reg (argReg i)).toNat = q ∧
      Within (R.s.reg (argReg i) + BitVec.ofNat 64 q) (R.s.reg (argReg i)) a.size ∧
      (R.s.reg (argReg i) + BitVec.ofNat 64 q).toNat = (R.s.reg (argReg i)).toNat + q := by
  obtain ⟨aw, -⟩ := RO.args i a ha
  have ht : (R.s.reg (argReg i) + BitVec.ofNat 64 q).toNat = (R.s.reg (argReg i)).toNat + q := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  refine ⟨?_, ?_, ht⟩
  · rw [BitVec.toNat_sub, ht]; omega
  · unfold Within; rw [ht]; omega

/-- A byte of an argument on the stack lies in the slot of the return address. -/
theorem arg_on_stack {R : Run} (RO : R.Ok) {i : Nat} {a : Arg} (ha : R.g.args[i]? = some a) {q : Nat} (hq : q < a.size)
    (hon : R.OnStk (R.s.reg (argReg i) + BitVec.ofNat 64 q)) :
    a.out = false ∧ ∃ j, j < 8 ∧ R.s.reg (argReg i) + BitVec.ofNat 64 q = R.at_ (R.g.stack + j) := by
  obtain ⟨-, ap⟩ := RO.args i a ha
  obtain ⟨-, -, ht⟩ := arg_byte RO ha hq
  obtain ⟨o, ho, he⟩ := R.onStk_cases RO hon
  have e2 := R.at_toNat RO ho
  rw [← he, ht] at e2
  unfold Apart at ap
  cases hout : a.out
  · simp only [hout, Bool.false_eq_true, if_false, Nat.add_zero] at ap
    refine ⟨rfl, o - R.g.stack, by omega, ?_⟩
    rw [he]; congr 1; omega
  · simp only [hout, if_true] at ap; omega

theorem markAll_getD (ms : Array (Array Nat)) (i o size v i' o' : Nat) (hi : i < ms.size) (hs : o + size ≤ (ms.getD i #[]).size) :
    ((markAll ms i o size v).getD i' #[]).getD o' 0 =
      if i' = i ∧ o ≤ o' ∧ o' < o + size then v else (ms.getD i' #[]).getD o' 0 := by
  unfold markAll
  rw [getD_modify]
  by_cases e : i = i'
  · subst e
    simp only [hi, and_self, if_true]
    rw [foldl_set_getD _ _ _ _ _ _ hs]
    by_cases h2 : o ≤ o' ∧ o' < o + size <;> simp [h2]
  · simp [e, show ¬ i' = i from fun h => e h.symm]

theorem markAll_size (ms : Array (Array Nat)) (i o size v i' : Nat) :
    ((markAll ms i o size v).getD i' #[]).size = (ms.getD i' #[]).size ∧ (markAll ms i o size v).size = ms.size := by
  unfold markAll
  constructor
  · rw [getD_modify]
    split
    · exact foldl_set_size _ _ _ _
    · rfl
  · exact Array.size_modify


theorem arg_not_shared {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (hon : C.once = false) {i : Nat} {a : Arg}
    (ha : R.g.args[i]? = some a) {q : Nat} (hq : q < a.size) : ¬ R.Sh (R.s.reg (argReg i) + BitVec.ofNat 64 q) := by
  intro hs
  have hal : R.g.alias = false := by rw [← FC.once]; exact hon
  have h0 := hs.2.2.2.2 hal a.out
  obtain ⟨-, hw, -⟩ := arg_byte RO ha hq
  have := countP_zipIdx_one (fun e => e.1.out == a.out && decide (Within (R.s.reg (argReg i) + BitVec.ofNat 64 q)
    (R.s.reg (argReg e.2)) e.1.size)) R.g.args 0 i a ha (by simp [hw])
  unfold Sig.holders at h0
  omega

theorem arg_lowOf {R : Run} (RO : R.Ok) {i : Nat} {a : Arg} (ha : R.g.args[i]? = some a) {o : W} {x : Access}
    (hs : o.toNat + x.size ≤ a.size) : ¬ (0 < x.size ∧ Within (R.s.reg (argReg i) + o) R.F R.g.stack) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, ap⟩ := RO.args i a ha
  have := arg_byte RO ha (q := o.toNat) (by omega)
  rw [show R.s.reg (argReg i) + BitVec.ofNat 64 o.toNat = R.s.reg (argReg i) + o by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  unfold Within at h2; unfold Apart at ap; rw [this.2.2] at h2
  split at ap <;> omega

theorem accArg_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) {S : St} {ins : Instr} {x : Access} {i : Nat} {o : W}
    {ld : Array V} {stk' : Array Cell} {marks' : Array (Array Nat)} {wrote' : Bool} {low' : Nat}
    (h : accArg C S x i o = some (ld, stk', marks', wrote', low')) {mP mH : Mem} {th : W → Prop}
    (M : MemInv R S.stk S.wrote (S.t + 1) mP mH th) (hlow : S.low ≤ R.g.stack)
    (hret : ∀ j, j < 8 → S.stk.getD (R.g.stack + j) .junk = .part .ret 0 j)
    (honce : C.once = false → S.wrote = true)
    (hms : ∀ i a, R.g.args[i]? = some a → i < S.marks.size ∧ (S.marks.getD i #[]).size = a.size)
    (hT : ∀ i' o', (marks'.getD i' #[]).getD o' 0 ≠ 0 → (R.T.getD i' #[]).getD o' 0 = (marks'.getD i' #[]).getD o' 0)
    (hmark : wrote' = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1) :
    LdR R.X ld (ldOf mP (R.s.reg (argReg i) + o) x) (ldOf mH (R.s.reg (argReg i) + o) x) ∧
      (∀ evP evH, (∀ e, V.R R.X (evalV C S.pc S.regs ld e) (evP e) (evH e)) →
        MemInv R stk' wrote' (S.t + 1) (memOf mP (R.s.reg (argReg i) + o) x evP) (memOf mH (R.s.reg (argReg i) + o) x evH)
          (fun y => th y ∧ ¬ touchOf (R.s.reg (argReg i) + o) x y)) ∧
      lowOf R S.low (R.s.reg (argReg i) + o) x ins = R.F.toNat + low' ∧
      (0 < x.size ∧ Within (R.s.reg (argReg i) + o) R.F R.g.stack → R.F.toNat + S.low ≤ (R.s.reg (argReg i) + o).toNat + pageSize) ∧
      low' ≤ R.g.stack ∧ stk' = S.stk ∧
      (marks' = S.marks ∨ ∃ v, v ≤ S.t + 1 ∧ marks' = markAll S.marks i o.toNat x.size v) ∧
      (S.wrote = true → wrote' = true) ∧ (C.once = false → wrote' = S.wrote) := by
  unfold accArg at h
  rw [args_fits FC] at h
  cases ha : R.g.args[i]? with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    simp only at h
    by_cases hc : o.toNat + x.size ≤ a.size ∧ 0 < x.size
    · rw [if_pos hc] at h
      obtain ⟨hos, hsz⟩ := hc
      have hno := arg_lowOf RO ha hos
      have hlo : ∀ low, lowOf R low (R.s.reg (argReg i) + o) x ins = R.F.toNat + low := fun low => by
        unfold lowOf; rw [if_neg (fun h => hno h.1)]
      -- the bytes of the access
      have byteAt : ∀ q, q < x.size → R.s.reg (argReg i) + o + BitVec.ofNat 64 q = R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q) :=
        fun q _ => off_add _ _ _
      have closedOrRet : ∀ q, q < x.size → ¬ R.Sh (R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q)) →
          mH (R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q)) = mP (R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q)) := by
        intro q hq hns
        by_cases hon : R.OnStk (R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q))
        · obtain ⟨-, j, hj, he⟩ := arg_on_stack RO ha (q := o.toNat + q) (by omega) hon
          rw [he]; exact M.ret hret hj
        · exact M.closed hon hns
      by_cases hon : C.once = false
      · rw [if_pos hon] at h
        have hw := honce hon
        by_cases hc2 : (storesV C S x (if x.load then sames x.size else #[])).all (!·.isJunk) = true ∧ (x.store ≠ [] → a.out = true)
        · rw [if_pos hc2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨?_, fun evP evH hev => ?_, hlo S.low, fun h => absurd h hno, hlow, rfl, .inl rfl, id, fun _ => rfl⟩
          · unfold ldOf
            by_cases hl : x.load = true
            · simp only [hl, if_true]
              exact sames_sound fun q hq => by rw [byteAt q hq]; exact closedOrRet q hq (arg_not_shared RO FC hon ha (by omega))
            · simp only [hl, Bool.false_eq_true, if_false]; exact ldR_nil _
          · unfold memOf
            by_cases he : x.store.isEmpty = true
            · simp only [he, if_true]; exact M.congr (fun y => by simp [touchOf, he])
            · simp only [he, Bool.false_eq_true, if_false]
              have hne : x.store ≠ [] := by simpa using he
              have := out_store RO M ha (hc2.2 hne) hos hsz (stores_eq hev hc2.1) (fun h => by rw [hw] at h; cases h)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
              rw [hw]
              have he' : x.store.isEmpty = false := by simpa using he
              exact this.congr (fun y => by simp only [touchOf, he', true_and])
        · rw [if_neg hc2] at h; cases h
      · rw [if_neg hon] at h
        have hon' : C.once = true := by simpa using hon
        by_cases hout : a.out = true
        · rw [if_pos hout] at h
          by_cases hc3 : x.store ≠ [] ∧ x.load = false ∧ (storesV C S x #[]).all (!·.isJunk) = true ∧
              allZero S.marks i o.toNat x.size = true
          · rw [if_pos hc3] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hne, hl, hj, -⟩ := hc3
            refine ⟨?_, fun evP evH hev => ?_, hlo S.low, fun h => absurd h hno, hlow, rfl, .inr ⟨1, by omega, rfl⟩, fun _ => rfl,
              fun h => absurd h hon⟩
            · unfold ldOf; simp only [hl, Bool.false_eq_true, if_false]; exact ldR_nil _
            · unfold memOf
              have he : x.store.isEmpty = false := by simpa using hne
              simp only [he, Bool.false_eq_true, if_false]
              have := out_store RO M ha hout hos hsz (stores_eq hev hj) (hmark rfl)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
              exact this.congr (fun y => by simp only [touchOf, he, true_and])
          · rw [if_neg hc3] at h; cases h
        · rw [if_neg hout] at h
          by_cases hc4 : x.store = [] ∧ x.load = true ∧ S.wrote = false ∧ allZero S.marks i o.toNat x.size = true
          · rw [if_pos hc4] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hs, hl, hwr, hz⟩ := hc4
            have hE : x.store.isEmpty = true := by simp [hs]
            have hin : a.out = false := by simpa using hout
            refine ⟨?_, fun evP evH _ => ?_, hlo S.low, fun h => absurd h hno, hlow, rfl, .inr ⟨S.t + 1, Nat.le_refl _, rfl⟩, id,
              fun h => absurd h hon⟩
            · unfold ldOf; simp only [hl, if_true]
              refine sames_sound fun q hq => ?_
              rw [byteAt q hq]
              by_cases hsh : R.Sh (R.s.reg (argReg i) + BitVec.ofNat 64 (o.toNat + q))
              · have hon2 := hsh.1
                obtain ⟨e1, e2, -⟩ := M.out1 hwr _ hon2
                obtain ⟨hi, hsize⟩ := hms i a ha
                have hm := markAll_getD S.marks i o.toNat x.size (S.t + 1) i (o.toNat + q) hi (by rw [hsize]; exact hos)
                rw [if_pos ⟨rfl, by omega, by omega⟩] at hm
                have hT' := hT i (o.toNat + q) (by rw [hm]; omega)
                rw [hm] at hT'
                obtain ⟨hb1, hb2, -⟩ := arg_byte RO ha (q := o.toNat + q) (by omega)
                have hmk := mark_eq ha hin hb2 hsh.2.2.2.1
                rw [hb1, hT'] at hmk
                rw [e1, e2, Run.m, hmk]
              · exact closedOrRet q hq hsh
            · unfold memOf; simp only [hE, if_true]; exact M.congr (fun y => by simp [touchOf, hE])
          · rw [if_neg hc4] at h; cases h
    · rw [if_neg hc] at h; cases h


/-! ## One access, whichever its base -/

theorem access_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) {S : St} {sp : Nat} {ins : Instr}
    {acc : Option Access} {ld : Array V} {stk' : Array Cell} {marks' : Array (Array Nat)} {wrote' : Bool} {low' : Nat}
    (h : access C S sp ins acc = some (ld, stk', marks', wrote', low')) {sP sH : State} (hr : RegsR R.X S.regs sP.reg sH.reg)
    {th : W → Prop} (M : MemInv R S.stk S.wrote (S.t + 1) sP.mem sH.mem th) (hlow : S.low ≤ R.g.stack)
    (hret : ∀ j, j < 8 → S.stk.getD (R.g.stack + j) .junk = .part .ret 0 j)
    (honce : C.once = false → S.wrote = true)
    (hms : ∀ i a, R.g.args[i]? = some a → i < S.marks.size ∧ (S.marks.getD i #[]).size = a.size)
    (hT : ∀ i' o', (marks'.getD i' #[]).getD o' 0 ≠ 0 → (R.T.getD i' #[]).getD o' 0 = (marks'.getD i' #[]).getD o' 0)
    (hmark : wrote' = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1) :
    ∃ A, Sym.accAddr R.env.sym (R.env.sym (.code (S.pc + 1))) sP acc = A ∧
      Sym.accAddr R.env.sym (R.env.sym (.code (S.pc + 1))) sH acc = A ∧
      LdR R.X ld (Sym.accLd sP A acc) (Sym.accLd sH A acc) ∧
      (∀ evP evH, (∀ e, V.R R.X (evalV C S.pc S.regs ld e) (evP e) (evH e)) →
        MemInv R stk' wrote' (S.t + 1) (Sym.accMem sP A evP acc) (Sym.accMem sH A evH acc)
          (fun y => th y ∧ ¬ ((Sym.accEvent 0 A [] acc).isStore = true ∧ (Sym.accEvent 0 A [] acc).touches y = true))) ∧
      (if (0 < (Sym.accEvent 0 A [] acc).size ∧ Within (Sym.accEvent 0 A [] acc).addr R.F R.g.stack) ∧ ins.mask = 0
        then min (R.F.toNat + S.low) (Sym.accEvent 0 A [] acc).addr.toNat else R.F.toNat + S.low) = R.F.toNat + low' ∧
      (0 < (Sym.accEvent 0 A [] acc).size ∧ Within (Sym.accEvent 0 A [] acc).addr R.F R.g.stack →
        R.F.toNat + S.low ≤ (Sym.accEvent 0 A [] acc).addr.toNat + pageSize) ∧ low' ≤ R.g.stack ∧
      (marks' = S.marks ∨ ∃ i o size v, v ≤ S.t + 1 ∧ marks' = markAll S.marks i o size v) ∧
      (S.wrote = true → wrote' = true) ∧ (C.once = false → wrote' = S.wrote) ∧
      (stk' = S.stk ∨ ∃ o size ws, stk' = storeStk S.stk o size ws ∧ o + size ≤ R.g.stack ∧ redLine sp ≤ o) := by
  cases acc with
  | none =>
    simp only [access, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨0, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => M.congr (fun y => by simp [Sym.accEvent]), ?_,
      fun h => absurd h.1 (Nat.lt_irrefl 0), hlow, .inl rfl, id, fun _ => rfl, .inl rfl⟩
    simp [Sym.accEvent]
  | some x =>
    simp only [access] at h
    have tEq : ∀ A y, ((Sym.accEvent 0 A [] (some x)).isStore = true ∧ (Sym.accEvent 0 A [] (some x)).touches y = true) ↔
        touchOf A x y := by
      intro A y
      simp only [Sym.accEvent, Event.touches, touchOf, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true]
      exact ⟨fun h => ⟨h.1, of_decide_eq_true h.2⟩, fun h => ⟨h.1, decide_eq_true h.2⟩⟩
    have lowEq : ∀ A, (if (0 < (Sym.accEvent 0 A [] (some x)).size ∧ Within (Sym.accEvent 0 A [] (some x)).addr R.F R.g.stack) ∧ ins.mask = 0
        then min (R.F.toNat + S.low) (Sym.accEvent 0 A [] (some x)).addr.toNat else R.F.toNat + S.low) = lowOf R S.low A x ins := by
      intro A; rfl
    split at h
    · rename_i o hv
      obtain ⟨a1, a2⟩ := addr_of K hr hv
      obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := accStk_sound RO FC h M hlow
      refine ⟨R.F + o, a1, a2, l1, fun evP evH hev => (l2 evP evH hev).congr (fun y => by rw [tEq]), by rw [lowEq]; exact l3,
        l4, l5, .inl l6, fun hw => by rw [l7]; exact hw, fun _ => l7, ?_⟩
      unfold accStk at h
      by_cases hc : o.toNat + x.size ≤ (if x.store.isEmpty then C.g.stack + 8 else C.g.stack) ∧ o.toNat < C.g.stack + 8 ∧
          redLine sp ≤ o.toNat ∧ (0 < x.size → o.toNat < C.g.stack → S.low ≤ o.toNat + pageSize)
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -, -, -⟩ := h
        by_cases he : x.store.isEmpty = true
        · exact .inl (by simp [he])
        · refine .inr ⟨o.toNat, x.size, storesV C S x (if x.load then loadStk S.stk o.toNat x.size else #[]), by rw [if_neg he], ?_⟩
          have := hc.1; rw [if_neg he, FC.g] at this; exact ⟨this, hc.2.2.1⟩
      · rw [if_neg hc] at h; cases h
    · rename_i j o hv
      obtain ⟨a1, a2⟩ := addr_of K hr hv
      obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := accDat_sound RO FC h M hlow
      refine ⟨R.env.sym (.data j) + o, a1, a2, l1, fun evP evH hev => (l2 evP evH hev).congr (fun y => by rw [tEq]),
        by rw [lowEq]; exact l3, l4, l5, .inl l6, fun hw => by rw [l7]; exact hw, fun _ => l7, .inl ?_⟩
      unfold accDat at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
        · cases h
      · cases h
    · rename_i i o hv
      obtain ⟨a1, a2⟩ := addr_of K hr hv
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := accArg_sound RO FC h M hlow hret honce hms hT hmark
      refine ⟨R.s.reg (argReg i) + o, a1, a2, l1, fun evP evH hev => (l2 evP evH hev).congr (fun y => by rw [tEq]),
        by rw [lowEq]; exact l3, l4, l5, ?_, l8, l9, .inl l6⟩
      rcases l7 with e | ⟨v, hv, e⟩
      · exact .inl e
      · exact .inr ⟨i, o.toNat, x.size, v, hv, e⟩
    · cases h


/-! ## The invariant -/

structure Inv (R : Run) (C : Cfg) (S : St) (P H : State) (w : Watch) : Prop where
  rsize : S.regs.size = Loc.count
  regs : RegsR R.X S.regs P.reg H.reg
  mem : MemInv R S.stk S.wrote S.t P.mem H.mem w.theirs
  retc : ∀ j, j < 8 → S.stk.getD (R.g.stack + j) .junk = .part .ret 0 j
  calls : w.calls = R.X.calls S.calls ++ (if S.done then [] else [R.X.ret])
  low : w.low = R.F.toNat + S.low
  lowle : S.low ≤ R.g.stack
  wide : w.wide = S.wide
  flags : w.flags = S.flags
  once : C.once = false → S.wrote = true
  msize : ∀ i a, R.g.args[i]? = some a → i < S.marks.size ∧ (S.marks.getD i #[]).size = a.size
  mle : ∀ i o, (S.marks.getD i #[]).getD o 0 ≤ S.t
  live : S.done = false → P.rip = R.env.sym (.code S.pc) ∧ H.rip = P.rip ∧
    ∃ sp, S.sp = some sp ∧ sp ≤ R.g.stack ∧ (∀ o, o + redZone < sp → (S.stk.getD o .junk).firm = false)
  fin : S.done = true → P.rip = R.X.ret ∧ H.rip = R.X.ret ∧ S.calls = [] ∧ S.sp = some (R.g.stack + 8)

theorem redLine_eq (sp : Nat) : redLine sp = sp - redZone := by unfold redLine; rfl

theorem sp_reg {R : Run} {S : St} {P H : State} (hr : RegsR R.X S.regs P.reg H.reg) {sp : Nat} (h : S.sp = some sp) :
    P.reg rsp = R.F + BitVec.ofNat 64 sp ∧ H.reg rsp = P.reg rsp := by
  unfold St.sp at h
  have := hr rsp
  split at h
  · rename_i o ho
    simp only [Option.some.injEq] at h
    rw [ho] at this
    obtain ⟨e1, e2⟩ := this
    rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨e1, e2⟩
  · cases h

theorem MemInv.stale {R : Run} {stk : Array Cell} {wrote : Bool} {k : Nat} {mP mH : Mem} {th : W → Prop}
    (M : MemInv R stk wrote k mP mH th) (lo hi : Nat) : MemInv R (staleFrom stk lo hi) wrote k mP mH th := by
  refine ⟨by rw [staleFrom_size, M.ssize], fun o ho => ?_, M.out1, M.out2, M.data⟩
  rw [staleFrom_getD]
  split
  · exact staleOf_R (M.stk o ho)
  · exact M.stk o ho


/-! ## A step -/

theorem foldl_set_le (o v k : Nat) (hv : v ≤ k) : ∀ (n : Nat) (a : Array Nat), (∀ q, a.getD q 0 ≤ k) →
    ∀ q, ((List.range n).foldl (fun a j => a.set! (o + j) v) a).getD q 0 ≤ k
  | 0, a, h, q => h q
  | n + 1, a, h, q => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_set!]
    split
    · exact hv
    · exact foldl_set_le o v k hv n a h q

theorem markAll_le {ms : Array (Array Nat)} {k : Nat} (h : ∀ i o, (ms.getD i #[]).getD o 0 ≤ k) (i0 o0 size v : Nat)
    (hv : v ≤ k) : ∀ i o, ((markAll ms i0 o0 size v).getD i #[]).getD o 0 ≤ k := by
  intro i o
  unfold markAll
  rw [getD_modify]
  split
  · exact foldl_set_le o0 v k hv size _ (fun q => h i q) o
  · exact h i o

theorem storeStk_outside {stk : Array Cell} {o size : Nat} {ws : List V} {q : Nat} (hs : o + size ≤ stk.size)
    (hq : q < o ∨ o + size ≤ q) : (storeStk stk o size ws).getD q .junk = stk.getD q .junk := by
  rw [storeStk_getD _ _ _ _ _ hs, if_neg (by omega)]

theorem staleOf_firm (c : Cell) : (staleOf c).firm = false := by
  unfold staleOf; split <;> rfl

open Classical in
theorem watch_step_of {env : Env} {p : Program} {g : Sig} {reg u : Loc → W} {a : W → Option Byte} {s : State} {w : Watch}
    {i : Instr} {nx : W} {s' : State} {e : Event} {calls : List W} (hc : env.code s.rip = some (i, nx))
    (hs : Isa.Core.step env u { s with mem := fun x => if g.Open env p reg (s.reg rsp) x ∧ a x ≠ none then (a x).getD 0 else s.mem x } =
      some (s', e))
    (hsh : shadow i nx s'.rip w.calls = some calls)
    (hck : Within (s.reg rsp) (g.floor reg) (g.stack + 1) ∧ w.low ≤ (s.reg rsp).toNat + pageSize ∧
      (0 < e.size ∧ Within e.addr (g.floor reg) g.stack → w.low ≤ e.addr.toNat + pageSize)) :
    w.step env p g reg u a s = some (s', e,
      { calls, low := if (0 < e.size ∧ Within e.addr (g.floor reg) g.stack) ∧ i.mask = 0 then min w.low e.addr.toNat else w.low
        wide := i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall ∧ (w.wide ∨ i.wide)
        flags := !i.zeroes ∧ (w.flags ∨ (sem i).any (·.flags))
        theirs := fun x => ((g.Open env p reg (s.reg rsp) x ∧ a x ≠ none) ∨ w.theirs x) ∧ ¬ (e.isStore ∧ e.touches x) }) := by
  unfold Watch.step
  simp only [hc, hs, hsh]
  rw [if_pos hck]

open Classical in
theorem step_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X)
    {S S' : St} {P H : State} {w : Watch} (I : Inv R C S P H w) (hs : step C S = some S')
    (hT : ∀ i o, (S'.marks.getD i #[]).getD o 0 ≠ 0 → (R.T.getD i #[]).getD o 0 = (S'.marks.getD i #[]).getD o 0)
    (hmark : S'.wrote = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1)
    {u : Loc → W} {P' : State} {e : Event} (hp : Isa.Core.step R.env u P = some (P', e)) :
    ∃ H' w', w.step R.env R.p R.g R.s.reg u (R.a S.t) H = some (H', e, w') ∧ Inv R C S' P' H' w' := by
  obtain ⟨i, μ, sp, r, hc, hsm, hsp, hnd, hspl, hlowc, hcore, haft⟩ := step_spec hs
  obtain ⟨ld, regs1, hacc, hleaks, hsets, hnext, hundef⟩ := stepCore_spec hcore
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := after_spec haft
  obtain ⟨hrip, hHrip, sp0, hsp0, -, hbelow⟩ := I.live hnd
  rw [hsp] at hsp0; cases hsp0
  have hg : C.g = R.g := FC.g
  rw [hg] at hspl
  have hcode : R.p.code[S.pc]? = some i := by rw [FC.code] at hc; simpa using hc
  have hsem : sem i = some μ := by
    rw [FC.sems] at hsm; simp only [Array.getElem?_map, List.getElem?_toArray, hcode, Option.map_some, Option.some.injEq] at hsm
    exact hsm
  have hL := FC.loaded S.pc i hcode
  obtain ⟨hPsp, hHsp⟩ := sp_reg I.regs hsp
  have hat : R.F + BitVec.ofNat 64 sp = R.at_ sp := rfl
  have hPs : μ.step R.env.sym (R.env.sym (.code (S.pc + 1))) u P = some (P', e) := by
    simp only [Isa.Core.step, hrip, hL, hsem] at hp; exact hp
  -- others write
  have M1 := adversary RO I.mem hspl hbelow
  obtain ⟨mH1, hmH1⟩ : ∃ m : Mem, m = fun x => if R.hit S.t sp x then (R.a S.t x).getD 0 else H.mem x := ⟨_, rfl⟩
  rw [← hmH1] at M1
  -- the access
  have hmark' : r.2.2.2.1 = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1 := by rw [← a5]; exact hmark
  have hT' : ∀ i o, (r.2.2.1.getD i #[]).getD o 0 ≠ 0 → (R.T.getD i #[]).getD o 0 = (r.2.2.1.getD i #[]).getD o 0 := by
    rw [← a4]; exact hT
  obtain ⟨A, hAP, hAH, hld, hmem, hlowEq, hlowChk, hlowle, hmks, hwr, hon, hstk⟩ :=
    access_sound RO FC K hacc (sP := P) (sH := { H with mem := mH1 }) I.regs M1 I.lowle I.retc I.once I.msize hT' hmark'
  -- the values of the step
  have hev : ∀ ex, V.R R.X (evalV C S.pc S.regs ld ex)
      (E.eval R.env.sym (R.env.sym (.code (S.pc + 1))) P.reg (Sym.accLd P A μ.acc) ex)
      (E.eval R.env.sym (R.env.sym (.code (S.pc + 1))) H.reg (Sym.accLd { H with mem := mH1 } A μ.acc) ex) :=
    evalV_sound (i := S.pc) K I.regs hld
  rw [Sym.micro_step_eq, hAP] at hPs
  dsimp only at hPs
  split at hPs
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hPs
    obtain ⟨rfl, rfl⟩ := hPs
    -- names
    obtain ⟨nx, hnx⟩ : ∃ nx, nx = R.env.sym (.code (S.pc + 1)) := ⟨_, rfl⟩
    obtain ⟨H1, hH1⟩ : ∃ H1 : State, H1 = { H with mem := mH1 } := ⟨_, rfl⟩
    rw [← hnx] at hL hcond hev hAH ⊢
    rw [← hH1] at hAH hld hmem hev
    obtain ⟨evP, hevP⟩ : ∃ f : E → W, f = E.eval R.env.sym nx P.reg (Sym.accLd P A μ.acc) := ⟨_, rfl⟩
    obtain ⟨evH, hevH⟩ : ∃ f : E → W, f = E.eval R.env.sym nx H.reg (Sym.accLd H1 A μ.acc) := ⟨_, rfl⟩
    rw [← hevP] at hcond ⊢
    have hev' : ∀ ex, V.R R.X (evalV C S.pc S.regs ld ex) (evP ex) (evH ex) := by rw [hevP, hevH]; exact hev
    have nj : ∀ ex, ex ∈ μ.leaks ++ μ.require → evH ex = evP ex := fun ex h => (hev' ex).eq (hleaks ex h)
    have hreq : μ.require.map evH = μ.require.map evP := List.map_congr_left fun ex h => nj ex (List.mem_append_right _ h)
    have hlk : μ.leaks.map evH = μ.leaks.map evP := List.map_congr_left fun ex h => nj ex (List.mem_append_left _ h)
    -- the next instruction
    have hnv := nextV_sound (f := Sym.accLd P A μ.acc) (f' := Sym.accLd H1 A μ.acc) K I.regs hld hnext
    obtain ⟨tgt, t1, t2, t3, t4, t5⟩ : ∃ tgt, Sym.nextRip nx evP μ.next = tgt ∧ Sym.nextRip nx evH μ.next = tgt ∧
        (∀ j, r.2.2.2.2.2.1 = some j → tgt = R.env.sym (.code j)) ∧ (r.2.2.2.2.2.1 = none → tgt = R.X.ret ∧ r.2.2.2.2.2.2 = []) ∧
        shadow i nx tgt (R.X.calls S.calls ++ [R.X.ret]) =
          some (R.X.calls r.2.2.2.2.2.2 ++ (if r.2.2.2.2.2.1 = none then [] else [R.X.ret])) := by
      rw [hevP, hevH, hnx]; exact hnv
    -- the watched state after the step
    refine ⟨⟨setAll H.reg (μ.sets.map (fun q => (q.1, evH q.2)) ++ μ.undef.map (fun l => (l, u l))), Sym.accMem H1 A evH μ.acc,
      Sym.nextRip nx evH μ.next⟩, _, watch_step_of (calls := R.X.calls r.2.2.2.2.2.2 ++
        (if r.2.2.2.2.2.1 = none then [] else [R.X.ret])) (i := i) (nx := nx) ?_ ?_ ?_ ?_, ?_⟩
    · rw [hHrip, hrip]; exact hL
    · have hst : ({ H with mem := fun x => if R.g.Open R.env R.p R.s.reg (H.reg rsp) x ∧ R.a S.t x ≠ none then (R.a S.t x).getD 0 else H.mem x } : State) = H1 := by
        rw [hH1, hmH1, hHsp, hPsp, hat]
        congr 1
        funext x
        by_cases hh : R.g.Open R.env R.p R.s.reg (R.at_ sp) x ∧ R.a S.t x ≠ none
        · rw [if_pos hh, if_pos (show R.hit S.t sp x from hh)]
        · rw [if_neg hh, if_neg (show ¬ R.hit S.t sp x from hh)]
      rw [hst]
      have hH1rip : H1.rip = P.rip := by rw [hH1]; exact hHrip
      simp only [Isa.Core.step, hH1rip, hrip, hL, hsem]
      rw [Sym.micro_step_eq]
      dsimp only
      have hr1 : H1.reg = H.reg := by rw [hH1]
      rw [hAH, hr1, ← hevH, hreq, if_pos hcond, hH1rip, hlk, hrip]
    · rw [t2, I.calls, hnd]; simpa using t5
    · have hF : R.g.floor R.s.reg = R.F := rfl
      have room := RO.room
      rw [hF, hHsp, hPsp, hat, R.at_toNat RO (by omega), I.low]
      refine ⟨by unfold Within; rw [R.at_toNat RO (by omega)]; omega, by omega, ?_⟩
      have : (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).size = (Sym.accEvent 0 A [] μ.acc).size ∧
          (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).addr = (Sym.accEvent 0 A [] μ.acc).addr := by
        cases μ.acc <;> exact ⟨rfl, rfl⟩
      rw [this.1, this.2]; exact hlowChk
    · -- the invariant after the step
      have room := RO.room
      have hsz : C.g.stack = R.g.stack := by rw [hg]
      have evE : ∀ y, ((Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).isStore = true ∧
          (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).touches y = true) ↔
          ((Sym.accEvent 0 A [] μ.acc).isStore = true ∧ (Sym.accEvent 0 A [] μ.acc).touches y = true) := by
        intro y; cases μ.acc <;> exact Iff.rfl
      have evS : (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).size = (Sym.accEvent 0 A [] μ.acc).size ∧
          (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).addr = (Sym.accEvent 0 A [] μ.acc).addr := by
        cases μ.acc <;> exact ⟨rfl, rfl⟩
      have hHr : H.reg rsp = R.at_ sp := by rw [hHsp, hPsp]; rfl
      have hR1 := setsV_sound K I.regs hld μ.sets S.regs regs1 P.reg H.reg hsets I.regs
      have hR2 := undefV_sound u μ.undef regs1 r.1 _ _ hundef hR1
      have hM := hmem evP evH hev'
      -- the cells of the stack that the step leaves alone
      have same_at : ∀ q, (q < redLine sp ∨ R.g.stack ≤ q) → r.2.1.getD q .junk = S.stk.getD q .junk := by
        intro q hq
        rcases hstk with e1 | ⟨o, size, ws, e1, e2, e3⟩
        · rw [e1]
        · rw [e1]; exact storeStk_outside (by rw [I.mem.ssize]; omega) (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [a1, undefV_size _ _ _ hundef, setsV_size _ _ _ hsets]; exact I.rsize
      · rw [a1, Sym.setAll_append, Sym.setAll_append, hevP, hevH, hnx]; exact hR2
      · rw [a3, a5]
        have hM' : MemInv R r.2.1 r.2.2.2.1 (S.t + 1) (Sym.accMem P A evP μ.acc) (Sym.accMem H1 A evH μ.acc)
            (fun y => ((R.g.Open R.env R.p R.s.reg (H.reg rsp) y ∧ R.a S.t y ≠ none) ∨ w.theirs y) ∧
              ¬ ((Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).isStore = true ∧
                (Sym.accEvent P.rip A (μ.leaks.map evP) μ.acc).touches y = true)) :=
          hM.congr (fun y => by rw [evE, hHr]; rfl)
        cases hpc : r.2.2.2.2.2.1 with
        | none => rw [(a11 hpc).2]; exact hM'
        | some j =>
          obtain ⟨sp', -, -, e3⟩ := a12 (by rw [hpc]; exact Option.some_ne_none j)
          rw [e3]; exact hM'.stale _ _
      · intro j hj
        have base : r.2.1.getD (R.g.stack + j) .junk = .part .ret 0 j := by rw [same_at _ (.inr (by omega))]; exact I.retc j hj
        cases hpc : r.2.2.2.2.2.1 with
        | none => rw [(a11 hpc).2]; exact base
        | some j' =>
          obtain ⟨sp', e1, e2, e3⟩ := a12 (by rw [hpc]; exact Option.some_ne_none j')
          rw [e3, staleFrom_getD, if_neg]; · exact base
          rw [redLine_eq, redLine_eq, hsz] at *; omega
      · rw [a6, a10]
        cases hpc : r.2.2.2.2.2.1 <;> simp
      · rw [a7, evS.1, evS.2, I.low]; exact hlowEq
      · rw [a7]; exact hlowle
      · rw [a8, I.wide]; rfl
      · rw [a9, I.flags, hsem]; rfl
      · intro ho; rw [a5, hon ho]; exact I.once ho
      · intro i' a' ha'
        rw [a4]
        rcases hmks with e | ⟨i0, o0, size, v, -, e⟩
        · rw [e]; exact I.msize i' a' ha'
        · rw [e, (markAll_size _ _ _ _ _ _).1, (markAll_size _ _ _ _ _ i').2]; exact I.msize i' a' ha'
      · intro i' o'
        rw [a4, a3]
        rcases hmks with e | ⟨i0, o0, size, v, hv, e⟩
        · rw [e]; exact Nat.le_succ_of_le (I.mle i' o')
        · rw [e]; exact markAll_le (fun i o => Nat.le_succ_of_le (I.mle i o)) _ _ _ _ hv i' o'
      · intro hd
        cases hpc : r.2.2.2.2.2.1 with
        | none => rw [a10, hpc] at hd; cases hd
        | some j =>
          obtain ⟨sp', e1, e2, e3⟩ := a12 (by rw [hpc]; exact Option.some_ne_none j)
          refine ⟨?_, ?_, sp', e1, by rw [← hsz]; exact e2, fun o ho => ?_⟩
          · show Sym.nextRip nx evP μ.next = _
            rw [t1, a2, hpc]; exact t3 j hpc
          · show Sym.nextRip nx evH μ.next = Sym.nextRip nx evP μ.next
            rw [t1, t2]
          · rw [e3, staleFrom_getD]
            split
            · exact staleOf_firm _
            · rename_i hn
              have hlt : o < redLine sp := by
                rw [redLine_eq, redLine_eq] at *
                have : o < R.g.stack + 8 := by omega
                have r2s : r.2.1.size = R.g.stack + 8 := hM.ssize
                rw [r2s] at hn
                omega
              rw [same_at o (.inl hlt)]
              exact hbelow o (by rw [redLine_eq] at hlt; unfold redZone at *; omega)
      · intro hd
        cases hpc : r.2.2.2.2.2.1 with
        | none =>
          obtain ⟨e1, e2⟩ := t4 hpc
          refine ⟨?_, ?_, by rw [a6]; exact e2, by rw [(a11 hpc).1, hsz]⟩
          · show Sym.nextRip nx evP μ.next = _; rw [t1, e1]
          · show Sym.nextRip nx evH μ.next = _; rw [t2, e1]
        | some j => rw [a10, hpc] at hd; cases hd
  · cases hPs

end Isa.Strict

import Proof.Bridge.Step

/-!
# A check on the rows of a code

`passes` reads a code from its first byte, one instruction after another, before the frame is made,
while it stands and after it is given up. `At` is a set of offsets that holds the first and is closed
under the steps of the code.
-/

namespace FrodoAsm.Bridge

open Isa Isa.Core

/-- A processor: its convention, the bytes of its return, the locations that a code may write, and
a reader of the length and the instruction at the start of bytes. -/
structure Arch where
  c : Convention
  ret : List Byte
  own : Loc → Bool
  read : List Byte → Option (Nat × Instr)

inductive Phase where
  | before | framed | after
  deriving DecidableEq

/-- How far the stack pointer is below that of the call. -/
def Phase.depth (k : Nat) : Phase → W
  | .framed => BitVec.ofNat 64 k
  | _ => 0

def first (k : Nat) : Phase := if k = 0 then .framed else .before

/-- What an instruction adds to the stack pointer. -/
def move (sp : Loc) (μ : Micro) : Option W :=
  if μ.undef.contains sp then none else
  match μ.sets.filter (·.1 == sp) with
  | [] => some 0
  | [(_, .op .add (.src (.loc r)) (.src (.c v)) _)] => if r = sp then some v else none
  | [(_, .op .sub (.src (.loc r)) (.src (.c v)) _)] => if r = sp then some (0 - v) else none
  | _ => none

/-- The phase after an instruction that adds `d` and goes on to the next. -/
def Phase.next (k : Nat) (quiet : Bool) (d : W) (p : Phase) : Option Phase :=
  if d = 0 then (if quiet ∨ p = .framed then some p else none)
  else if quiet ∧ p = .before ∧ d = 0 - BitVec.ofNat 64 k then some .framed
  else if quiet ∧ p = .framed ∧ d = BitVec.ofNat 64 k then some .after
  else none

/-- Where a row leads. -/
inductive Leads where
  | ret
  | fall (p : Phase)
  | branch (target : Nat)

/-- The words that the observer is shown. -/
def shown (i : Instr) (μ : Micro) : List E := μ.leaks ++ watched.flatMap (·.shows i μ)

def leads (A : Arch) (k next : Nat) (p : Phase) (l : List Byte) (μ : Micro) (s : List E) :
    Option Leads :=
  match μ.next with
  | .jump _ => if l = A.ret ∧ s = [] ∧ p.depth k = 0 then some .ret else none
  | .fall =>
    if ¬ A.ret.isPrefixOf l ∧ s = [] then
      ((move A.c.sp μ).bind fun d => p.next k (size μ == 0) d).map .fall
    else none
  | .branch c (.op .add .next (.src (.c d)) _) =>
    if ¬ A.ret.isPrefixOf l ∧ s = [.op1 .eqz c] ∧ d ≠ 0 ∧ p = .framed ∧ move A.c.sp μ = some 0 then
      some (.branch (BitVec.ofNat 64 next + d).toNat)
    else none
  | _ => none

def tame (A : Arch) (μ : Micro) : Bool :=
  (written μ).all A.own && (μ.acc.all fun x => !x.load || x.store.isEmpty) &&
    μ.acc.all fun x => x.load || !x.store.isEmpty

/-- The length of the row at the start of `l`, at the offset `o`, and where it leads. -/
def row (A : Arch) (k o : Nat) (p : Phase) (l : List Byte) : Option (Nat × Leads) :=
  (A.read l).bind fun x => (Instr.effect x.2).bind fun μ =>
    if tame A μ ∧ o % A.c.align = 0 then
      (leads A k (o + x.1) p l μ (shown x.2 μ)).map (x.1, ·)
    else none

/-- `f n`, with `n` evaluated first. -/
def strict {α : Type} (n : Nat) (f : Nat → α) : α := Nat.casesOn n (f 0) fun m => f m.succ

theorem strict_eq {α : Type} (n : Nat) (f : Nat → α) : strict n f = f n := by cases n <;> rfl

/-- The rows from the offset `o`, at most `n`. `st` has the earlier offsets at which the frame
stands, and `tg` the targets of earlier branches. -/
def walk (A : Arch) (k : Nat) : Nat → Nat → Phase → List Byte → List Nat → List Nat → Bool
  | 0, _, _, _, _, _ => false
  | _, _, _, [], _, _ => false
  | n + 1, o, p, b :: l, st, tg =>
    match row A k o p (b :: l), if p = .framed then o :: st else st with
    | none, _ => false
    | some (_, .ret), st => tg.all st.contains
    | some (m, .fall q), st => strict (o + m) fun o => walk A k n o q ((b :: l).drop m) st tg
    | some (m, .branch t), st =>
      strict (o + m) fun o => strict t fun t => walk A k n o p ((b :: l).drop m) st (t :: tg)

def passes (A : Arch) (mc : List Byte) (k : Nat) : Bool :=
  decide (mc.length < 2 ^ 64) && walk A k mc.length 0 (first k) mc [] []

/-- A set of offsets with phases is closed, but for targets in `st`. -/
def Closed (A : Arch) (mc : List Byte) (k : Nat) (st : List Nat) (At : Nat → Phase → Prop) : Prop :=
  ∀ o p, At o p → o < mc.length ∧ ∃ m x, row A k o p (mc.drop o) = some (m, x) ∧
    match x with
    | .ret => True
    | .fall q => At (o + m) q
    | .branch t => At (o + m) p ∧ (t ∈ st ∨ At t .framed)

theorem closed_of_walk {A : Arch} {mc : List Byte} {k n o : Nat} {p : Phase} {st tg : List Nat}
    (h : walk A k n o p (mc.drop o) st tg = true) :
    ∃ At, At o p ∧ Closed A mc k st At ∧ ∀ t ∈ tg, t ∈ st ∨ At t .framed := by
  induction n generalizing o p st tg with
  | zero => simp [walk] at h
  | succ n ih =>
    cases e : mc.drop o with
    | nil => simp [e, walk] at h
    | cons b l =>
      have lt : o < mc.length := Nat.lt_of_not_le fun c => by simp [List.drop_eq_nil_of_le c] at e
      have up {t} (At : Nat → Phase → Prop)
          (h : t ∈ (if p = .framed then o :: st else st) ∨ At t .framed) :
          t ∈ st ∨ (t = o ∧ Phase.framed = p ∨ At t .framed) := by
        rcases h with h | h
        · split at h
          next c => exact (List.mem_cons.1 h).elim (fun h => .inr (.inl ⟨h, c.symm⟩)) .inl
          next => exact .inl h
        · exact .inr (.inr h)
      have grow {At} (C : Closed A mc k (if p = .framed then o :: st else st) At) (o' p') (a : At o' p') :
          o' < mc.length ∧ ∃ m x, row A k o' p' (mc.drop o') = some (m, x) ∧
            match x with
            | .ret => True
            | .fall q => o' + m = o ∧ q = p ∨ At (o' + m) q
            | .branch t => (o' + m = o ∧ p' = p ∨ At (o' + m) p') ∧
              (t ∈ st ∨ (t = o ∧ Phase.framed = p ∨ At t .framed)) := by
        obtain ⟨l, m, x, r, c⟩ := C o' p' a
        refine ⟨l, m, x, r, ?_⟩
        cases x with
        | ret => trivial
        | fall q => exact .inr c
        | branch t => exact ⟨.inr c.1, up At c.2⟩
      rw [e, walk, ← e] at h
      split at h
      next => cases h
      next r =>
        refine ⟨fun o' p' => o' = o ∧ p' = p, ⟨rfl, rfl⟩, ?_, fun t ht => ?_⟩
        · rintro _ _ ⟨rfl, rfl⟩
          exact ⟨lt, _, _, r, trivial⟩
        · simpa using up (fun _ _ => False) (.inl (List.contains_iff_mem.1 (List.all_eq_true.1 h t ht)))
      next r =>
        rw [strict_eq, List.drop_drop] at h
        obtain ⟨At, a, C, g⟩ := ih h
        refine ⟨fun o' p' => o' = o ∧ p' = p ∨ At o' p', .inl ⟨rfl, rfl⟩, ?_, fun t ht => up At (g t ht)⟩
        rintro o' p' (⟨rfl, rfl⟩ | a')
        · exact ⟨lt, _, _, r, .inr a⟩
        · exact grow C o' p' a'
      next t r =>
        rw [strict_eq, strict_eq, List.drop_drop] at h
        obtain ⟨At, a, C, g⟩ := ih h
        refine ⟨fun o' p' => o' = o ∧ p' = p ∨ At o' p', .inl ⟨rfl, rfl⟩, ?_,
          fun t ht => up At (g t (List.mem_cons_of_mem _ ht))⟩
        rintro o' p' (⟨rfl, rfl⟩ | a')
        · exact ⟨lt, _, _, r, .inr a, up At (g t List.mem_cons_self)⟩
        · exact grow C o' p' a'

theorem closed_of_passes {A : Arch} {mc : List Byte} {k : Nat} (h : passes A mc k = true) :
    mc.length < 2 ^ 64 ∧ ∃ At, At 0 (first k) ∧ Closed A mc k [] At := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨At, a, C, -⟩ := closed_of_walk (o := 0) h.2
  exact ⟨h.1, At, a, C⟩

end FrodoAsm.Bridge

import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Word.Norm
import NistP.Word.Table
import NistP.Arith.Chunks
/-! # The tools on word functions, in pieces for the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Sym NistP.Word Isa.Word

/-! ## Tests of all numbers below a bound, and of all members of a list -/

def belowStep (p : Nat → Bool) (k : Nat) : Option Nat := bif p k then some (k + 1) else none

@[kernel_rule] theorem belowStep_rule {p : Nat → Bool} {k : Nat} {r : Option Nat} (h : p k = true)
    (e : some (k + 1) = r) : belowStep p k = r := by simp [belowStep, h, ← e]

theorem iter_below {p : Nat → Bool} : ∀ {n k m : Nat}, allBelow p k = true → iter (belowStep p) n k = some m →
    allBelow p (k + n) = true
  | 0, _, _, h, _ => h
  | n + 1, k, m, h, e => by
    simp only [iter, belowStep] at e
    cases c : p k
    · simp [c] at e
    · rw [c] at e
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact iter_below (by simp [allBelow, c, h]) e

@[kernel_rule] theorem allBelow_rule {p : Nat → Bool} {n m : Nat} (h : iter (belowStep p) n 0 = some m) :
    allBelow p n = true := by simpa using iter_below (k := 0) rfl h

def allStep {α : Type} (p : α → Bool) : List α → Option (List α)
  | [] => none
  | x :: r => bif p x then some r else none

@[kernel_rule] theorem allStep_rule {α : Type} {p : α → Bool} {l r : List α} {x : α} {t : Option (List α)}
    (a : l.head? = some x) (h : p x = true) (b : l.tail = r) (e : some r = t) : allStep p l = t := by
  cases l with
  | nil => cases a
  | cons y l => cases a; cases b; simpa [allStep, h] using e

theorem iter_all {α : Type} {p : α → Bool} : ∀ {l r : List α}, iter (allStep p) l.length l = some r → l.all p = true
  | [], _, _ => rfl
  | x :: l, r, e => by
    simp only [List.length_cons, iter, allStep] at e
    cases c : p x
    · simp [c] at e
    · rw [c] at e; simp [c, iter_all e]

@[kernel_rule] theorem all_rule {α : Type} {p : α → Bool} {l r : List α} (h : iter (allStep p) l.length l = some r) :
    l.all p = true := iter_all h

/-! ## Normal forms -/

structure SymSt where
  l : List Stmt
  dead : List Bool
  i : Nat
  e : SEnv
  b : Bld

def symStep (kb : Bool) (call : Call) : SymSt → Option SymSt
  | ⟨[], _, _, _, _⟩ => none
  | ⟨s :: r, true :: d, i, e, b⟩ => some ⟨r, d, i + s.width, e, b⟩
  | ⟨s :: r, d, i, e, b⟩ => let t := symStmt kb call s i e b; some ⟨r, d.tail, i + s.width, t.1, t.2⟩

theorem iter_sym {kb : Bool} {call : Call} : ∀ {l d i e b} {s : SymSt},
    iter (symStep kb call) l.length ⟨l, d, i, e, b⟩ = some s → symBody kb call l d i e b = (s.e, s.b)
  | [], _, _, _, _, _, h => by cases h; simp [symBody]
  | _ :: _, true :: _, _, _, _, _, h => by simp only [symBody]; exact iter_sym h
  | _ :: _, [], _, _, _, _, h => by simp only [symBody]; exact iter_sym h
  | _ :: _, false :: _, _, _, _, _, h => by simp only [symBody]; exact iter_sym h

@[kernel_rule] theorem symFn_rule {kb call g dead args b s r} (w : wfBody g.nIn g.body = true)
    (h : iter (symStep kb call) g.body.length ⟨g.body, dead, g.nIn, SEnv.setAll .nil 0 g.nIn args, b⟩ = some s)
    (e : (g.outs.map s.e.atom, s.b) = r) : symFn kb call g dead args b = r := by
  simp only [symFn, w, Bool.cond_true, iter_sym h, e]

/-- Sets of nodes as the bits of a number. -/
def markBits (live : Nat) : List Atom → Nat
  | [] => live
  | .c _ :: r => markBits live r
  | .n i :: r => markBits (Nat.lor live (Nat.shiftLeft 1 i)) r

def deadBits : List (Nat × Stmt) → Nat → List Bool → List Bool
  | [], _, acc => acc
  | (i, s) :: r, live, acc =>
    bif Nat.beq (Nat.mod (Nat.shiftRight live i) (Nat.shiftLeft 1 s.width)) 0 then deadBits r live (true :: acc)
    else match Nat.succ (markBits live s.atoms) with
      | 0 => []
      | m + 1 => deadBits r m (false :: acc)

def SameSet (n : Nat) (t : Trie Unit) : Prop := ∀ i, n.testBit i = (t.get i).isSome

theorem markBits_same : ∀ {l n t}, SameSet n t → SameSet (markBits n l) (markAtoms t l)
  | [], _, _, h => h
  | .c _ :: r, _, _, h => markBits_same (l := r) h
  | .n i :: r, n, t, h => markBits_same (l := r) fun j => by
    show (n ||| 1 <<< i).testBit j = _
    rw [Nat.testBit_or, h j, Trie.get_set, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]

theorem anyLive_bits {n t} (h : SameSet n t) : ∀ k i, anyLive t i k = !Nat.beq (n >>> i % 2 ^ k) 0
  | 0, _ => by simp [anyLive, Nat.mod_one]
  | k + 1, i => by
    rw [anyLive, anyLive_bits h k, ← h i, Nat.pow_succ', Nat.mod_mul, Nat.shiftRight_succ, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
    omega

theorem deadBits_eq : ∀ {l n t acc}, SameSet n t → deadBits l n acc = deadAux l t acc
  | [], _, _, _, _ => rfl
  | (i, s) :: r, n, t, acc, h => by
    simp only [deadBits, deadAux, anyLive_bits h]
    rw [show Nat.mod (Nat.shiftRight n i) (Nat.shiftLeft 1 s.width) = n >>> i % 2 ^ s.width by rw [← Nat.one_shiftLeft]; rfl]
    cases Nat.beq (n >>> i % 2 ^ s.width) 0
    · exact deadBits_eq (markBits_same h)
    · exact deadBits_eq h

def deadFast (g : Fn) : List Bool := deadBits (numbered g.body g.nIn []) (markBits 0 g.outs) []

theorem deadFast_eq : deadFast = deadOf := funext fun _ => deadBits_eq (markBits_same fun _ => by simp)

@[kernel_rule] theorem deadOf_rule {g r} (h : deadFast g = r) : deadOf g = r := deadFast_eq ▸ h

kernelize deadFast
noncomputable def _root_.NistP.Word.deadOf.k := deadFast.k
theorem _root_.NistP.Word.deadOf.k_eq : deadOf.k = deadOf := deadFast.k_eq.trans deadFast_eq

def normEnd (g : Fn) (k : Nat) (args : List Arg) (r : List SV × Bld) : Option Fn :=
  match toAtoms r.1 r.2 with
  | none => none
  | some (outs, b) =>
    bif finish b && args.all (·.lt k) && Nat.beq outs.length g.outs.length then some ⟨k, b.body, outs⟩ else none

@[kernel_rule] theorem normAt_rule {kb t d g k args dead r x} (a : deadOf g = dead)
    (h : symFn kb (callAt t d) g dead (args.map ofSlices) (Bld.init k) = r) (e : normEnd g k args r = x) :
    normAt kb t d g k args = x := by subst a h; exact e

@[kernel_rule] theorem flatten_rule {t d g h x} (a : normAt false t d g g.nIn (idArgs g.nIn) = some h)
    (e : normAt false .nil 0 h h.nIn (idArgs h.nIn) = x) : flatten t d g = x := by simp only [flatten, a, e]

@[kernel_rule] theorem flattenBytes_rule {g h x} (a : normAt true .nil 0 g g.nIn (idArgs g.nIn) = some h)
    (e : normAt false .nil 0 h h.nIn (idArgs h.nIn) = x) : flattenBytes g = x := by simp only [flattenBytes, a, e]

def sameEnd (f g : Fn) (k : Nat) (args : List Arg) (r s : List SV × Bld) : Bool :=
  match toAtoms r.1 s.2 with
  | none => false
  | some (x, b) =>
    match toAtoms s.1 b with
    | none => false
    | some (y, b) =>
      finish b && args.all (·.lt k) && Nat.beq x.length f.outs.length && Nat.beq y.length g.outs.length && x == y

@[kernel_rule] theorem sameAt_rule {kb t d f g df dg k args r s x}
    (a : symFn kb (callAt t d) f df (args.map ofSlices) (Bld.init k) = r)
    (b : symFn kb (callAt t d) g dg (args.map ofSlices) r.2 = s) (e : sameEnd f g k args r s = x) :
    sameAt kb t d f g df dg k args = x := by subst a b; exact e

@[kernel_rule] theorem sameFn_rule {t d f g df dg} (n : Nat.beq f.nIn g.nIn = true) (a : deadOf f = df) (b : deadOf g = dg)
    (e : sameAt false t d f g df dg f.nIn (idArgs f.nIn) = true) : sameFn t d f g = true := by
  simp only [sameFn, n, a, b, e, Bool.and_self]

@[kernel_rule] theorem sameCases_rule {f g bits outs f' g'} (a : flatten .nil 0 (f.pick outs) = some f')
    (b : flatten .nil 0 (g.pick outs) = some g')
    (e : (Nat.beq f'.nIn g'.nIn && bits.all (fun s => Nat.ble s.len 64) &&
      allBelow (fun v => sameAt true .nil 0 f' g' [] [] f'.nIn (fixBits bits v (idArgs f'.nIn))) (2 ^ bitsLen bits)) = true) :
    sameCases f g bits outs = true := by simp only [sameCases, a, b, e]

@[kernel_rule] theorem sameByCases_rule {f g groups f' g'}
    (n : (Nat.beq f.outs.length g.outs.length && allBelow (fun j => groups.any (·.2.contains j)) f.outs.length) = true)
    (a : flattenBytes f = some f') (b : flattenBytes g = some g')
    (e : groups.all (fun p => sameCases f' g' p.1 p.2) = true) : sameByCases f g groups = true := by
  simp only [sameByCases, n, a, b, e, Bool.and_self]

/-! ## Tables -/

def tableStep : Nat × Table → Option (Nat × Table)
  | (_, []) => none
  | (k, none :: r) => some (k + 1, r)
  | (k, some f :: r) => bif wfBody f.nIn f.body && callsBelow k f.body then some (k + 1, r) else none

theorem iter_table : ∀ {t : Table} {k s}, iter tableStep t.length (k, t) = some s → wfTable k t = true
  | [], _, _, _ => rfl
  | none :: r, k, _, h => iter_table (t := r) (k := k + 1) h
  | some f :: r, k, s, h => by
    simp only [List.length_cons, iter, tableStep, wfTable] at h ⊢
    cases c : wfBody f.nIn f.body && callsBelow k f.body <;> rw [c] at h
    · cases h
    · exact iter_table (t := r) h

@[kernel_rule] theorem wfTable_rule {k t s} (h : iter tableStep t.length (k, t) = some s) : wfTable k t = true :=
  iter_table h

kernelize symStep
kernelize sameByCases
kernelize sameFn
kernelize normEnd
kernelize sameEnd
kernelize tableStep
kernelize allStep
kernelize belowStep

end NistP.Kernel

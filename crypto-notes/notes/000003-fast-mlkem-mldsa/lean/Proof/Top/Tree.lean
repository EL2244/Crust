import Proof.Routine.Means
/-!
# The execution of a C function as a tree over byte strings

The top-level functions copy bytes, call routines and branch on public words. The execution of such a function is a tree: each node
refers to its inputs by the strings computed so far (`σ`), and appends its outputs. `Good` says that every call meets
its precondition and every leaf the postcondition.
-/
namespace PQ.Top
open NistP.Edge
open Spec.Keccak (little)

/-- An argument's buffer, constant data, or a local object. -/
inductive Ref where
  | arg (j : Nat) | glob (g : Nat) | loc (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Bytes `lo .. lo + n - 1` of string number `a`. -/
structure Seg where
  a : Nat
  lo : Nat
  n : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `scale` times the number in `s`, which is at most `most`. -/
structure Ix where
  s : Seg
  scale : Nat
  most : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Byte `off` (plus `ix`) of an object, for accesses from `lo` up to `hi`; `whole`: the bounds are the caller's. -/
structure Place where
  r : Ref
  lo : Nat
  hi : Nat
  off : Nat
  whole : Bool
  ix : Option Ix
  deriving DecidableEq, Repr, Inhabited

/-- A stored pointer: to a place, or the caller's pointer to string number `a`, whose length is not fixed. -/
inductive Link where
  | near (p : Place) | far (a : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Piece where
  | const (v n : Nat)            -- n bytes, least significant first
  | seg (s : Seg)
  | junk (n : Nat)               -- bytes, initialized or not
  | any (n : Nat)
  | link (v : Link) (lo n : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Str := List Piece

def Piece.len : Piece → Nat
  | .const _ n | .junk n | .any n | .link _ _ n => n
  | .seg s => s.n

def Str.len : Str → Nat
  | [] => 0
  | p :: r => p.len + Str.len r

/-- Byte `i`, if the piece determines it. -/
def Piece.byte (σ : List Bytes) (i : Nat) : Piece → Option Spec.Byte
  | .const v _ => some (BitVec.ofNat 8 (v >>> (8 * i)))
  | .seg s => some ((σ.getD s.a []).getD (s.lo + i) 0)
  | _ => none

def Str.byte (σ : List Bytes) : Str → Nat → Option Spec.Byte
  | [], _ => none
  | p :: r, i => if i < p.len then p.byte σ i else Str.byte σ r (i - p.len)

def Str.bytes (σ : List Bytes) (l : Str) : Bytes := (List.range l.len).map fun i => (l.byte σ i).getD 0
def Str.nat (σ : List Bytes) (l : Str) : Nat := little (l.bytes σ)
def Seg.nat (σ : List Bytes) (s : Seg) : Nat := Str.nat σ [.seg s]

def shift (σ : List Bytes) : Option Ix → Nat
  | none => 0
  | some x => x.scale * x.s.nat σ

/-- An input of a call: `n` bytes of `l`, from `ix` on; or a whole string. -/
inductive In where
  | part (l : Str) (ix : Option Ix) (n : Nat)
  | whole (a : Nat)
  deriving DecidableEq, Repr, Inhabited

def In.Is (σ : List Bytes) : In → Bytes → Prop
  | .part l ix n, b => b.length = n ∧ ∀ i x, i < n → l.byte σ (shift σ ix + i) = some x → b[i]? = some x
  | .whole a, b => b = σ.getD a []

def Ins (σ : List Bytes) (l : List In) (b : List Bytes) : Prop :=
  l.length = b.length ∧ ∀ i (h : i < b.length), (l.getD i default).Is σ b[i]

def word (n : Nat) : Bytes := (List.range 8).map fun i => BitVec.ofNat 8 (n >>> (8 * i))

inductive Tree where
  | leaf (code : Nat) (vals : List Str)
  | call (tag : List Nat) (ins : List In) (rest : Tree)
  | bin (o : Op) (t : Ty) (a b : Str) (rest : Tree)
  | cast (s t : Ty) (a : Str) (rest : Tree)
  | test (c : Str) (yes no : Tree)
  | upTo (ix : Seg) (bound : Nat) (rest : Tree)
  /-- The values at the leaves of `t` are appended, and the other strings of `t` are dropped. -/
  | sub (t rest : Tree)
  /-- The same for the leaves with this code; the others end the whole tree. -/
  | most (code : Nat) (t rest : Tree)
  /-- `body` starts with the values `init` appended; a leaf with this code repeats it with its values, any other leaf is an exit. -/
  | loop (code : Nat) (init : List Str) (body : Tree)
  | stuck (note : Nat)
  deriving Repr, Inhabited

def Good (M : List Nat → Meaning) : Tree → List Bytes → (Nat → List Bytes → Prop) → Prop
  | .leaf c vals, σ, Φ => Φ c (vals.map (·.bytes σ))
  | .call tag ins rest, σ, Φ => ∀ i, Ins σ ins i → (M tag).pre i ∧
      ∀ o, (M tag).post i o → o.map (·.length) = (M tag).sig.outSizes → Good M rest (σ ++ o) Φ
  | .bin o t a b rest, σ, Φ => ∀ r, o.eval t (a.nat σ) (b.nat σ) = some r → r < 2 ^ 64 → Good M rest (σ ++ [word r]) Φ
  | .cast s t a rest, σ, Φ => Good M rest (σ ++ [word (t.pat (s.val (a.nat σ)))]) Φ
  | .test c yes no, σ, Φ => if c.nat σ = 0 then Good M no σ Φ else Good M yes σ Φ
  | .upTo ix bound rest, σ, Φ => ix.nat σ ≤ bound ∧ Good M rest σ Φ
  | .sub t rest, σ, Φ => Good M t σ fun _ vals => Good M rest (σ ++ vals) Φ
  | .most code t rest, σ, Φ => Good M t σ fun c vals => if c = code then Good M rest (σ ++ vals) Φ else Φ c vals
  | .loop code init body, σ, Φ => ∃ (I : List Bytes → Nat → Prop) (k : Nat), I (init.map (·.bytes σ)) k ∧ ∀ φ k, I φ k →
      Good M body (σ ++ φ) fun c vals => if c = code then ∃ k', k' < k ∧ I vals k' else Φ c vals
  | .stuck _, _, _ => False

theorem Good.mono {M T} : ∀ {σ} {Φ Ψ : Nat → List Bytes → Prop}, Good M T σ Φ → (∀ c v, Φ c v → Ψ c v) → Good M T σ Ψ := by
  induction T with
  | leaf => exact fun h k => k _ _ h
  | call _ _ _ ih => exact fun h k i hi => ⟨(h i hi).1, fun o a b => ih ((h i hi).2 o a b) k⟩
  | bin _ _ _ _ _ ih => exact fun h k r a b => ih (h r a b) k
  | cast _ _ _ _ ih => exact fun h k => ih h k
  | test _ _ _ i1 i2 =>
    intro _ _ _ h k; simp only [Good] at h ⊢
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h
    · exact i2 h k
    · exact i1 h k
  | upTo _ _ _ ih => exact fun h k => ⟨h.1, ih h.2 k⟩
  | sub _ _ i1 i2 => exact fun h k => i1 h fun _ _ a => i2 a k
  | most _ _ _ i1 i2 =>
    refine fun h k => i1 h fun c v a => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at a
    · exact i2 a k
    · exact k _ _ a
  | loop _ _ _ i1 =>
    refine fun ⟨I, n, h0, h⟩ k => ⟨I, n, h0, fun φ j hj => i1 (h φ j hj) fun c v a => ?_⟩
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at a
    · exact a
    · exact k _ _ a
  | stuck => exact fun h _ => h.elim

end PQ.Top

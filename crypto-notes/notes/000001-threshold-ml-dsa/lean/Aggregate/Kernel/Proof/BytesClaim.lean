import Aggregate.Kernel.Proof.BytesDefs
import Aggregate.Kernel.Proof.TablesDefs
/-! # If the tests on chunks pass, the file is read and agrees with the data -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

inductive Run (f : Step) : List Chunk → St → St → Prop
  | one {cs a b a' b'} : runK f a' b' cs a b = true → Run f cs (a, b) (a', b')
  | append {cs ds s t u} : Run f cs s t → Run f ds t u → Run f (cs ++ ds) s u

inductive Segs (A : Aux) (sd : Nat → Side) : Nat → Nat → List (List Chunk) → Nat → Prop
  | nil {c} : Segs A sd 16 c [] c
  | cons {k c c₁ c' s r} (k' : Nat) (h : Run (termStep A (sd k) k) s (c, 0) (c₁, (sd k).n)) (rest : Segs A sd k' c₁ r c')
      (next : k' = k + 1 := by rfl) : Segs A sd k c (s :: r) c'

structure Tested (S : Src) (A : Aux) (sd : Nat → Side) (ly : Lay) (ln M : Nat) : Prop where
  head : S.headOk A ly ln M = true
  vals : Run (valStep A) S.vals (1, 0) (A.V, 0)
  tpls : Run (tplStep A) S.tpls (0, 0) (A.T, 0)
  segs : Segs A sd 0 0 S.segs M
  sides : ∀ k ∈ [0, 8, 9, 10, 11, 12, 13], (sd k).ok = true

def BytesStmt : Prop :=
  ∀ (S : Src) (A : Aux) (sd : Nat → Side) (ln M : Nat), Tested S A sd (sd 0).D.ly ln M →
    ∃ L, Tie.read S.bytes = some L ∧ (sd 0).D.agrees L = true ∧
      stackAgrees ([8, 9, 10, 11, 12, 13].map fun k => (sd k).D) (sd 0).D.ly ln L = true

end Aggregate.Iop.Fidelity.Kernel

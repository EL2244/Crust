import Proof.Kem.Jobs
import Proof.Twin.KemApi
/-! # The forms of prepared keys -/
namespace PQ.Kem
open Spec Spec.Kem
open Spec.Keccak (little)
variable [Perm]

/-- `kept`: a precomputed key stores s as precomputed factors. -/
structure Layout where
  T : Target
  kept : Bool

variable (L : Layout) (P : Params)

def publicSize : Nat := 64 + 576 * (P.k * P.k + P.k)
def secretStep : Nat := if L.kept then 1024 else 576
def secretShape : Shape := if L.kept then .factor 4095 else .plain 0 4095
def secretBytes : Nat := if L.kept then 2 * (L.T.factor 0).words else 512

/-- The hash, the transposed matrix and t; then z and s. -/
def publicSpans : List Span := (32, 64) :: (List.range (P.k * P.k + P.k)).map fun n => (64 + 576 * n, 576 + 576 * n)
def privateSpans : List Span := publicSpans P ++ (publicSize P, publicSize P + 32) ::
  (List.range P.k).map fun i => (publicSize P + 64 + secretStep L * i, publicSize P + 64 + secretStep L * i + secretBytes L)

def PreparedEk (ek : Bytes) (s : List Bytes) : Prop :=
  ek.length = ekSize P ∧ s[0]! = H ek ∧ ∃ A, Expands P.k (seedOf P ek) A ∧
    (∀ i < P.k, ∀ j < P.k, (L.T.form (.plain 0 3328)).Holds s[1 + (i * P.k + j)]! (A j i)) ∧
    ∀ i < P.k, (L.T.form (.plain 0 4095)).Holds s[1 + P.k * P.k + i]! (byteDecode12 (piece ek 384 i))

def PreparedDk (dk : Bytes) (s : List Bytes) : Prop :=
  dkValid P dk ∧ PreparedEk L P (ekOf P dk) s ∧ s[1 + P.k * P.k + P.k]! = slice dk (768 * P.k + 64) (768 * P.k + 96) ∧
    ∀ i < P.k, (L.T.form (secretShape L)).Holds s[2 + P.k * P.k + P.k + i]! (byteDecode12 (piece dk 384 i))

def keys : Keys := ⟨publicSpans, privateSpans L, PreparedEk L, PreparedDk L, fun P s h => by
  simp only [privateSpans, publicSpans, publicSize, List.mem_append, List.mem_cons, List.mem_map] at h
  rcases h with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩) | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega⟩

end PQ.Kem

import Flurry.Model.Party
/-! # Flurry's pair keys

In specs/flurry.md, once for a list, party i draws a key of its own, and encapsulates a secret to each party j above it under j's listed
ML-KEM key. It signs each ciphertext with its identity key, together with the list's hash and both numbers. Party j
takes one signed ciphertext from each party below it. Both sides store G on the secret, the list's hash and both numbers
as the key of the pair, and neither stores the secret. This file holds the context of these signatures, the state of a party that has sent its ciphertexts, and
the coordinator's part. It holds no claim, and the model has no function for the steps Claim, Pair and Join. -/
noncomputable section
namespace Flurry.Model
open Common Classical
open Nilas (Committee le formatted)

/-- The context under which an identity key signs a ciphertext. -/
def pairContext : Bytes := "flurry/pair".toList.map fun ch => Fin.ofNat 256 ch.toNat
/-- Party i of the list with hash h and n parties, after it has sent its ciphertexts, with the keys K that it holds. -/
structure Pairing where (h : Dig) (n i : ℕ) (K : ℕ → Tag)

variable (g : Group) (eks : List Bytes)

/-- The values before the first that is missing. -/
def leading {α : Type} : List (Option α) → List α
  | some a :: l => a :: leading l
  | _ => []

/-- **Column**, the coordinator's part: from the row of each party j below the receiver r, the entry of len bytes that
is meant for r. A row that is missing or too short adds nothing, and the receiver then refuses. -/
def column (len : ℕ) (rows : List Bytes) (r : ℕ) : Bytes :=
  ((List.range' 1 (r - 1)).map fun j =>
    let row := rows.getD (j - 1) []
    if len * (r - j - 1) + len ≤ row.length then (row.drop (len * (r - j - 1))).take len else []).flatten

end Flurry.Model

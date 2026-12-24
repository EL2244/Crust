import Refine.ChainBoard.Spec.Setup
import Refine.Seed.Statement.Lock

/-!
# Replies, heads, bundles and keys as bytes

A field follows its length in four bytes (frame), and Short says that the length fits.
-/

noncomputable section
namespace Refine.ChainBoard.Spec

open Aeneas.Std varve
open Refine.Seed (Digests Locks keyOf siblings leafBytes dig)
open Refine.Seed.Log (frame Short bytesOf)

/-- The bytes b are these fields and no more. -/
def Fields (b : Bytes) (parts : List Bytes) : Prop := (∀ p ∈ parts, Short p) ∧ b = parts.flatMap frame

/-- The reply b is the signed head, which is two fields, and then the parts. -/
def Splits (b signed : Bytes) (parts : List Bytes) : Prop :=
  ∃ head sig rest, Fields signed [head, sig] ∧ Fields rest parts ∧ b = signed ++ rest

/-- A signed head has the step and size of the post, and names no part or, where the step has parts, one for each
party. -/
def Fits (st : setup.Setup) (p : Post) (signed : Bytes) : Prop :=
  signed.length = p.size ∧ ∃ count rest sig, Fields signed [p.step :: count :: rest, sig] ∧
    (count = 0 ∨ count = st.n.val ∧ 0 < maxPart st p.step) ∧ 48 * count ≤ rest.length

/-- The digest that a signed head names for the part of party j. -/
def partOf (signed : Bytes) (j : ℕ) : Option Dig :=
  if 6 + 48 * j ≤ signed.length ∧ j ≤ signed.getD 5 0 then some (digAt signed (6 + 48 * (j - 1))) else none

/-- The bundle holds one part for each reader, in rising order, and no more. Each lies within the bound and has the
digest that the head names, or that of the empty part if it names none. -/
def Bundles (part : Bytes → Dig) (bundle signed : Bytes) (readers : Parties) (most : ℕ) (parts : List Bytes) : Prop :=
  Fields bundle parts ∧ List.Forall₂ (fun j p => p.length ≤ most ∧ part p = (partOf signed j).getD (part []))
    (readers.sort (· ≤ ·)) parts

/-- The bytes b begin with the field x, and y follows. -/
def Begins (b x y : Bytes) : Prop := Short x ∧ b = frame x ++ y

/-- Each key as a flag, the length of its path, its leaf and its path. -/
def keysBytes (ks : varve_keys.key.Keys) : Bytes :=
  ks.keys.val.zipIdx.flatMap fun (k, rank) =>
    let path := siblings (ks.tree.val.map dig) (ks.tree.length / 2 + rank)
    [if k.isSome then 1 else 0, path.length % 256] ++ leafBytes k ++ path.flatMap bytesOf

/-- The m keys from this rank on that the bytes give, if each lies under the root and no byte is left. A leaf has 1,876
bytes under the flag 1, and none under the flag 0. -/
def keysFrom (L : Locks) (D : Digests) (st : setup.Setup) (root run : Dig) :
    ℕ → ℕ → List U8 → Option (List (Option (Dig × List ℕ × ℕ × List ℕ × List ℕ)))
  | 0, _, b => if b = [] then some [] else none
  | m + 1, rank, flag :: depth :: b =>
    let leaf := 1876 * flag.val
    if flag.val ≤ 1 ∧ leaf + 48 * depth.val ≤ b.length then
      (keyOf L D st root run (st.plan.first.val + rank * st.plan.every.val) (b.take leaf)
        ((List.range depth.val).map fun i => digAt (Rust.nats b) (leaf + 48 * i))).bind fun k =>
        (keysFrom L D st root run m (rank + 1) (b.drop (leaf + 48 * depth.val))).map (k :: ·)
    else none
  | _ + 1, _, _ => none

end Refine.ChainBoard.Spec

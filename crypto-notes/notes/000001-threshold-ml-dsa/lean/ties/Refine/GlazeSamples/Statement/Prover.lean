import Refine.GlazeSamples.Statement.Score
import Refine.GlazeSamples.Statement.Steps
import Refine.GlazeLasting.Statement.Relation
import Rust.GlazeSamplesRelation.Funs
/-! # What pool and signer ask of the proof of a score (sections 7 and 8 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open Glaze (Runs text)
open GlazeJoined (Fail)
open GlazeLasting.Merged (Block Leaf)
open GlazeLasting.Relation (Short leafOf LeafOk)
open Score (Input Numbers InputOk input numbersOf)

/-- What names the places of a block: the sids of set-up and run, the prover and the block. -/
structure Places where
  (setup run : Bytes)
  (prover block : ℕ)
deriving instance Inhabited for Side, Partner
def PlacesIs (p : relation.Places) (x : Places) : Prop :=
  x = ⟨bytes p.setup.val, bytes p.run.val, p.prover.val, p.block.val⟩ ∧ p.rank.val = 39
def blockOf (b : relation.Block) : Block := ⟨bytes b.context.val, bytes b.seed.val, ints b.kappa.val⟩
structure Proof where
  (listed context : Bytes)
  handed : List Bytes
/-- The bytes of a listed part after its path: salt, samples and z. -/
def listedBytes (n : Numbers) : ℕ := 32 + (59 * Score.count n.slack + 7) / 8 + 185
def failOf : relation.Fail → Fail | .Witness => .witness | .Tries => .tries | .Form => .form
def Made {α β : Type} (R : α → β → Prop) : core.result.Result α relation.Fail → Except Fail β → Prop
  | .Ok x, .ok y => R x y | .Err e, .error e' => failOf e = e' | _, _ => False
/-- An own secret in its range. -/
def Own (x : Slice I32) (os : List ℤ) : Prop := x.val.map (·.val) = os ∧ os.length = 9984 ∧ ∀ v ∈ os, -256 ≤ v ∧ v < 256

/-- The calls. A verifier stands as its number and what the prover keeps for it. A value of Read has passed the tests that read no digit, but those of path and tag. -/
structure Fns where
  Read : Type
  ReadIs : relation.Read → Read → Prop
  (leaf context : Read → Bytes)
  leaves : Places → List ℤ → Block → ℕ → List Leaf → Option (List Bytes)
  prove : Input → Places → List ℤ → Block → Leaf → ℤ → Bytes → Bytes → List (ℕ × Partner) → Option (Except Fail Proof)
  read : Input → Places → ℕ → Bytes → Bytes → Option (Option Read)
  fails : Read → ℕ → ℕ → Partner → Option Bool

class Sized : Prop where
  takes : ∀ n, relation.takes n ⦃ b => b = true ↔ (numbersOf n).Taken ⦄
  listed : ∀ n, (numbersOf n).Taken → relation.listed_bytes n ⦃ r => r.val = listedBytes (numbersOf n) ∧ r.val < 2 ^ 13 ⦄
class Laws [Ext] (O : outParam Fns) : Prop where
  leaves : ∀ {p P own os} b (first : U64) (x : Slice glaze_lasting.relation.Pre), PlacesIs p P → Own own os → first.val + x.length < 2 ^ 64 → (∀ y ∈ x.val, LeafOk y) →
    Runs (relation.leaves p own b first x) (O.leaves P os (blockOf b) first.val (x.val.map leafOf)) fun r y => List.Forall₂ Short r.val y ∧ y.length = x.length
  prove : ∀ {p P own os all} s b x (r : I64) (path seed : Slice U8) (dest : Slice (Std.Array Usize 2#usize)) (towards : Slice samples.Toward), InputOk s → (input s).Short →
    PlacesIs p P → Own own os → LeafOk x → path.length < 2 ^ 16 → seed.length < 2 ^ 32 → List.Forall₂ IsToward towards.val all → (∀ y ∈ all, y.tags.Ok) →
    dest.length < 32 → (∀ y ∈ dest.val, y.val[0]!.val < 2 ^ 20 ∧ y.val[1]!.val < all.length) →
    Runs (relation.prove s p own b x r path seed dest towards)
      (O.prove (input s) P os (blockOf b) (leafOf x) r.val (bytes path.val) (bytes seed.val) (dest.val.map fun y => (y.val[0]!.val, all[y.val[1]!.val]!)))
      (Made fun v y => text v.listed = y.listed ∧ bytes v.context.val = y.context ∧ owned v.handed.val = y.handed ∧ y.listed.length < 2 ^ 17 ∧
        y.handed.length = dest.length ∧ ∀ m ∈ y.handed, m.length < 2 ^ 15)
  read : ∀ {p P} s (path : Usize) (listed handed : Slice U8), InputOk s → (input s).Short → PlacesIs p P → path.val < 2 ^ 16 → handed.length < 2 ^ 32 →
    Runs (relation.read s p path listed handed) (O.read (input s) P path.val (bytes listed.val) (bytes handed.val)) (Option.Rel O.ReadIs)
  shown : ∀ {x y}, O.ReadIs x y → Short x.leaf (O.leaf y) ∧ bytes x.context.val = O.context y
  test : ∀ {x y on p} (verifier slice : Usize), O.ReadIs x y → slice.val < 32 → IsOn on p → (p.digits.length = 20 ∧ ∀ v ∈ p.digits, -1024 ≤ v ∧ v < 1024) → p.keys.Ok →
    Runs (relation.test x verifier slice on) (O.fails y verifier.val slice.val p) fun r b => r.val = 0 ↔ b = false

end Refine.GlazeSamples.Prover

import Rime.Estimates.Proof.Guarded.Signer
import Rime.Estimates.Proof.Guarded.WitBase
import Rime.Estimates.Proof.Guarded.WitSpec
import Rime.Estimates.Witness.Live.Row
import Rime.Estimates.Witness.Live.World
import Rime.Proof.Strict.WitBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Strict.Wit
open Classical Finset Function Common Rime.Estimates.Masked Rime.Estimates.Strict.Masked Rime.Estimates.Live
open Shared.Games Shared.GamesRime
open Rime.Live (fine toyScheme toyKem zeroStr)
open Rime.Strict.Wit (mem_draw all_draw all_pure all_inj all_zero ofNat_inj wrap_one some_of)
local notation "fill" => Rime.Strict.Wit.all
attribute [local irreducible] gaussianSample steer cells choose admissible accept keyCheck
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W))
theorem steer_fine {Z : Type} {V : Z → Type} (τ : (z : Z) → V z) {hash : Bytes → Prog Z V Out} (hf : ∀ y, Hop.eval τ (hash y) = fine)
    (A t hidden mu w) : ∃ p, Hop.eval τ (steer hash A t hidden mu w) = some p ∧ p.c = sampleInBall fine := by
  obtain ⟨j, hj⟩ := Rime.Live.choose_fine hidden t (cells A hidden w)
  simp only [steer, eval_each, eval_bind, eval_map, eval_pure, hf, hj, Option.map_some, Option.some.injEq,
    exists_eq_left']

structure Knob where (u : Option Dig) (twin : Bool) (sd : Seed) (pad : Bool)
variable (X : Fin 256 → Strings) (κ : Knob)
def sess : (x : Masked.Point ρ W) → x.Ans
  | .handle r => κ.u.getD (fill 64 (r 0)) | .nonce _ k => fill 64 (if κ.twin then 0 else .ofNat _ k)
  | .commit .. => (0, fun _ _ => if κ.pad then 1 else 0) | .token .. | .coin .. | .mask .. | .session .. | .challenges .. | .estimate _ => 0
variable (ρ) in
def mine {W : World ρ.n} (X : Fin 256 → Strings) (κ : Knob) : (u : Use) → u.Ans | .nonce lab => X (lab 0) | .sd _ => κ.sd | .coins _ => 0 | .dither _ => noiseStr ρ 0 | u => W.prf.use 0 u
variable {X} (hX : (∀ k, (highOf ρ.V g.A (X k)).isSome) ∧ Injective fun k => highOf ρ.V g.A (X k))
include hX
omit hX
theorem hidden_iff (v : Values ρ) : Hidden g v ↔ Injective (Masked.high g v) ∧ v.sd ≠ 0 ∧ ¬ ∃ j, v.pad j = 0 := by simp [Hidden]

def seat : Fin row.n := ⟨0, by decide⟩
def world : World row.n := ⟨∅, seat, toyScheme, toyKem, fun _ _ _ _ => 0, 9, 9, 9, 9, 9⟩
theorem fair : Fair world row.t 0 := ⟨rfl, by decide, notMem_empty _, toyScheme_binds⟩
def group : Group (setting row world) := ⟨0, 0, 0, 0, fun _ => none⟩
def share : Share (setting row world) := ⟨seat, 0, 0⟩
def quorum : SignerSet (setting row world) := ⟨univ.filter (·.val < 5), by decide⟩
theorem one_ne : fill 48 1 ≠ 0 := mt all_zero.1 (by decide)
def knob (t : Test) : Knob :=
  ⟨some (match t with | .last => fill 64 2 | .zero => 0 | _ => fill 64 1), t matches .twin, if t matches .sd then 0 else fill 48 1,
    !t matches .bare⟩
end Rime.Estimates.Strict.Wit

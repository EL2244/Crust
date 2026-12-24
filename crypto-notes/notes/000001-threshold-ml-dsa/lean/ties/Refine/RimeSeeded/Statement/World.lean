import Refine.Rime.Statement.Outside
import Rime.Estimates.Model.Rows
import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.Stock.Purpose
/-! # Keys from seeds, at fixed functions

The suites 7 and 11 send accept bits first and take all keys of F from the seeds of the pieces, so that a lost seed can be
repaired. Suite 7 has Gaussian pieces and estimates of the share, and suite 11 has stock pieces. Their model is
Rime/Estimates/Repair/Model, with the checks of the specification (Plain). As for the masked form, this file evaluates
the model's programs at fixed functions F, ML-DSA-87 and ML-KEM-1024 and at fixed streams of SHAKE256 and SHAKE128. -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Common Rime.Encoding Rime.Estimates Rime.Estimates.Repair

export Rime.Estimates (FirstEntry)
export Rime.Estimates.Repair (Entry ThirdEntry Public RecoveryData Point Group Ora X Y H expandA test need all Held Run Reply Message
  Listed secretLength common pieceTries piece seedId load check unbox recover dealSeeds view start repairKem stream offered tested passed
  found reopen Forgery)
export Rime.Estimates.Repair.Encoding (entryBytes publicBytes)
variable (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) {α δ : Type}
/-- The noise of the estimates reads F at the purpose 10. -/
abbrev world : World ρ.n := { φ.world κ with prf := φ.F.estimating }
abbrev G := Estimates.Masked.setting ρ (world φ κ)
abbrev T := Repair.Masked.signer ρ (world φ κ)
/-- The byte that names a row's suite in a group description. -/
def suite (ρ : Estimates.Row) : Fin 256 := if ρ.dist = .uniform then 11 else 7
abbrev wire : Wire (G φ κ) := ⟨suite ρ, "rime/flags-65/", B.bytes, B.bytes, B.bytes, none⟩
abbrev coding : Repair.Whole.Coding (T φ κ) := Repair.Whole.codeFlags (wire φ κ)
variable {φ κ} (O : Oracles (ρ := ρ.toRow) φ κ)
/-- What the model's code reads at a point of its oracles. -/
def oracle : (z : Repair.Ora (T φ κ)) → z.Ans
  | .a rho => O.matrix rho
  | z => (coding φ κ).reading (O.shake256 ((coding φ κ).code z)) z
abbrev hk (x : Repair.Point (G φ κ)) : x.Ans := oracle O (.h x)
abbrev hs (x : Estimates.Masked.Point ρ (world φ κ)) : x.Ans := oracle O (.s x)
def run (v : δ) (y : Repair.Y (T φ κ) α) : Option α := value (oracle O) v y.run
def runAs (a : Repair.Held (G φ κ)) (v : δ) (z : Estimates.Masked.Z ρ (world φ κ) α) : α :=
  value (oracle O) v (z.via (a.answer (T := T φ κ)))
/-- A step of a signer that holds a, on the link s and the fresh bytes v, where the caps of the world allow every step. -/
def step (g : Repair.Group (G φ κ)) (a : Repair.Held (G φ κ)) (v : δ) (x : Estimates.Masked.Req ρ (world φ κ))
    (s : Estimates.Masked.Link ρ (world φ κ)) := runAs O a v (Repair.Masked.step g a.toShare ⟨true, true, fun _ => true⟩ x s)
def Names (p : Description (G φ κ)) : Prop := p.name.length < 256 ∧ Function.Injective p.keys
def Lists (p : Description (G φ κ)) (i : Party (G φ κ)) (seed : Key) : Prop :=
  φ.made (hk O (.identity seed)) ∧ p.keys i = φ.pub (hk O (.identity seed))
/-- A signature that the signer returns verifies. -/
def Sound (φ : Fns) : Prop := ∀ k c m rnd s, φ.sign k c m rnd = some s → φ.verify (φ.pub k) c m s
open Aeneas Aeneas.Std in
/-- The check of an ML-KEM key refuses bytes of another length. -/
def Lengths [rime.Ext] : Prop := ∀ ek, ek.length ≠ 1568 → rime.ext.kem_valid ek ⦃ r => r = false ⦄
end Rime.Tie.Seeded

import Sylvanite.Spec.Lemmas.Math.Uc.Defs
/-! The functions `Aux` that only the proof of the simulation theorem uses. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type}
variable [DecidableEq Q] [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)

/-! ### Functions of the proof -/

/-- Functions that only the proof uses. -/
structure Aux where
  keyOf : S.CK → P.Key
  reply : C.St → Comp Q (fun _ => A) Bytes
  again : (pk tag req resp : Bytes) → Comp Q (fun _ => A) (Leak × Option Bytes)
  /-- The deviations of a response from the honest one. -/
  ratio : (resp honest : Bytes) → List F
  /-- The input lengths that a client accepts, and how lengths enter leakage and sessions. -/
  okLens : List ℕ → Bool
  relen : List ℕ → Leak → Leak
  relenFin : List ℕ → Leak → Leak
  setLens : List ℕ → C.St → C.St

end Sylvanite.Final.Uc

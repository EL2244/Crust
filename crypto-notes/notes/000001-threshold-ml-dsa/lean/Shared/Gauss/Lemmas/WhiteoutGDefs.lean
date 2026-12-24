import Mathlib

open scoped ENNReal BigOperators Classical Matrix

namespace Shared.Mldsa.WhiteoutG

noncomputable def run {S : Type} (step : S → PMF S) (init : PMF S) : ℕ → PMF S
  | 0 => init
  | n + 1 => (run step init n).bind step

noncomputable def unif (X : Type) [Fintype X] [Nonempty X] : PMF X := PMF.uniformOfFintype X

structure Ty where
  κ : Type
  F : Type
  V : Type
  G : Type
  Pa : Type
  Wh : Type
  Cm : Type
  CT : Type
  W1 : Type
  Msg : Type
  Ch : Type
  Sig : Type
  Kc : Type
  Salt : Type
  K2 : ℕ
  [fκ : Fintype κ] [dκ : DecidableEq κ]
  [fld : Field F] [gV : AddCommGroup V] [mV : Module F V] [fV : Fintype V]
  [gG : AddCommGroup G] [fG : Fintype G]
  [oPa : LinearOrder Pa] [fPa : Fintype Pa]
  [fWh : Fintype Wh] [nWh : Nonempty Wh] [fCm : Fintype Cm] [nCm : Nonempty Cm]
  [fCT : Fintype CT] [nCT : Nonempty CT] [fW1 : Fintype W1] [fMsg : Fintype Msg]
  [fCh : Fintype Ch] [fKc : Fintype Kc] [fSalt : Fintype Salt]

attribute [instance] Ty.fκ Ty.dκ Ty.fld Ty.gV Ty.mV Ty.fV Ty.gG Ty.fG Ty.oPa Ty.fPa Ty.fWh Ty.nWh
  Ty.fCm Ty.nCm Ty.fCT Ty.nCT Ty.fW1 Ty.fMsg Ty.fCh Ty.fKc Ty.fSalt

variable (τ : Ty)

abbrev Ty.Z := τ.κ → ℤ

end Shared.Mldsa.WhiteoutG

import Model.QM.Defs
import Model.Base
/-! A finite-type instance for Option, and instruments built from lists of outcomes and matrices. -/
namespace Threshold.Quant
open Skel Skel.Q Classical

variable {X Y L T Ω Q A α β : Type}
instance [MM.FinT Y] : MM.FinT (Option Y) :=
  ⟨none :: (MM.univ Y).map some, List.nodup_cons.2 ⟨by simp, List.pairwise_map.2 (MM.nodup_univ.imp fun h e => h (Option.some.inj e))⟩,
    fun o => by cases o <;> simp [MM.mem_univ]⟩
/-- The instrument with outcomes l and matrices M, if they make one, else an abort. -/
noncomputable def insOf {R : Reg X Y} (l : List β) (M : β → R.B → R.B → Rat) : Ins R β :=
  if h : ∀ v, lsum l (fun o => R.nrm (R.app (M o) v)) ≤ R.nrm v then ⟨l, M, h⟩ else ⟨[], M, fun v => R.nrm_nonneg v⟩
end Threshold.Quant

import Quant.Model
import Basic.Finite
/-! Instruments from a list of outcomes and matrices. -/
namespace MlDsa.Quant
open Skel Skel.Q Classical

variable {X Y L T Ω Q A α β : Type}
instance [FinSum.FinT Y] : FinSum.FinT (Option Y) :=
  ⟨none :: (FinSum.univ Y).map some, List.nodup_cons.2 ⟨by simp, List.pairwise_map.2 (FinSum.nodup_univ.imp fun h e => h (Option.some.inj e))⟩,
    fun o => by cases o <;> simp [FinSum.mem_univ]⟩
/-- The instrument with outcomes l and matrices M, if they make one, else an abort. -/
noncomputable def insOf {R : Reg X Y} (l : List β) (M : β → R.B → R.B → Rat) : Ins R β :=
  if h : ∀ v, lsum l (fun o => R.nrm (R.app (M o) v)) ≤ R.nrm v then ⟨l, M, h⟩ else ⟨[], M, fun v => R.nrm_nonneg v⟩
end MlDsa.Quant

import Aggregate.Circuit.Statement.Fidelity.Instance
import Digest.Ring
import Refine.Aggregate.Statement.Systems
import Rust.Std.Bytes
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists

namespace Refine.Aggregate
open Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader
open Aggregate.Iop.Mod.Fidelity.End (fixed regCall)
variable (F₀ : Mod.Scheme.Fixed Nw) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver)

theorem parts_eA : (fixed F₀ file P sol).eA = F₀.eA := by simp only [fixed, closedForm]
theorem parts_absent : (fixed F₀ file P sol).absent = F₀.absent := by simp only [fixed, closedForm]
theorem parts_key : (fixed F₀ file P sol).key = F₀.key := by simp only [fixed, closedForm]
theorem call_congr {F F' : Mod.Scheme.Fixed Nw} (h1 : F.eA = F'.eA) (h2 : F.absent = F'.absent) (keys ms σ) :
    regCall limbs F keys ms σ = regCall limbs F' keys ms σ := by
  cases F; cases F'
  obtain rfl := h1
  obtain rfl := h2
  rfl
theorem parts_root (keys ms σ) (i : Fin 7) : (fixed F₀ file P sol).root keys ms σ i =
    let c := regCall limbs (fixed F₀ file P sol) keys ms σ
    KeyLists.wd (Ran.num ((Built.indexDig limbs c c.depth 0).getD i 0)) := by
  rw [call_congr (parts_eA F₀ file P sol) (parts_absent F₀ file P sol)]
  simp only [fixed, closedForm]
theorem parts_Ms (b L) (e : Tie.read (file b.val) = some L) : (fixed F₀ file P sol).Ms b = Tie.mats L := by
  simp only [fixed, closedForm, e, Option.elim_some]
theorem parts_dig : (fixed F₀ file P sol).dig = messageDigest := by
  funext s code i
  simp only [fixed, closedForm, messageDigest, Mod.Fidelity.End.doms]

end Refine.Aggregate

import Aggregate.Built.Statement.OnCalls
import Refine.Aggregate.Statement

/-! # The bound on the code, with the inner game as an event among calls -/

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (addr Addr)

open Mod.Fidelity.End Lazy Digest.Family in
/-- **Bound, on calls.** Under the premises of Bound, the last term is the chance of the bad event among calls of the inner
hash that start at the list's salt (Built.Struck). -/
def OnCalls : Prop := ∀ files F₀ file P sol, SolverOk sol → Passed file P → F₀.eA = Built.expand → F₀.absent = Registry.absent →
  (∀ h, ∀ p ∈ pins.two_layer.TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class)) ∧ @Unpacks ⟨h, files⟩ file p) →
  ∀ b U n [Fintype (Slice U8)] [Fintype Block] (A : Forger (fixed F₀ file P sol) b U), (∀ pk, (A pk).Calls (·.isRight) n) →
    let B := reader A
    let aim (u : Fin U) (pk : Fin U → Common.Bytes) := addr (pk u)
    wholeGame files A forged ≤ Outer.error n +
      ∑ u, (∑ r, lwe module (mix module r (overStreams
          (Lazy.tester (streams Addr) Built.named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
        (mldsa65 Fips204.real b).euf .closed (Lazy.forger (streams Addr) Built.named B (aim u) (· = u) u) +
        (Lazy.player Built.named B (aim u) (· = u)).wins (Built.Struck F₀ file P sol b Built.onRequest))

/-- **Loading does not read SHA-512.** The games draw a function in its place, and the same systems load under each. So the
run of test/aggregate-run.sh, a test that loads them under SHA-512, speaks for the games too. -/
def Unhashed : Prop := ∀ h h' files,
  (∀ wanted, @api.two_layer.load ⟨h, files⟩ wanted = @api.two_layer.load ⟨h', files⟩ wanted) ∧
  ∀ c, @api.two_layer.load_for ⟨h, files⟩ c = @api.two_layer.load_for ⟨h', files⟩ c

end Refine.Aggregate

import Sylvanite.Spec.Code.Pw.Shim
import Sylvanite.Proof.Impl.Pw.WorksKit
/-! The shapes as code/sylvanite reads them. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code

/-- On the references of a suite, `Given.shim` finds every shape that `Given.code` finds. -/
theorem shim_shape {id : U8} {twice hard short k x} (hk : k.head? = some id.bv)
    (h : (Given.code id twice hard short).shape k = some x) : (Given.shim twice hard short).shape k = some x := by
  simp only [Given.code, hk, if_true] at h
  exact h

theorem Given.Shipped.shape {id g k x} (s : Given.Shipped id g) (hk : k.head? = some id.bv)
    (h : ((Given.code id g.twice g.hard g.short).shape k).map shapeV = some x) : (g.shape k).map shapeV = some x := by
  rcases s with e | e
  · rw [e]; exact h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [e, shim_shape hk hy]; rfl

open Suite Seeding Consts Nizk sylvanite_core
set_option maxRecDepth 8000
private theorem found (s : SuiteId) (ht : s.tagged) : suites.suite s.rust.id = .ok (some s.rust) := by
  cases s
  exacts [(congrArg _ (show _ = 2#u8 by decide +kernel)).trans rfl, (nomatch ht), (congrArg _ (show _ = 4#u8 by decide +kernel)).trans rfl, (nomatch ht)]

/-- The shape of an honest key. -/
protected theorem _root_.Sylvanite.SuiteId.honestShape (s : SuiteId) (ht : s.tagged) {g : Given} (h : g.Shipped s.rust.id) (kid) :
    ∃ x, (g.on s).shapes (Final.kref s.C kid) = some x ∧ x.verifiable = s.verifiable ∧ x.minReq ≤ ctBytes s.P + 8 * clFixed s.cl ∧
      ctBytes s.P + 8 * clFixed s.cl + num(digestBytes) * s.cl.l * s.cl.logN ≤ x.maxReq ∧
      x.resp = num(fpBytes) * s.P.nMain + if s.P.nChk = 0 then 0 else num(digestBytes) := by
  have k : (Final.kref s.C kid).head? = some s.rust.id.bv := by
    rw [Final.kref, List.head?_cons]; cases s <;> decide +kernel
  refine ⟨_, h.shape k ((code_shape g.twice g.hard g.short (found s ht) ?_ ?_).2 _ k (congrArg (· + 1) (length_encD _))), ?_⟩ <;>
    cases s <;> first | exact absurd ht (by decide) | decide +kernel

end Sylvanite.Impl.Pw

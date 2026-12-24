import LedgerRules.QuadSlotBytes
import LedgerRules.QuadSlotEvidence
/-! On bytes, a failure of NC among the slot's calls is a real collision or preimage of 0 of the permutation call. -/
namespace LedgerRules.ChainCircuits
open Safe
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4) {P : Par} {two cv : Bool} {d : Nat}
theorem tree_wf (l) (a b c e : W4) : WfQuad (tagQuad l) [a, b, c, e] := by unfold tagQuad; split <;> constructor
theorem link_wf {c w lo f a b e g} (h : w.toNat < 2^24 ∧ lo.toNat < 2^24 ∧ f.toNat < 2^8) :
    let x := linkC (opsQuadK net chid pk Kp) c w lo [a, b, e, g] f; WfQuad x.1 x.2 := by
  simp only [linkC, show (val (opsQuadK net chid pk Kp)).pk w lo f 0 = ⟨w, lo, f, 0⟩ from pk_eq net chid w lo f 0]
  exact .link _ _ _ _ _ _ _ _ h
theorem calls_wf' {rs : Rows W4} {files n} (hn : n ≤ 2^24) (ok : ∀ r ∈ rs, r.Wid (opsQuadK net chid pk Kp)) :
    ∀ c ∈ filesCQuad (opsQuadK net chid pk Kp) two files n ++ rowsC (opsQuadK net chid pk Kp) d rs, WfQuad c.1 c.2 := by
  intro c h
  simp only [filesCQuad, treeCQuad, rowsC, rowCQuad, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at h
  rcases h with ⟨w, hw, rfl | ⟨l, _, _, _, rfl⟩⟩ | ⟨r, mr, rfl | ⟨_, _, rfl⟩⟩
  · have : nxt two w ≤ w := by unfold nxt; split <;> omega
    exact link_wf net chid pk Kp ⟨by rw [UInt64.toNat_ofNat']; omega, by rw [UInt64.toNat_ofNat']; omega, by decide⟩
  · cases l <;> simp only [blkQuad, four] <;> exact tree_wf ..
  · exact link_wf net chid pk Kp (ok r mr)
  · exact tree_wf ..
theorem calls_wf (hP : P.Ok) {hr ports rs files n} (hn : n ≤ 2^24)
    (ok : P.ok (innerQuad (val (opsQuadK net chid pk Kp)) P cv d hr ports rs) = true) :
    ∀ c ∈ filesCQuad (opsQuadK net chid pk Kp) two files n ++ rowsC (opsQuadK net chid pk Kp) d rs, WfQuad c.1 c.2 :=
  calls_wf' net chid pk Kp hn ((innerQuad_iff _ cv d hP ..).1 ok).1.1
theorem nc_of_lanes {D : List (Call W4)} (w : ∀ c ∈ D, WfQuad c.1 c.2)
    (i : ∀ a ∈ D, ∀ b ∈ D, Kp (lanesQuad pk a.1 a.2) = Kp (lanesQuad pk b.1 b.2) → lanesQuad pk a.1 a.2 = lanesQuad pk b.1 b.2)
    (z : ∀ a ∈ D, Kp (lanesQuad pk a.1 a.2) ≠ .z) : NC (opsQuadK net chid pk Kp).H (zero (opsQuadK net chid pk Kp)) D := by
  have e : ∀ a ∈ D, (opsQuadK net chid pk Kp).H a.1 a.2 = Kp (lanesQuad pk a.1 a.2) := fun ⟨t, xs⟩ m => by
    have := w _ m
    cases this <;> simp [opsQuadK]
  refine ⟨fun a ma b mb q => ?_, fun a ma => ?_⟩
  · have := lanesQuad_inj pk (w a ma) (w b mb) (i a ma b mb (e a ma ▸ e b mb ▸ q))
    exact Prod.ext this.1 this.2
  · rw [e a ma, show zero (opsQuadK net chid pk Kp) = .z from pk_eq net chid 0 0 0 0]; exact z a ma
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.calls_wf
#print axioms LedgerRules.ChainCircuits.nc_of_lanes

import LedgerRules.QuadSlotGames
import LedgerRules.ChildJoinForm
/-! The default C = 4: dials, and the capacity of the built table. -/
namespace LedgerRules.ChainCircuits
theorem quadOk_stdFour {cv R} : Par.stdFour.QuadOk false cv 13 8 R :=
  ⟨stdFour_ok, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩
/-- up to index 1,023 any four unspent keys fill a table of 4,096 rows -/
theorem cap_four (net chid pk Kp nonce) {vs s} {ps : Ps W4} (r : Run (opsQuadK net chid pk Kp) Par.stdFour (hQuad Par.stdFour false true 13 8 4096) vs s)
    (h : ∀ v ∈ vs, v.pairs.length ≤ Par.stdFour.room) (l : ps.length = 4) (c : Par.stdFour.x vs.length ≤ 1023) :
    let o := opsQuadK net chid pk Kp; let P := Par.stdFour; let hr := (hQuad P false true 13 8 4096).root o s
    (∀ p ∈ ps, p.1 = true → ∀ w, w < P.x vs.length → (w, nfAt o P p.2.1 w) ∉ shown (acts vs) ∧ nfAt o P p.2.1 w ≠ zero o ∧
      nfAt o P p.2.1 w ≠ oneQuad (val o)) →
    let L := ChildWeights.mkTab o false (setOf P false vs) pk Kp nonce 4096 (P.x vs.length) ps
    L.R = 4096 ∧ L.HoldsK ∧ ChildWeights.w4 L.X 0 = hr ∧
      ∀ y ∈ ps.zipIdx, ChildWeights.Duty L o hr (P.x vs.length) (y.1, if owesQuad (P.x vs.length) y.1 then some y.2 else none) :=
  ChildWeights.cap_table net chid pk Kp nonce 4095 stdFour_ok false (quadOk_stdFour (R := 4096)).start r h l c
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.cap_four

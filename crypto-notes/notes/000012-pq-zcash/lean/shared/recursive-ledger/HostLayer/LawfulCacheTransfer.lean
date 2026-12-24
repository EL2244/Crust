import HostLayer.NonUnitDiskGames
import HostLayer.CoalitionWords
/-! Class I transfers to every lawful cache on all plays. -/
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
theorem meets_theft {D : Design} (X : Fam D) {priv} (L : X.Law priv) {mde g} (jo : ∀ W [DecidableEq W] o, (D W o).joint = false) (hg : g.classI = true) {u v z calls} (h : MeetsAll D mde g u v z calls) :
    MeetsAll X.design mde g u v z fun W _ o E ms => calls W o E (ms.map reM) := fun W _ o E a b d e f i j k ms w r y => by
  obtain ⟨I, L⟩ := L W o
  obtain ⟨E0, rfl⟩ : ∃ E0, E = StolenDiskClass.allE E0 := ⟨E, by cases E; simp only [StolenDiskClass.allE]; congr; exact funext fun k => funext (a k)⟩
  obtain ⟨_, s, ok, Z, rfl⟩ := (StolenDiskClass.run_sim L ms Ok.start ([], [])).left r
  refine h W o _ a b d e f i j k _ _ s ?_
  rw [winJ_solo (c := X.design W o) _ _ _ _ (jo W o)] at y; rw [winJ_solo _ _ _ _ (jo W o)]
  rw [StolenDiskClass.win_K hg]
  simp only [win, fair_put, fair0_put, Bool.and_eq_true, any_eq_true] at y ⊢
  obtain ⟨y, ⟨n, t⟩, m, z⟩ := y
  have q := mem_zipIdx_iff_getElem?.1 m
  exact ⟨y, (reN n, t), mem_zipIdx_iff_getElem?.2 (by rw [put_node, q]; rfl), (winAt_put L (sim L) ok q g (by cases g <;> first | decide | cases hg)).trans z⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.meets_theft

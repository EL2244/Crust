import Refine.MoulinMajorityFull.Proof.PartyRefCall
noncomputable section
namespace Refine.MoulinMajorityFull

theorem signerProgram_refines {G : MoulinMajority.Setup} (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext)
    (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) :
    Refines (signerProgram (G := G) E) (partyQ (qParts E)) RefTop.partyGood := fun g hg =>
  ⟨partyR E g, fun seed hedge roster c box q _ _ hq => RefTop.start_ref E hE g seed hedge roster c box q hq,
    fun x box p q h hsz z q' hq => RefCall.call_ref E hw hE laws g hg x box hsz p q h z q' hq, fun _ _ h => RefTop.disk_eq E h⟩
end Refine.MoulinMajorityFull

import MoulinUnaided.Statement.Fits
import MoulinUnaided.Proof.Box.KeyingMake
import MoulinUnaided.Proof.Box.BatchLaw
import MoulinUnaided.Proof.Box.KeyingLoose
import MoulinUnaided.Proof.Placing.Rule
import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Proof.Names.Law
import MoulinUnaided.Proof.EngineWitness.TextLive
/-! # The theorems on the programs of preprocessing and their layouts -/
namespace MoulinUnaided

theorem keygen_gives : Box.KeygenGives := Box.keygenGives
theorem batch_gives : Box.BatchGives := Box.batchGives
theorem reshare_gives : Box.ReshareGives := Box.reshareGives
theorem wide_gives : Box.WideGives := Box.wideGives
theorem placing_ok : Layout.PlacingOk := Proof.Placing.placingOk
theorem layouts_fit : Layout.LayoutsFit := fun _ t r ht => Proof.Names.fits _ ht (placing_ok _ (by
  obtain ⟨_ | ⟨P, home, no, K⟩ | _⟩ := t
  exacts [trivial, by obtain ⟨-, -, -, h1, h2, -⟩ := ht; exact ⟨by omega, by omega⟩, trivial])) r
theorem placing_ruled : Layout.Ruled := Proof.Placing.ruled
theorem keygen_on_engine : Join.KeygenOnEngine := Proof.Names.keygenOnEngine
theorem batch_on_engine : Join.BatchOnEngine := Proof.Names.batchOnEngine
theorem reshare_on_engine : Join.ReshareOnEngine := Proof.Names.reshareOnEngine
end MoulinUnaided

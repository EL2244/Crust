import Refine.Nunatak.Statement
import Refine.Nunatak.Proof.Pieces
import Refine.Nunatak.Proof.KeyTags
import Refine.Nunatak.Proof.Adder
import Refine.Nunatak.Proof.Steps
import Refine.Nunatak.Proof.Agrees
import Refine.Nunatak.Proof.Party.All
import Refine.Nunatak.Proof.Game.Top
import Refine.Nunatak.Proof.Game.Count
import Refine.Nunatak.Proof.Link.Guessed
import Refine.Nunatak.Proof.BodiesExpand
import Refine.Nunatak.Witness.Outside
import Refine.Nunatak.Witness.Bodies
import Refine.Nunatak.Witness.Adder
import Refine.Nunatak.Witness.Courier
import Refine.Nunatak.Witness.Foreign
import Refine.Nunatak.Witness.Reaches
import Refine.Nunatak.Witness.Leader
import Refine.Nunatak.Witness.Dealer
import Refine.Nunatak.Witness.Wins
/-! # The tops of the tie of nunatak's signing -/
namespace Refine.Nunatak

theorem refines : Claim := ⟨pieces, tags, adds, fun S L h => steps S L h, agrees, reads, parties⟩
theorem simulates : Code.Simulates := Code.simulates parties
theorem carried : Code.Carried := Code.carried parties
theorem counted : Code.Counted := Code.counted
theorem secure : Code.Secure := Code.secure parties
theorem forged : Code.Forged := Code.forged
theorem secureMac : Code.SecureMac := Code.secureMac secure
theorem guessed : Code.Guessed := Code.guessed
theorem securePrf : Code.SecurePrf := Code.securePrf secureMac
theorem hashBodies : Bodies := bodies
theorem bodiesRun : Joins := joins
theorem callsExist : Nonempty Code.Outside := Witness.outside
theorem streamsEnough : Witness.Streams := Witness.streams
theorem adderInputs : Witness.Adders := Witness.adders
theorem stepsHeld : Witness.Held := Witness.premises_pair
theorem honestStart : Witness.Starts := Witness.starts
theorem keysMet : ∃ K : Keys, Code.Fair K ∧ Code.Alive K ∧ Witness.Shared K := Witness.keys_met
theorem batchHanded : Witness.Handed := Witness.handed
theorem honestSigns : Witness.Signs := Witness.signs
theorem honestReaches : Witness.Reaches := Witness.reaches
theorem signsWithCorruptSecond : Witness.Inside := Witness.inside
theorem signsWithCorruptFirst : Witness.Led := Witness.led
theorem signsWithCorruptDealer : Witness.Dealing := Witness.dealt
theorem canBeWon : Witness.Wins := Witness.wins
theorem foreignRefused : Witness.Foreign := Witness.foreign
theorem constantForges : Witness.Forges := Witness.forges

end Refine.Nunatak

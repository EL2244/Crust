import Refine.SeedEngine.Statement
import Refine.SeedEngine.Proof.Family
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Keys.Guards
import Refine.SeedEngine.Proof.Lanes
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.Long
import Refine.SeedEngine.Proof.Long.Witness
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Order
import Refine.SeedEngine.Proof.Pads
import Refine.SeedEngine.Proof.PadsPrimes
import Refine.SeedEngine.Proof.Roots
import Refine.SeedEngine.Proof.Sealed.Setup
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.Tags
import Refine.SeedEngine.Proof.Tree
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Witness.Family
import Refine.SeedEngine.Witness.Keys
import Refine.SeedEngine.Witness.SealedKeys
/-! # The claims below the batch -/
namespace Refine.SeedEngine
open Proof
theorem rings : Rings := ⟨fields, joined_holds, faithful, clmul_holds, inK, listsK, inE_holds, inQ, inF_holds⟩
theorem tapes : Tapes :=
  ⟨takes, puts, copies, wides_holds, hashes, lanes_holds, kappas_holds, poursLong_holds, startsPads_holds, addsPads_holds, addsPrimes_holds, endsStrings_holds⟩
theorem keysAndNames : KeysAndNames :=
  ⟨onTerms_holds, misses_holds, stores_holds, origins_holds, streams_holds, pairs_holds, guards_holds, deals_holds, hands_holds, salts_holds, names_holds, requests_holds, admission_holds, kinds_holds, tags_holds,
    namesOrigin_holds, receipts_holds⟩
theorem setUp : SetUp := ⟨makers_holds, starts_holds, startsBeside_holds, steps_holds, finishes_holds, relays_holds, honest_holds, honestBeside_holds⟩
theorem sealedKeys : SealedKeys :=
  ⟨Sealed.forms_holds, Sealed.starts_holds, Sealed.loads_holds, Sealed.attaches_holds, Sealed.derives_holds, Sealed.salts_holds⟩
theorem sealedSetUp : SealedSetUp := ⟨Sealed.begins_holds, Sealed.ends_holds, Sealed.beginsFirm_holds, Sealed.honest_holds⟩
theorem sealedKeysMet : SealedKeysMet := ⟨Witness.sealedMet, Sealed.setupMet_holds⟩
theorem families : Families :=
  ⟨coverings_holds, forSigners_holds, onFamily_holds, missesOn_holds, storesOn_holds, dealsOn_holds, kinMet_holds⟩
theorem digitsHold : Digits := ⟨roots_holds, bitsAndTrits_holds⟩
theorem trees : Trees :=
  ⟨gammaCalls_holds, coins_holds, follows_holds, proves_holds, honestParts_holds, eqs_holds, ladders_holds, tables_holds⟩
theorem canHold : CanHold := by
  refine ⟨met_holds, fun aes => ?_, Witness.fits⟩
  obtain ⟨⟨X⟩, -, h⟩ := met_holds
  obtain ⟨Y, κ, -, -, -, -, hY, -⟩ := h X
  obtain ⟨Z, hZ, e1, e2, e3⟩ := aes_witness Y aes
  refine ⟨Z, κ, hZ, @Kem.Serves.mk κ Z (@Kem.Serves.sized κ Y hY) ?_ ?_ ?_⟩
  · intro d; have := @Kem.Serves.key κ Y hY d; unfold seed_engine.ext.kem_key at *; rwa [e1]
  · intro k c; have := @Kem.Serves.encaps κ Y hY k c; unfold seed_engine.ext.encapsulate at *; rwa [e2]
  · intro d c; have := @Kem.Serves.decaps κ Y hY d c; unfold seed_engine.ext.decapsulate at *; rwa [e3]
theorem refines : Claim := ⟨rings, tapes, keysAndNames, setUp, sealedKeys, sealedSetUp, sealedKeysMet, families, digitsHold, trees, canHold⟩
end Refine.SeedEngine

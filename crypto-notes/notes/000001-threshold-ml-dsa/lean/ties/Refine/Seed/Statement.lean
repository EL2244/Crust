import Refine.Seed.Statement.Field
import Refine.Seed.Statement.Keys
import Refine.Seed.Statement.Table
import Refine.Seed.Statement.Top
import Refine.Seed.Statement.Open
import Refine.Seed.Statement.Tree
import Refine.Seed.Statement.Log
import Refine.Seed.Statement.Hash
import Refine.Seed.Statement.Parse
import Refine.Seed.Statement.Lock
import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Names
import Refine.Seed.Statement.Links
import Refine.Seed.Statement.After
import Refine.Seed.Statement.Batch
import Refine.Seed.Statement.Setup
import Refine.Seed.Statement.Bridge
import Refine.Seed.Statement.LockTop
import Refine.Seed.Statement.SessionTop
import Refine.Seed.Statement.KeyForms
import Refine.Seed.Statement.BatchTop
import Refine.Seed.Statement.KeyEpoch

/-! # Varve's code refines the model

Each part of the claim lives in a module of Refine.Seed.Statement, and each holds under the premises that it names:
a setup in range (SetupOk), the outside calls given as pure functions that return (CallsAre, LocksAre, DigestsAre,
PadIs, Oracles), and, for the session, a member reached from Member::new, the inner call of Member::at (Ready, Reached, Holds).

Refine.Seed.Witness shows that the code as it runs meets the premises on outside calls, all but those on what ML-KEM
computes, if ML-KEM returns, the outputs of SHAKE hold enough values below 3329, and the digest of the empty part is not
that of zero bytes. It also shows that an honest run of the session, in which no call fails by chance, ends with a
certified table, from which the votes of any T parties open one seed a view, and that its first batch ends with
certified keys, which the opened values unlock. Refine.Seed.Witness.Controls adds a run with missing parties, and inputs
that the checks refuse.

SessionTop carries the session's bounds to the inner call of the code's rounds, with oracles on objects, Bridge to votes and openings on
a final table, BatchTop those of the key generation to the inner call of a batch's rounds, again with oracles on objects, and LockTop
those of sealed messages under ideal keys. KeyForms gives the law of the keys on the code's layout, and KeyEpoch
shows that this layout meets the premise of the epoch's theorems. Not claimed here: one game that joins these, and
witnesses of runs past a complaint or with a void batch.
Outside any proof: the compiler, the translators, the models of the standard library, ML-KEM, the hashes as random
oracles in the games, timing and wiping. The games' adversaries are classical. -/

namespace Refine.Seed

/-- All claims on the code of varve and varve-keys. -/
def Claim : Prop := Arithmetic ∧ Vectors ∧ Equal ∧ Packing ∧ Named ∧
  (∀ [varve.Ext], ChecksAny ∧ Unbound ∧ Hashed ∧ Reads ∧ Opens ∧ Seeds ∧ OpenSeeds ∧ Votes ∧ Reading ∧ Voting ∧ Trees ∧ Rows ∧ Tables) ∧
  Heads ∧ RowPlaces ∧ Plans ∧ Layout ∧ Sets ∧ SetsMatch ∧ Paths ∧ RowsMean ∧ OraclesOf ∧ CodeOtherIs ∧ SeedIs ∧ CodeUnique ∧ CodeHidden ∧ BoundsSmall ∧ OkAt ∧ HiddenSmall ∧ TablesExist ∧
  (∀ [varve_keys.Ext], Secrets ∧ Packs ∧ Transforms ∧ Seals ∧ Unseals ∧ KeyOpens ∧ KeyTree ∧ KeyNew) ∧ Releases ∧ Convolution ∧
  Decoder ∧ DecoderSteps ∧ Gathering ∧ Opening ∧ Spreading ∧ Interpolates ∧ AgreedSound ∧ AgreedComplete ∧ TrueValues ∧
  ListReturns ∧ SliceReturns ∧ GatheredSent ∧ Log.Claim ∧ Hash.Claim ∧ Session.Claim ∧
  NamedSigned ∧ (∀ [varve.Ext], VoterMeets) ∧ (∀ [varve_keys.Ext], Verdicts) ∧ Session.After ∧ Batch.Claim ∧ Setup.Claim ∧
  Bridge.Claim ∧ LockTop.Claim ∧ SessionTop.Claim ∧ KeyForms.Claim ∧ BatchTop.Claim ∧ KeyEpoch.Claim ∧
  ∀ [varve.Ext], Session.Names

end Refine.Seed

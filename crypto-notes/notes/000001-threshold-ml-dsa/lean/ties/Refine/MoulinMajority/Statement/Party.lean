import Refine.MoulinMajority.Statement.Online
import Rust.MoulinMajority.Funs
open Common MoulinMajority
/-! # The claims on a party's calls -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- Key generation. The party is the member whose key comes from kem. -/
def KeyGenClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ y (kem : Array U8 64#usize), CommitteeIs (G := G) c ρ y →
  let t : MoulinMajority.Task G := .keygen ρ; let parts := taskParts X y [] [] t
  (∀ j ∈ G.members ρ, keyIn y j = ownKey X kem → ∃ At : keygen.KeyGen → Stage G (Last Unit) → Prop,
    (∀ task seeds l, bytes task.val = encode parts → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → keygen.KeyGen.start c kem task seeds ⦃
      Starts At (opening X (keyRun X.K { hostKey := keyIn y }) j t parts l) ⦄) ∧
    Rounds X (_root_.Rust.fixed 64 kem.val) At (fun s x => ShareIs X s j ⟨0, 0, ρ, x.rho, x.T⟩ y x) (fun _ _ _ _ => False) keygen.KeyGen.round ∧
    Confirming X (_root_.Rust.fixed 64 kem.val) At keygen.KeyGen.confirm) ∧
  ∀ task seeds, bytes task.val ≠ encode parts ∨ (∀ j ∈ G.members ρ, keyIn y j ≠ ownKey X kem) →
    keygen.KeyGen.start c kem task seeds ⦃ r => r = .Err .Task ⦄

/-- Resharing of the key from the committee with the bytes old to committee ρ with the bytes new. give starts an old party
on its share, and take a new party on the public part. -/
def ReshareClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ old new key view (kem : Array U8 64#usize), CommitteeIs (G := G) c ρ new →
  let parts (S) := taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G)
  let Takes (S) (task : Slice U8) := (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧ bytes task.val = encode (parts S)
  let keys (i : Party G) := keyIn (if G.committee i = ρ then new else old) i
  let Runs (j : Party G) (At : reshare.Reshare → Stage G (Last Unit) → Prop) :=
    Rounds X (_root_.Rust.fixed 64 kem.val) At (fun s x => ∃ s' ∈ s, ShareIs X s' j { key with committee := ρ } new x)
      (fun s m b _ => s = none ∧ b = .last m) (fun s y _ => reshare.Reshare.round s y) ∧
    Confirming X (_root_.Rust.fixed 64 kem.val) At reshare.Reshare.confirm
  key.committee ≠ ρ →
  (∀ share j x, ShareIs X share j key old x → x.view = view →
    (keys j = ownKey X kem → ∃ At, Runs j At ∧ ∀ S task seeds l, Takes S task → j ∈ S → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → reshare.Reshare.give share c kem task seeds ⦃
      Starts At (opening X (reshareRun X.K ⟨keys, x.share, fun i => if G.committee i = ρ then [] else x.keys (G.point i)⟩ key ρ) j (.reshare S key ρ) (parts S)
        l) ⦄) ∧
    ∀ task seeds, keys j ≠ ownKey X kem ∨ (∀ S, Takes S task → j ∉ S) → reshare.Reshare.give share c kem task seeds ⦃ r => r = .Err .Task ⦄) ∧
  ∀ shared, SharedIs (G := G) X shared view key old →
    (∀ j ∈ G.members ρ, keys j = ownKey X kem → ∃ At, Runs j At ∧ ∀ S task seeds l, Takes S task → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → reshare.Reshare.take shared c kem task seeds ⦃
      Starts At (opening X (reshareRun X.K { hostKey := keys } key ρ) j (.reshare S key ρ) (parts S) l) ⦄) ∧
    ∀ task seeds, (∀ j ∈ G.members ρ, keys j ≠ ownKey X kem) ∨ (∀ S, ¬ Takes S task) →
      reshare.Reshare.take shared c kem task seeds ⦃ r => r = .Err .Task ⦄

/-- A batch on a stored share, plain or packed, and the online phases on it. -/
def BatchClaim (G : Setup) : Prop := letI := X.ext
  ∃ Ready Signs, Online (G := G) X Ready Signs ∧ ∀ share j key y x, ShareIs X share j key y x →
  let parts (S K) := taskParts X y [] x.view (.batch S key K : MoulinMajority.Task G)
  let Takes (S K) (task : Slice U8) := (Task.batch S key K : MoulinMajority.Task G).Ok ∧ j ∈ S ∧ bytes task.val = encode (parts S K)
  (∃ At : prepare.Prepare prepare.Either → Stage G (Last (OutputShares × ReadyBatch)) → Prop,
    (∀ S K task seed l, Takes S K task → Given none 2 [seed] l → prepare.PrepareEither.start share task seed ⦃
      Starts At (opening X (batchRun X.K { share := x.share, keys := fun i => x.keys (G.point i) } key) j (.batch S key K) (parts S K)
        l) ⦄) ∧
    Rounds X none At (fun _ _ => False)
      (fun b m e H => match e with | .last z => b = none ∧ m = z | .done (keep, p) => m = [] ∧ ∃ b' ∈ b, Ready b' H keep p)
      (fun s y _ => prepare.Prepare.round prepare.Either.Insts.Moulin_majorityPrepareProgram s y) ∧
    (∀ s k l, At s (.waits k) → Given none 3 [] l → prepare.Prepare.disclose prepare.Either.Insts.Moulin_majorityPrepareProgram s ⦃ r =>
      match next X (k none) l with
      | .done (.error .shown) l' => l'.left = some (r.map (bytes ·.val)) ∧ r.isSome | .done (.error .over) _ => r = none | _ => False ⦄) ∧
    ∀ s, At s .ended → prepare.Prepare.disclose prepare.Either.Insts.Moulin_majorityPrepareProgram s ⦃ r => r = none ⦄) ∧
  ∀ task seed, (∀ S K, ¬ Takes S K task) → prepare.PrepareEither.start share task seed ⦃ r => r = .Err .Task ⦄

/-- The bytes have the form of a stored share. -/
def Readable (b : Bytes) : Prop := ∃ (view y rho keys : Bytes) (t n i : ℕ) (T v : Vals), view.length = 64 ∧ 3 ≤ t ∧ t ≤ n ∧ n ≤ 128 ∧
  Formed t n y ∧ 1 ≤ i ∧ i ≤ n ∧ rho.length = 32 ∧ keys.length = 64 * n ∧
  b = recorded X (encode [view, y, le 1 i, rho, MoulinMajority.pack [(true, 1536)] T, MoulinMajority.pack [(false, 2944)] v, MoulinMajority.pack [(true, 1280)] v, keys])
/-- Committees and shares as bytes. -/
structure Storage (G : Setup) : Prop where
  committee : letI := X.ext; ∀ y : Slice U8, committee.Committee.read y ⦃ r => let b := bytes y.val; let t := (b.getD 0 0).val; let n := (b.getD 1 0).val
    if 3 ≤ t ∧ t ≤ n ∧ n ≤ 128 ∧ Formed t n b then ∃ c ∈ r, bytes c.bytes.val = b ∧ OwnForm c.form t else r = none ⦄
  write : letI := X.ext; ∀ s (j : Party G) key y x, ShareIs X s j key y x → moulin_majority.committee.Share.write s ⦃ r => bytes r.val = storedBytes X y j x ⦄
  /-- read takes the bytes of a share and no others, and write gives them back. -/
  read : letI := X.ext; ∀ b : Slice U8, moulin_majority.committee.Share.read b ⦃ r => (r.isSome ↔ Readable X (bytes b.val)) ∧
    (∀ s ∈ r, moulin_majority.committee.Share.write s ⦃ v => v.val = b.val ⦄) ∧ ∀ s (j : Party G) key y x, ShareIs X s j key y x →
      bytes b.val = storedBytes X y j x → ∃ s' ∈ r, ShareIs X s' j key y x ⦄

def PartyClaim : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (X : Tables), Laid G → Sized X.K →
  KeyGenClaim X G ∧ ReshareClaim X G ∧ BatchClaim X G ∧ Storage X G
end Refine.Moulin

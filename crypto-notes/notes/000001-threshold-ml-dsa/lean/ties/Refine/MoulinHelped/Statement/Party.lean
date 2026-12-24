import Refine.MoulinHelped.Statement.Online
open Common MoulinHelped
/-! # The claims on a party's calls -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)

/-- Key generation, which ends with the tag test. The party is the member whose key comes from kem. -/
def KeyGenClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ y (kem : Array U8 64#usize), CommitteeIs (G := G) c ρ y →
  let t : MoulinHelped.Task G := .keygen ρ; let parts := taskParts X y [] [] t
  (∀ j ∈ G.members ρ, keyIn y j = ownKey X kem → ∃ At : moulin_helped.keygen.KeyGen → Stage G (Last Unit) → Prop,
    (∀ task seeds l, bytes task.val = encode parts → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → moulin_helped.keygen.KeyGen.start c kem task seeds ⦃
      Starts At (opening X (keyRun X.K { hostKey := keyIn y }) j t parts l) ⦄) ∧
    Rounds X (_root_.Rust.fixed 64 kem.val) At (fun s x => ShareIs X s j ⟨0, 0, ρ, x.rho, x.T⟩ y x) (fun _ _ _ _ => False) moulin_helped.keygen.KeyGen.round ∧
    Confirming X (_root_.Rust.fixed 64 kem.val) At moulin_helped.keygen.KeyGen.confirm) ∧
  ∀ task seeds, bytes task.val ≠ encode parts ∨ (∀ j ∈ G.members ρ, keyIn y j ≠ ownKey X kem) →
    moulin_helped.keygen.KeyGen.start c kem task seeds ⦃ r => r = .Err .Task ⦄
/-- A committee of another protocol is refused. -/
def KeyGenRefuses : Prop := letI := X.ext; ∀ c (kem : Array U8 64#usize) task seeds, ¬ Ours c →
  moulin_helped.keygen.KeyGen.start c kem task seeds ⦃ r => r = .Err .Task ⦄

/-- Resharing of the key from the committee with the bytes old to committee ρ with the bytes new. give starts an old party
on its share, and take a new party on the public part. -/
def ReshareClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ old new key view (kem : Array U8 64#usize), CommitteeIs (G := G) c ρ new →
  let parts (S) := taskParts X old new view (.reshare S key ρ : MoulinHelped.Task G)
  let Takes (S) (task : Slice U8) := (Task.reshare S key ρ : MoulinHelped.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧ bytes task.val = encode (parts S)
  let keys (i : Party G) := keyIn (if G.committee i = ρ then new else old) i
  let Runs (j : Party G) (At : moulin_helped.reshare.Reshare → Stage G (Last Unit) → Prop) :=
    Rounds X (_root_.Rust.fixed 64 kem.val) At (fun s x => ∃ s' ∈ s, ShareIs X s' j { key with committee := ρ } new x)
      (fun s m b _ => s = none ∧ b = .last m) (fun s y _ => moulin_helped.reshare.Reshare.round s y) ∧
    Confirming X (_root_.Rust.fixed 64 kem.val) At moulin_helped.reshare.Reshare.confirm
  key.committee ≠ ρ →
  (∀ share j x, ShareIs X share j key old x → x.view = view →
    (keys j = ownKey X kem → ∃ At, Runs j At ∧ ∀ S task seeds l, Takes S task → j ∈ S → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → moulin_helped.reshare.Reshare.give share c kem task seeds ⦃
      Starts At (opening X (reshareRun X.K ⟨keys, x.share, fun i => if G.committee i = ρ then [] else x.keys (G.point i)⟩ key ρ) j (.reshare S key ρ) (parts S)
        l) ⦄) ∧
    ∀ task seeds, keys j ≠ ownKey X kem ∨ (∀ S, Takes S task → j ∉ S) → moulin_helped.reshare.Reshare.give share c kem task seeds ⦃ r => r = .Err .Task ⦄) ∧
  ∀ shared, SharedIs (G := G) X shared view key old →
    (∀ j ∈ G.members ρ, keys j = ownKey X kem → ∃ At, Runs j At ∧ ∀ S task seeds l, Takes S task → Given (_root_.Rust.fixed 64 kem.val) 0 seeds.val l → moulin_helped.reshare.Reshare.take shared c kem task seeds ⦃
      Starts At (opening X (reshareRun X.K { hostKey := keys } key ρ) j (.reshare S key ρ) (parts S) l) ⦄) ∧
    ∀ task seeds, (∀ j ∈ G.members ρ, keys j ≠ ownKey X kem) ∨ (∀ S, ¬ Takes S task) →
      moulin_helped.reshare.Reshare.take shared c kem task seeds ⦃ r => r = .Err .Task ⦄
/-- A share that is not whole, or a committee of another protocol, is refused. -/
def ReshareRefuses : Prop := letI := X.ext;
  (∀ share c (kem : Array U8 64#usize) task seeds, 1 < share.public.committee.bytes.val.length → ¬ (WholeShare share ∧ Ours c) →
    moulin_helped.reshare.Reshare.give share c kem task seeds ⦃ r => r = .Err .Task ⦄) ∧
  ∀ shared c (kem : Array U8 64#usize) task seeds, ¬ (Ours shared.committee ∧ Ours c) →
    moulin_helped.reshare.Reshare.take shared c kem task seeds ⦃ r => r = .Err .Task ⦄

/-- A batch on a stored share, plain or packed, its deposit, and the online phases on it. -/
def BatchClaim (G : Setup) : Prop := letI := X.ext
  ∃ Ready Erased AtLong AtShort, Online (G := G) X Ready Erased AtLong AtShort ∧ ∀ share j key y x, ShareIs X share j key y x →
  let parts (S K) := taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)
  let Takes (S K) (task : Slice U8) := (Task.batch S key K : MoulinHelped.Task G).Ok ∧ j ∈ S ∧ bytes task.val = encode (parts S K)
  (∃ At : moulin_helped.deposit.Prepare → Stage G (Last (OutputShares × ReadyBatch × Bytes)) → Prop,
    (∀ S K task seed l, Takes S K task → Given none 2 [seed] l → moulin_helped.deposit.Prepare.start share task seed ⦃
      Starts At (opening X (batchRun X.K { share := x.share, keys := fun i => x.keys (G.point i) } key) j (.batch S key K) (parts S K)
        l) ⦄) ∧
    Rounds X none At (fun _ _ => False)
      (fun b m e H => match e with | .last z => b = none ∧ m = z | .done (keep, p, z) => m = z ∧ ∃ b' ∈ b, Ready b' H keep p)
      (fun s y _ => moulin_helped.deposit.Prepare.round s y) ∧
    (∀ s k l, At s (.waits k) → Given none 3 [] l → moulin_helped.deposit.Prepare.disclose s ⦃ r =>
      match next X (k none) l with
      | .done (.error .shown) l' => l'.left = some (r.map (bytes ·.val)) ∧ r.isSome | .done (.error .over) _ => r = none | _ => False ⦄) ∧
    ∀ s, At s .ended → moulin_helped.deposit.Prepare.disclose s ⦃ r => r = none ⦄) ∧
  ∀ task seed, (∀ S K, ¬ Takes S K task) → moulin_helped.deposit.Prepare.start share task seed ⦃ r => r = .Err .Task ⦄
/-- A share that is not whole is refused. Each committee that the code reads has two bytes or more. -/
def BatchRefuses : Prop := letI := X.ext; ∀ share task seed, 1 < share.public.committee.bytes.val.length → ¬ WholeShare share →
  moulin_helped.deposit.Prepare.start share task seed ⦃ r => r = .Err .Task ⦄

/-- The bytes of a committee that helped Moulin takes: 1 ≤ f < t, max(t, 2f + 1) ≤ n ≤ 128. -/
def CommitteeBytes (t n f : ℕ) (y : Bytes) : Prop := 1 ≤ f ∧ f < t ∧ t ≤ n ∧ 2 * f + 1 ≤ n ∧ n ≤ 128 ∧ Formed t n f y
/-- The bytes have the form of a stored share. -/
def Readable (b : Bytes) : Prop := ∃ (view y rho keys : Bytes) (t n f i : ℕ) (T v : MoulinMajority.Vals), view.length = 64 ∧
  CommitteeBytes t n f y ∧ 1 ≤ i ∧ i ≤ n ∧ rho.length = 32 ∧ keys.length = 64 * n ∧
  b = recorded X (encode [view, y, le 1 i, rho, MoulinHelped.pack [(true, 1536)] T, MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] v, keys])
/-- Committees and shares as bytes. -/
structure Storage (G : Setup) : Prop where
  committee : letI := X.ext; ∀ y : Slice U8, moulin_helped.committee.read y ⦃ r => let b := bytes y.val
    let t := (b.getD 0 0).val; let n := (b.getD 1 0).val; let f := (b.getD 3 0).val
    if CommitteeBytes t n f b then ∃ c ∈ r, bytes c.bytes.val = b ∧ OwnForm c.form f else r = none ⦄
  write : letI := X.ext; ∀ s (j : Party G) key y x, ShareIs X s j key y x → moulin_majority.committee.Share.write s ⦃ r => bytes r.val = storedBytes X y j x ⦄
  /-- read takes the bytes of a share and no others, and write gives them back. -/
  read : letI := X.ext; ∀ b : Slice U8, moulin_helped.committee.read_share b ⦃ r => (r.isSome ↔ Readable X (bytes b.val)) ∧
    (∀ s ∈ r, moulin_majority.committee.Share.write s ⦃ v => v.val = b.val ⦄) ∧ ∀ s (j : Party G) key y x, ShareIs X s j key y x →
      bytes b.val = storedBytes X y j x → ∃ s' ∈ r, ShareIs X s' j key y x ⦄

def PartyClaim : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (X : Tables), Laid G → Sized X.K →
  KeyGenClaim X G ∧ ReshareClaim X G ∧ BatchClaim X G ∧ Storage X G ∧ KeyGenRefuses X ∧ ReshareRefuses X ∧ BatchRefuses X
end Refine.Helped

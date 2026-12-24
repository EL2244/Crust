import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Held
import Refine.MoulinMajority.Statement.Step
import Rust.MoulinMajority.Ext
open Common MoulinMajority
/-! # How the values of the code are read as values of the model -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

/-- The calls that leave the code: the five hash functions and ML-KEM, from the tables. -/
@[reducible] def Tables.ext : moulin_majority.Ext where
  toExt := X.core
  ext_kem_key seed := vec (X.K.gen (_root_.Rust.fixed 64 seed.val)).1
  ext_encapsulate key coins := .ok (if X.K.key (bytes key.val) then
    let y := X.K.enc (bytes key.val) (_root_.Rust.fixed 32 coins.val); some (arr _ (fix _ y.1), arr _ y.2) else none)
  ext_decapsulate seed ct := .ok (arr _ (X.K.dec (X.K.gen (_root_.Rust.fixed 64 seed.val)).2 (bytes ct.val)))
/-- The lengths of ML-KEM-1024: keys and ciphertexts have 1,568 bytes, and the test of a ciphertext is its length. -/
structure Sized (K : Kem) : Prop where
  (key : ∀ d, (K.gen d).1.length = 1568) (made : ∀ ek r, K.key ek → (K.enc ek r).1.length = 1568) (ct : ∀ y, K.ct y ↔ y.length = 1568)
/-- What the claims take of the setup: its test, and indices 1 to N in each committee. -/
structure Laid (G : Setup) : Prop where (ok : G.Ok) (dense : ∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ))

/-- The bytes of a committee: T, N, the parameter byte, N distinct keys and 96 bytes of context. -/
def Formed (t n : ℕ) (y : Bytes) : Prop := y.take 3 = [t, n, 97].map (.ofNat 256) ∧ y.length = 3 + 1568 * n + 96 ∧
  ((List.range n).map fun p => (y.drop (3 + 1568 * p)).take 1568).Nodup
def keyIn (y : Bytes) (j : Party G) : Bytes := (y.drop (3 + 1568 * (G.point j - 1))).take 1568
/-- The form that majority Moulin gives a committee with threshold t. -/
def OwnForm (f : committee.Form) (t : ℕ) : Prop := f.header.val = 3 ∧ f.context.val = 96 ∧ f.f.val = (t - 1) / 2 ∧
  bytes f.version.val = text "moulin-m-1" ∧ nats f.held.val = [2944, 1280] ∧ f.key_extra.val.map (nats ·.val) = [[0, 0], [0, 0]]
/-- c is committee number ρ of the setup, with the bytes y. The parameter byte 97 names the small parameter set. -/
def CommitteeIs (c : committee.Committee) (ρ : ℕ) (y : Bytes) : Prop :=
  bytes c.bytes.val = y ∧ Formed (G.threshold ρ) #(G.members ρ) y ∧ (G.members ρ).Nonempty ∧ OwnForm c.form (G.threshold ρ) ∧ G.params ρ = .c32
/-- s is the public part of the sharing named view of the key, on the committee with the bytes y. -/
def SharedIs (s : committee.Shared) (view : Bytes) (key : KeyInfo) (y : Bytes) : Prop :=
  bytes s.name.val = view ∧ CommitteeIs (G := G) s.committee key.committee y ∧ PublicKeyIs s.key key.rho (X.ora (.a key.rho)) key.t
/-- s is party j's share x of the key. -/
structure ShareIs (s : committee.Share) (j : Party G) (key : KeyInfo) (y : Bytes) (x : Stored) : Prop where
  (shared : SharedIs (G := G) X s.public x.view key y) (key' : x.rho = key.rho ∧ x.T = key.t) (home : G.committee j = key.committee)
  (index : s.index.val = G.point j) (modP : HoldsP s.mod_p.val 2944 x.share) (modQ : HoldsQ s.mod_q.val 1280 x.share)
  (rest : x.share = cut (2944, 1280) x.share)
  (keys : bytes s.pair_keys.val = (List.range #(G.members key.committee)).flatMap fun p => x.keys (p + 1)) (sized : ∀ p, (x.keys p).length = 64)
/-- The bytes y and then their hash. -/
def recorded (y : Bytes) : Bytes := y ++ List.ofFn (X.hashOf "record" [y])
/-- The bytes of a stored share. -/
def storedBytes (y : Bytes) (j : Party G) (x : Stored) : Bytes :=
  recorded X <| encode [x.view, y, le 1 (G.point j), List.ofFn x.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth x.T)), MoulinMajority.pack [(false, 2944)] x.share,
    MoulinMajority.pack [(true, 1280)] x.share, (List.range #(G.members (G.committee j))).flatMap fun p => x.keys (p + 1)]

/-- The hash of a key, and the parts of a task, where old and new are the bytes of its committees and view names its sharing. -/
def keyHashAt (key : KeyInfo) : Bytes := let T := ofQ (nth key.t)
  List.ofFn (X.hashOf "key" [List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] T,
    List.ofFn (X.hashOf "image" [MoulinMajority.pack [(true, 1536)] (ofQ (nth ((X.ora (.a key.rho)).app fun i => (T i).2)))])])
def taskParts (old new view : Bytes) (t : MoulinMajority.Task G) : List Bytes :=
  let head (kind : Fin 256) := [text "moulin-m-1", [kind], le 1 t.attempts, List.ofFn (X.hashOf "cohort" [old])]
  let numbers := t.partyList.map G.point
  match t with
  | .keygen _ => head 1 ++ [counted numbers, []]
  | .batch _ key K => if K.slots = 0 then head 2 ++ [counted numbers, view, keyHashAt X key]
      else head 4 ++ [counted numbers, view, le 1 K.slots ++ le 1 K.signerCount, keyHashAt X key]
  | .reshare _ key _ => head 3 ++ [le 1 numbers.length ++ numbers.flatMap (le 2), view, List.ofFn (X.hashOf "cohort" [new]), keyHashAt X key]
/-- A reply on the wire: the length of the common part in four bytes, the common part, and the private part. -/
def unframe (y : Bytes) : Bytes × Bytes := ((y.drop 4).take (integer (y.take 4)), (y.drop 4).drop (integer (y.take 4)))
/-- The line l holds what the caller gives a call: the seed of the ML-KEM key, where the session reads it, and seeds of
randomness. The count of the first seed names its purpose: 0 at the start of key generation and resharing, 2 at the start
of a batch, and 3 in a round. -/
def Given (kem : Option Dig) (first : ℕ) (seeds : List (Array U8 64#usize)) (l : Line) : Prop :=
  l.left = none ∧ l.stored = none ∧ (∀ s ∈ kem, l.host.seed = s) ∧ l.host.calls = first ∧
    ∀ n (h : n < seeds.length), l.host.tape n = _root_.Rust.fixed 64 seeds[n].val
/-- The kind of abort names the halt, and a complaint holds the byte left for the coordinator. -/
def Names (a : Abort) (h : Halt) (l : Line) : Prop := match h with
  | .refused => a = .Task | .malformed => a = .Malformed | .changed => a = .OwnEntryChanged | .falseTag => a = .FalseTag
  | .spent => a = .Spent | .blame => ∃ i, a = .Complaint i ∧ l.left = some (some [byte i])
  | .failed .noSquare => a = .NoSquare | .failed .noBit => a = .NoBit | .failed .badCoin => a = .BadCoin
  | .failed .inconsistent => a = .Inconsistent | .failed .falseRelation => a = .FalseRelation | .failed .retry => a = .Retry
  | .shown | .over => False
end Refine.Moulin

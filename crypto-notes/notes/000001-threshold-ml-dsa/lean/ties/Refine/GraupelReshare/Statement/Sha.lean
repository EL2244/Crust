import Refine.GraupelReshare.Statement.Kmac
import Refine.GraupelReshare.Witness.GameStatement
import Refine.Graupel.Statement.Sha
/-! # The term on collisions across resharing, at SHA3-512

The model's hash is SHA3-512 on labelled strings, and blocks follow the law Blocks of Refine.Graupel.Statement.Sha. The dealt key has
two names in the model and one string in the crate. The names meet only if a run ends with the table's hash as its handle. If that
hash is SHA3-512 under the label of tables (hash::table of src/hash.rs, which is not translated), this is a collision too. The
solver lists the strings of all inputs that honest machines hash, and searches all pairs. The claims are for classical adversaries. -/
noncomputable section
namespace Refine.GraupelReshare.Sha
open Classical Finset Common Common.Threshold Rust _root_.Graupel Graupel.Reshare MeasureTheory
open Refine.Graupel.Hash (hashBytes)
open Refine.Graupel.Sha (Blocks)
open Hash (runInput)
open Fips204.Keccak (sha3)
variable {E : Evaluator} {L : Line} (M : Mlkem) (F : Prims E L Capsule)

/-- The hash is the standard one, where τ gives the hash of a table. -/
def Standard (τ : Published → Digest) : Prop :=
  Refine.Graupel.Hash.StandardHash F.base.hash ∧ Hash.StandardHash τ (fun x => F.hash (.inr x)) ∧
  ∀ pub T N, T < 256 → N < 256 → F.hash (.inl (.sharing pub T N)) = F.hash (.inr (.group pub T N (τ pub)))
/-- The last string that is hashed for a table, on the bytes s. -/
def tableString (s : Bytes) : Bytes := hashBytes ("graupel/table", [s])
variable {F} in
/-- The strings that the crates hash for an input. -/
def strings (W : Blocks F.base) (τ : Published → Digest) : Hashed E L → List Bytes
  | .inl (.sharing pub T N) => ((runInput (L := L) τ (.group pub T N (τ pub))).map hashBytes).toList
  | .inl x => W.strings x
  | .inr x => ((runInput τ x).map hashBytes).toList
variable (C : Finset (Seat L)) (A : Reshare.Adversary (kem := M.kem) F)
/-- The run of toCollision, which returns the table and all inputs of the hash. -/
def traced : Closed (Published × List (Hashed E L)) :=
  ((players (kem := M.kem) F C fun _ g => pure (g.log.pub.1.toPublished, g.trace.hashed)).comp (real (kem := M.kem) F C fun o _ => o)).run A ()
variable (W : Blocks F.base) (τ : Published → Digest) (s : Published → Bytes)
/-- A search among the strings of these inputs and of the table. -/
def finder : Closed (Option (Bytes × Bytes)) := (fun y => let l := tableString (s y.1) :: y.2.flatMap (strings W τ)
  (l ×ˢ l).find? fun z => z.1 ≠ z.2 ∧ sha3 64 z.1 = sha3 64 z.2) <$> traced M F C A
/-- The chance that a handle is the table's hash, while this is not the hash of a short string under the label of tables. -/
def stray : ℝ := odds ((fun y => decide ((∃ v l, .inr (.handle v l) ∈ y.2 ∧ F.hash (.inr (.handle v l)) = τ y.1) ∧
  ¬ ((s y.1).length < 2 ^ 61 ∧ τ y.1 = fix 64 (sha3 64 (tableString (s y.1)))))) <$> traced M F C A)
/-- For each adversary on the model's game, the term on collisions is at most the chance of a collision of SHA3-512, plus stray,
which is 0 if the hash of each table is formed under its label. -/
def Step : Prop := ∀ (E : Evaluator) (L : Line) (M : Mlkem) (F : Prims E L Capsule) C A (W : Blocks F.base) τ s, Standard F τ →
  (∀ r : L.Place, L.t r ≤ 128 ∧ L.n r ≤ 128) → L.last < 2 ^ 64 →
  collision (kem := M.kem) F ((toCollision (kem := M.kem) F C).run A ()) ≤
    Refine.Graupel.Sha.collision (finder M F C A W τ s) + stray M F C A τ s ∧
  ((∀ pub, (s pub).length < 2 ^ 61 ∧ τ pub = fix 64 (sha3 64 (tableString (s pub)))) → stray M F C A τ s = 0)
/-- The bounds of Kmac.Joined, with the term on the hash at SHA3-512. -/
def Joined : Prop := ∀ (D : Deployment) (W : Blocks D.F.base) τ s (moment : Moment) (C : Finset (Seat D.L)) (ε : ℝ) (A : D.Attacker)
  (qH m n : ℕ), Standard D.F τ → Hash.StandardPrf D.F.prf → 2 ^ 24 ≤ n → Fits C → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) m) → let B := D.relay A
  ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, D.forgeAt moment C A W ≤ g W) ∧ ∫ W, g W ∂tables ≤ Kmac.boundWith D.M D.F C B ε qH m
    (Kmac.outer D.M D.F C moment B n m (Refine.Graupel.Sha.collision (finder D.M D.F C B W τ s) + stray D.M D.F C B τ s)) moment
/-- The premises of Joined are met together at the error 2 ^ (-130.91), with one corrupt machine in each committee. In the proof the
deployment is that of Witness.deploys with BlockHash on the streams of a block, and each table has the hash 0. -/
def Met : Prop := ∃ (D : Deployment) (τ : _), Nonempty (Blocks D.F.base) ∧ Standard D.F τ ∧ Hash.StandardPrf D.F.prf ∧
  D.E.Correct (2 ^ (-130.91 : ℝ)) ∧ (∀ T, ∃ α, D.E.passes (D.E.eval T α)) ∧ Fits {s : Seat D.L | s.2 = 2}
end Refine.GraupelReshare.Sha

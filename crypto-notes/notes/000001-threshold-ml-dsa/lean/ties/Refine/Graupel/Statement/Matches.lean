import Refine.Graupel.Statement.Hash
import Graupel.Statement.Liveness
import Fips204.Statement.Derived
/-! # The coordinator's specification is the model's honest coordinator

Statement/Coordinator says what the crate's coordinator computes. Graupel.Live runs an honest coordinator as a program
of the game. When the signers answer in the right form, the program's values are those of the specification. At a
failed opening the crate ends the session, and the program leaves that to the signers. -/
noncomputable section
namespace Refine.Graupel
open Classical Finset Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (O : (z : Oracle) → z.Ans) (t : Task)

/-- How the game answers each move. -/
abbrev Answers := (x : Move (scheme F T N)) → x.Reply
variable {F T N} in
/-- Signer j answers the input x of the run with f j. -/
def Says (g : Answers F T N) (run : ℕ) (x : Command types ⊕ Input) (f : Party → Output) : Prop :=
  ∀ j ∈ t.signers, (g (.step j run x)).map (·.1) = some (f j)
/-- One entry for each signer. -/
def listed {β : Type} (f : Party → β) : ByParty β := fun j => if j ∈ t.signers then some (f j) else none
/-- The pick at place j for the rounded w: the offset, c~ and c. -/
def picked (A : Mat) (μ : Bytes) (w : Rounded) (j : Fin 16) : Fin 8192 × Pick :=
  let ct := take 48 (O (.H (rankedPoints A μ w j)))
  (bestOffset A w j, fix 48 ct, sampleInBall (O (.H ct)))
/-- The candidate signature from c~, c, w₁ and z. -/
def candidate (pk : PK) (y : Pick) (w₁ : Vec 6 (ZMod 16)) (z : Vec 5 Fq) : Sig := ⟨List.ofFn y.1, z, hint pk y.2 w₁ z⟩

/-- The three parts of the honest coordinator: preprocessing, W1 and W2, and W3. -/
def Coordinates (g : Answers F T N) : Prop :=
  (∀ c o rid y, t.signers.Nonempty → Says t g 0 (.inl (.other (.inl t))) (fun j => .coinCommitment (c j)) →
    Says t g 0 (.inr (.coinCommitments (listed t c))) (fun j => .coinOpener (o j)) →
    Says t g 0 (.inr (.coinOpeners (listed t o))) (fun j => .commitments rid (y j)) →
    value g 0 (prepare F T N t) = (rid, collected t y)) ∧
  (∀ pk I msg rid x view (y : Party → ByAttempt Opener × ByParty Key) v, value g 0 (prepare F T N t) = (rid, x) →
    Shaped t x → (∀ a ∈ I, t.Has a) → (∀ j, On (· ∈ I) (y j).1) →
    Says t g 1 (.inl (.sign (request T N pk t rid I msg))) (fun j => .openers view (y j).1 (y j).2) →
    let o := unmasked O t view y; let μ := take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))
    let live (a : Attempt) := if a ∈ I then let w := openedW O t rid x o a; (chosen O pk.A μ w).map (w, ·) else none
    (∀ a j, ∀ r ∈ o a j, (x a).2 j = some (O (.wCommit rid a j r)).1) →
    Says t g 1 (.inr (.openers o)) (fun j => .valueShares (v j)) → value g 0 (firstRounds F T N pk t I msg) =
      ⟨rid, fun a => (live a).map fun p => (p.1, picked O pk.A μ p.1 p.2), fun a => (live a).map fun _ => returned t v a⟩) ∧
  ∀ pk (r : Live.Record) (y : Party → ByAttempt (LockShare × ResponseShare)), Says t g 1 (.inr (.values r.values)) (fun j => .responseShares (y j)) →
    value g 0 (lastRound F T N pk t r) = fun a => (r.picks a).map fun p => candidate pk p.2.2
      (roundedHigh (offsetPoint pk.A p.1 p.2.1)) (response O t r.rid a p.2.1 fun j => (y j a).getD 0)
/-- On the standard oracles, where ExpandA ends and c has its full weight, the stock call gives the encoded candidate
exactly if the verifier of the games accepts it and its hint leads back to w₁. -/
def Delivered : Prop := ∀ σ O (pk : PK) msg (ct : Seed) w₁ z, Hash.Standard σ O → pk.A = O (.expandA pk.rho) →
  (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn pk.rho)).isSome →
  let c := sampleInBall (O (.H (List.ofFn ct)))
  let s := candidate pk (ct, c) w₁ z
  let u := pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
  let passes := value O 0 (accepts (fun x => call (Oracle.H x)) 55 pk msg s) ∧ (fun i => useHint (s.h i) (u i)) = w₁
  card {k | c k ≠ 0} = 49 → Hash.stock pk.encode (take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))) ct (centred z) w₁ =
    ite passes (some (Fips204.encodeSig s)) none
/-- Both parts. -/
def Matches : Prop := (∀ E (F : Primitives E) T N O t (g : Answers F T N), (∀ z, g (.oracle z) = O z) →
  Coordinates F T N O t g) ∧ Delivered
end Refine.Graupel

import Graupel.Flat.Statement.Claim
import Graupel.Statement.Liveness
/-! # Flat Graupel: programs that play the game

The programs below are adversaries of the real game. One is a coordinator, which runs the steps in order and reports true or false values. The other is a forger
with unbounded time, which the model allows, since it counts calls and no steps of
computation. No claim here gives the chance that either program wins. Each run is the first batch and the first request on fresh states, and the corrupt parties are silent.
Common.Threshold asks for a claim of the form Model.Reaches, in which corrupt parties run their code, and none is stated. The one claim, SameGame, says that the
game with other steps is the real game at the steps of the scheme, and Run/Game has its proof. -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Opens)
open Graupel.Live (offset hint highPart)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

abbrev Player (α : Type) := Prog (Move (scheme F T N)) Move.Reply α
def asks (p : Prog Oracle Oracle.Ans α) : Player F T N α := p.via fun z => call (Move.oracle z)
def shake (x : Bytes) : Player F T N Out := call (Move.oracle (Sum.inl (Top.inner (.inl (.H x)))))
/-- Finds a short vector that opens the key by search, and signs with the nonce 0. Its time is unbounded. -/
def breaker (pk : PK) (msg : Bytes) : Player F T N (Forgery types) := do
  let ct := take 48 (← shake F T N ((← digest (shake F T N) pk msg) ++ w1Encode 0))
  pure ⟨⟨pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (← shake F T N ct)) (epsilon (Opens pk)), fun _ => false⟩⟩

/-! ## The coordinator -/
/-- Gives the input x j to each party j of the list, and collects the replies. -/
def rounds (run : ℕ) (x : Party → Command types ⊕ Input) : List Party → Player F T N (ByParty Output)
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Move.step (S := scheme F T N) j run (x j)); let r ← rounds run x l
    pure (update r j (y.map (·.1)))
/-- The same input for each party. -/
abbrev round (run : ℕ) (x : Command types ⊕ Input) := rounds F T N run fun _ => x
def commitmentIn : Option Output → Option Digest | some (.coinCommitment c) => some c | _ => none
def openerIn : Option Output → Option Opener | some (.coinOpener o) => some o | _ => none
def bodiesIn : Option Output → Digest × ByAttempt Rounded | some (.bodies rid y) => (rid, y) | _ => (0, fun _ => none)
def keysIn : Option Output → ByAttempt KeyShare | some (.keyShares y) => y | _ => fun _ => none
def valuesIn : Option Output → ByAttempt ValueShare | some (.valueShares y) => y | _ => fun _ => none
def responsesIn : Option Output → ByAttempt (LockShare × ResponseShare)
  | some (.responseShares y) => fun a => (y a).map (·.2) | _ => fun _ => none
/-- Steps P1 and P2, in run 0. The result is the lists of commitments and openers. -/
def tossing (t : Task) : Player F T N (ByParty Digest × ByParty Opener) := do
  let r ← round F T N 0 (.inl (.other (.inl t))) t.signers.toList
  let L j := commitmentIn (r j)
  (fun r => (L, fun j => openerIn (r j))) <$> round F T N 0 (.inr (.coinCommitments L)) t.signers.toList
/-- Step P3. The result is the batch's identifier with the sums W of the bodies. -/
def fixing (t : Task) (o : ByParty Opener) : Player F T N (Digest × (Attempt → Rounded)) :=
  (fun r => ((bodiesIn (t.signers.toList.head?.bind r)).1, fun a => ∑ j, ((bodiesIn (r j)).2 a).getD 0)) <$>
    round F T N 0 (.inr (.coinOpeners o)) t.signers.toList
def gather (t : Task) : Player F T N (Digest × (Attempt → Rounded)) := tossing F T N t >>= fun l => fixing F T N t l.2
/-- These steps, and End. -/
def prepare (t : Task) : Player F T N (Digest × (Attempt → Rounded)) := do
  let b ← gather F T N t
  (fun _ => b) <$> round F T N 0 (.inr (.sums b.2)) t.signers.toList
def request (pk : PK) (t : Task) (rid : Digest) (I : Finset Attempt) (msg : Bytes) : Request types :=
  ⟨⟨pk, committee T N⟩, t.signers, msg, .inr (rid, I)⟩
/-- The key that a sum of shares gives. -/
def keyOf (y : KeyShare) : Report := fun n => .ofNat 1024 (((y n).val + 2 ^ 7) / 2 ^ 8 % P)
/-- The value that a sum of shares gives. -/
def valueOf (y : ValueShare) : Fin P4 := .ofNat P4 ((y.val + 2 ^ 7) / 2 ^ 8)
/-- Step R1, in run 1, and the key that the sum of the shares gives for each attempt. -/
def opening (pk : PK) (t : Task) (rid : Digest) (I : Finset Attempt) (msg : Bytes) : Player F T N (ByAttempt Report) :=
  (fun r a => if a ∈ I then some (keyOf (∑ j, (keysIn (r j) a).getD 0)) else none) <$>
    round F T N 1 (.inl (.sign (request T N pk t rid I msg))) t.signers.toList
/-- The pick, with the offset that it takes. -/
def pickOffset (A : Mat) (μ : Bytes) (w : Rounded) : Player F T N (Option (Fin 8192 × Pick)) := do
  let o ← each 16 fun j => shake F T N (rankedPoints A μ w j)
  let c ← each 16 fun j => sampleInBall <$> shake F T N (take 48 (o j))
  pure ((firstGood c).map fun j => (bestOffset A w j, fun i => o j (i.castLE (by decide)), c j))
/-- What the coordinator holds after R2: the sums, the reports, the unmasked w with its offset and challenge, and the
values. -/
structure Record where
  (rid : Digest) (sums : Attempt → Rounded) (reports : ByAttempt Report)
  (picks : ByAttempt (Rounded × Fin 8192 × Pick)) (values : ByAttempt (Fin P4))
/-- Step R2 on the reports k, for the sums W. -/
def telling (table : Table) (t : Task) (rid : Digest) (W : Attempt → Rounded) (k : ByAttempt Report) (msg : Bytes) :
    Player F T N Record := do
  let μ ← digest (shake F T N) table.pk msg
  let c ← forEach k fun a r => let w := unmasked table.wMatrix (W a) r.key; Option.map (w, ·) <$> pickOffset F T N table.A μ w
  let r ← round F T N 1 (.inr (.keys k)) t.signers.toList
  pure ⟨rid, W, k, fun a => (c a).join, fun a => (c a).join.map fun _ => valueOf (∑ j, (valuesIn (r j) a).getD 0)⟩
/-- All steps up to R2. The coordinator reports lie k for the key k. -/
def firstRounds (table : Table) (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Report → Report := id) :
    Player F T N Record := do
  let b ← prepare F T N t
  let k ← opening F T N table.pk t b.1 I msg
  telling F T N table t b.1 b.2 (fun a => (k a).map lie) msg
/-- Reads the signs of the unlock key from the sum y of the locks. -/
def readSigns (size : ℕ) (y : LockShare) : UnlockKey := fun i => let b := lockBits size
  if (y (.ofNat 1408 (i / b)) + 2 ^ 10).val / 2 ^ (11 - b) / 2 ^ (i.val % b) % 2 = 1 then 1 else -1
/-- Reads the unlock key, removes its mask from the sum of the shares of z, and rounds. -/
def response (table : Table) (S : Finset Party) (shares : Party → LockShare × ResponseShare) : Vec 5 Fq := fun i =>
  let uk := readSigns #S (∑ j ∈ S, (shares j).1)
  let d := (∑ j ∈ S, (shares j).2) i - ((2 * (2 ^ 8 * q) * (zProduct table.zMatrix uk i).val + P4) / (2 * P4) : ℕ)
  ((d.val + 2 ^ 7) / 2 ^ 8 : ℕ)
/-- The candidate signature for the shares of one attempt. -/
def candidate (table : Table) (S : Finset Party) (y : Rounded × Fin 8192 × Pick) (shares : Party → LockShare × ResponseShare) :
    Sig := let z := response table S shares + offset y.2.1
  ⟨List.ofFn y.2.2.1, z, hint table.pk y.2.2.2 (highPart table.A y.1 y.2.1) z⟩
/-- Step R3 at the parties of l. The coordinator reports lie v' for the value v'. -/
def closing (r : Record) (l : Finset Party) (lie : Fin P4 → Fin P4 := id) : Player F T N (ByParty Output) :=
  round F T N 1 (.inr (.values fun a => (r.values a).map lie)) l.toList
/-- A whole run, with the record and the replies to R3. -/
def signing (table : Table) (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Report → Report) (lie' : Fin P4 → Fin P4)
    (l : Finset Party) : Player F T N (Record × ByParty Output) := do
  let r ← firstRounds F T N table t I msg lie; (r, ·) <$> closing F T N r l lie'
/-- The forger with unbounded time, after such a run. -/
def after (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Report → Report) (lie' : Fin P4 → Fin P4) (l : Finset Party) :
    Adversary F T N := fun y => do let _ ← signing F T N y.1 t I msg lie lie' l; breaker F T N y.1.pk msg

/-! ## The game with other steps -/
variable (st : State E → ℕ → Input → Code E (Output × State E))
/-- The game's answers, when the honest parties run the steps st. -/
def answerWith : (x : Move (scheme F T N)) → Config (scheme F T N) → Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N))
  | .step i run x, g =>
    if ¬ g.log.Corrupt i ∧ (model F T N).allows g.log i run x ∧ (x.isLeft → ∀ c, ¬ g.log.Started i run c) then
      let s : State E := g.state i
      (fun y => (some (y.1, notes y.1), ⟨g.log.add (.step i run x y.1 (notes y.1)), update g.state i y.2, g.shared⟩)) <$>
        (input s.secrets x).elim (pure (.refused, s)) fun x => (st s run x).via (primitives F s.secrets.keys)
    else pure (none, g)
  | x, g => (model F T N).answer x g
/-- The chance that A reaches a goal in this game. -/
def chanceWith (win : Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr do
    let d ← (scheme F T N).setup
    let r ← (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (answerWith F T N st)
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
    win r.1 r.2
/-- The steps of the scheme. -/
abbrev ownStep (s : State E) : ℕ → Input → Code E (Output × State E) := step (Acts.own s.secrets) s
/-- The chance of a goal in the real game. -/
abbrev chance (win : Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C win A

/-! ## The claim -/
/-- With the steps of the scheme, the game with other steps is the real game. -/
def SameGame : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (α : Type) (win : Goal (scheme F T N) α) C A,
  chanceWith F T N ownStep win C A = chance F T N win C A
end Graupel.Flat.Witness

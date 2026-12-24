import Ml87.Glaze.Common.Hardness
-- A copy of `Common.KeyOnly.Statement` at the constants of ML-DSA-87, cut to what is used here.
/-! # An ideal signer, its simulator and the key-only forger

This file holds definitions alone, which the game on attempts reads (`JointTest/Statement/Core`): the form of an ideal signer with its
simulator, and the forger `toNma` that runs an adversary beside the simulator. The claims of the source on signers in general are not
copied. The bound on forgery is `JointTest.Forges`, for the signer of that game, and `JointTest.Ends` leads on to the lattice problems.

The signer is one program that holds the key. No party, channel or corruption appears here, and a design puts them into the calls and the
replies. The key is drawn before the adversary moves, with no term that the adversary adds. The adversary learns the public key from the
signer's replies alone, so an instance must show it there. The signer decides when an attempt opens, and so which messages count as
approved. The claims do not read the fields `key`, `start` and `valid`, which serve proofs. A message is the input `M'` of Verify_internal, and a signer that takes a bare `μ` does not fit.

The simulator is part of the reduction, so a claim says something only for a simulator that runs fast: `t` fixes the secret, and a search
would simulate any signer. Running time is not counted, and all calls are classical. Nothing here bounds how many values the simulator
writes or how often `toNma` calls the hash. `JointTest.ForgerCalls` does so for its own simulator. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function

/-- The high part `w₁` of a commitment. -/
abbrev High := Vec 8 (ZMod 16)
/-- The seed with its matrix, and the secret. -/
abbrev Key := (Rho × Mat) × Pair
/-- The seed with its matrix, and `t`. -/
abbrev Public := (Rho × Mat) × Vec 8 Fq
def Key.pub (k : Key) : Public := (k.1, image k.1.2 k.2)
def Public.pk (k : Public) : PK := .of k.1 k.2
/-- The candidates for `w₁` of one attempt, each with the value of the hash at `μ ‖ w₁`. -/
abbrev Opened := List (High × Out)
/-- The attempts that a step opened, with their messages. -/
abbrev Writes := List (Bytes × Opened)

/-- What a step of the signer asks for. `ball` reads the hash at a commitment hash, as SampleInBall does. `attempt` opens an
attempt on a message: fresh coins of the distribution `p` give the candidates for `w₁` and private data. -/
inductive Ask (S : Type) | ball (ct : Dig) | attempt (msg : Bytes) (p : PMF (List High × S))
abbrev Ask.Ans {S : Type} : Ask S → Type | .ball _ => Out | .attempt .. => Option (Opened × S)

/-- An ideal signer with its simulator. The simulator reads `t` and never the secret. It calls the hash at commitment
hashes alone, and names the values that the hash shall take at the points of the attempts that it opens. -/
structure Signer where
  (Call State Side Sim : Type) (Reply : Call → Type)
  /-- The distribution of the key. -/
  key : PMF Key
  start : State
  step : Key → (x : Call) → State → Prog (Ask Side) Ask.Ans (Reply x × State)
  /-- Key generation has ended with a key that the parties accept. -/
  valid : State → Prop
  simStart : Sim
  sim : Public → (x : Call) → Sim → Prog Dig (fun _ => Out) ((Reply x × Writes) × Sim)
/-- At most `Q` attempts are opened, each with at most `m` candidates. The games that claims read do not test `ε`, a bound on the chance that a value
of `w₁` is a candidate. Proofs do. -/
structure Caps where (Q m : ℕ) (ε : ℝ)
variable (F : Signer)
/-- The adversary calls the hash and the signer, and outputs a message with a signature. -/
abbrev Forger := Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)

/-! ## The reduction -/
/-- The values written over the hash. -/
abbrev Table := Bytes → Option Out
/-- The hash as the adversary sees it. -/
def read (T : Table) (x : Bytes) : P Out := (T x).elim (call x) pure
def put (T : Table) (mu : Bytes) (o : Opened) : Table := o.foldl (fun T e => update T (mu ++ w1Encode e.1) (some e.2)) T
/-- Logs the messages and writes the values at their points `μ ‖ w₁`. -/
def record (pk : PK) : Writes → List Bytes × Table → P (List Bytes × Table)
  | [], s => pure s
  | e :: l, s => do record pk l (e.1 :: s.1, put s.2 (← digest (read s.2) pk e.1) e.2)
def simHost (k : Public) : (x : Bytes ⊕ F.Call) → F.Sim × List Bytes × Table →
    P (Two (fun _ => Out) F.Reply x × F.Sim × List Bytes × Table)
  | .inl x, s => (·, s) <$> read s.2.2 x
  | .inr c, s => do
      let r ← (F.sim k c s.1).via fun ct => call (List.ofFn ct)
      pure (r.1.1, r.2, ← record k.pk r.1.2 s.2)
/-- The key-only forger. It runs the adversary once beside the simulator, and outputs its forgery. -/
def toNma (A : Forger F) (k : Public) : P (Bytes × Sig) := Prod.fst <$> A.serve (simHost F k) (F.simStart, [], fun _ => none)

end Common.KeyOnly

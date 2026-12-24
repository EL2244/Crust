import Common.Hops.Statement.ExpandA
import Fips204.Statement.Model
import Refine.MoulinMajorityFull.Proof.ClaimUnsigned
import Refine.MoulinMajorityFull.Proof.FipsEntry
/-! # Forgery on bytes, judged by the verifier of FIPS 204

The claims of Main.Signer judge a forgery by the game's verifier, which reads a decoded signature, takes the matrix as one
answer of an oracle and gives SampleInBall 256 bytes. Here the attacker names a context, a message and a signature as
bytes. ML-DSA.Verify of FIPS 204 (Algorithm 3, at ML-DSA-65, with no bound on its loops) judges them under the bytes of
the public key, over the two hash functions that the translated code reads.

Verify accepts what the game's verifier refuses only where SampleInBall needs more than 256 bytes, and the term longBall
pays for that case. In OnCode each stream of SHAKE128 under ExpandA holds enough values, as in Main.Signer. In OnStreams
these streams are uniform, the attacker reads them, and a stream that runs out counts as a win.

*Reading order.* Proof.ClaimGame gives the game on code, Proof.ClaimEvents the ledger and the verdicts Broken and Granted,
Proof.ClaimSpec the stops and the counts of the relay, and Proof.ClaimCombined the adversary behind the relay of
Proof.RelayLayer. This file comes next. Statement.Plain writes out the bound, and Statement.Claim names the translated code
and the models under it.

*Terms.* A host is a machine that runs the Signer for honest parties. No resharing between two committees that one host
serves is approved, so a member of both is two hosts (Main.Signer). A run is one key generation, batch or resharing at a
host, and a session is one signing phase on a batch. A message of the attacker is a move that calls no oracle: it
registers a committee, starts a process or calls the Signer, and refused calls count. M counts these messages, and the
number N caps the calls of one process. The relay is a fixed program that turns the attacker on code into an adversary
of the game on bytes, and the solvers are the game's reductions to MLWE, SelfTargetMSIS and ML-KEM, run over it. The
stops are the rare values on which code and game part (Proof.ClaimSpec).

*Premises and limits.* Those of Main.Signer hold. Among them:
- The hash functions are random oracles. The first 256 bytes of SHAKE256 at each input are uniform. Its later bytes are
  fixed before the game, at any values, and the attacker may know them.
- Committees are fixed before the game. Corruption is static, with at most f = ⌊(T - 1)/2⌋ corrupt parties in each
  committee of threshold T.
- The caps of the game on bytes keep M below 2^52. Decaps fails with chance at most 2^-174, and two ciphertexts are equal
  with chance at most 2^-255.
- A new party joins a resharing only on a key that some host stores, which the code cannot test. The attacker does not see
  the names of errors, nor whether an empty message or nothing was sent.
- No theorem bounds Y or Z, or counts the work of the solvers. The problem SelfTargetMSIS in Y has the verifier's two calls
  of H and gives SampleInBall 256 bytes, as the game does.
- A program that refuses each start meets the bounds too. Their force lies in Controls.signer_follows, by which each reply
  of the translated code is the game's up to a stop.

*Quantum attackers.* A quantum attacker enters as its shadow, the classical program with its distribution of messages and
outputs. The quantum clauses of this file and of Statement.Plain run the solvers over this shadow, whose calls no cap
bounds. So their Y and Z stand for no named problem as they are written. Stock.Circuits reads the same bounds at named
circuits with counted calls, and is the form to cite. The term 30 / 2^1144 of OnStreams holds no price for the private
streams of a solver (Common.ExpandA.narrow). Stock.Circuits argues that they cost each solver this number once more.

*Not a forgery here.* A valid signature escapes Forged exactly when two things hold. First, for some set of at least T
signers of one committee, the host of each honest signer started a session on the message with these signers, on a share
of the key, under an approval that stood at that call. Second, in some committee that holds the key, the corrupt parties
and the honest parties whose hosts approved the context and the message number at least T. The second test counts
approvals under any key, withdrawn or not. The sessions need not be one session and need not end. So a second signature on
a signed message does not count, and neither does a first signature after such an abort, or after a withdrawal that comes
when the first messages have left. A committee that has passed the key on can still meet both tests. Pre-hashed messages
(HashML-DSA) are not judged, and neither are certificates, whose formatted messages begin with 255. The recovery of a key
or a share is a win in Main.Signer and is none here. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority
open Shared.Gauss (selfTarget)
open Common.ExpandA (Full rej intt)
variable {G : Setup} {P : Program G} {g : Tables} {α : Type}

/-! ## The verdict -/
/-- What a forger names: a host, the hash of a committee, under which the host's disk keeps a stored share, and a context,
a message and a signature. -/
structure Forgery (G : Setup) where (host : Party G) (committee : Dig) (context message signature : Bytes)
/-- The functions H and G of FIPS 204 are the tables that the code reads as SHAKE256 and SHAKE128. -/
def xof (g : Tables) : Fips204.Xof := ⟨g.shake256, g.shake128⟩
/-- ML-DSA.Verify returns true. The standard's loops have no bound, so it returns what some bound gives. -/
def Accepts (g : Tables) (pk message signature context : Bytes) : Prop :=
  ∃ b, Fips204.verify Fips204.ml65 (xof g) b pk message signature context = some (some true)
/-- Host h passed an approval of this context and message at some time, under some key file. -/
def Approved (w : World P g) (h : Party G) (context message : Bytes) : Prop :=
  ∃ e ∈ w.log, e.host = h ∧ e.shown = .word true ∧ ∃ keyFile, e.call = .approve keyFile context message
/-- Some host holds a stored share of the key of r for committee ρ. -/
def HoldsKey (k : Kit G) (w : World P g) (r : Saved) (ρ : ℕ) : Prop := ∃ h a s, w.HoldsShare k h a s ∧ s.rho = r.rho ∧ s.t = r.t ∧
  ∃ x ∈ w.committees, x.1 = ρ ∧ hashOf g x.2 = List.ofFn a
/-- In each committee that holds the key of r, the honest parties whose hosts approved this context and message and the corrupt
parties are fewer than T together. -/
def Underapproved (k : Kit G) (w : World P g) (r : Saved) (context message : Bytes) : Prop :=
  ∀ ρ, (G.members ρ).Nonempty → HoldsKey k w r ρ →
    #{i ∈ G.members ρ \ G.corrupt | Approved w (k.host i) context message} + #(G.members ρ ∩ G.corrupt) < G.threshold ρ
/-- The ledger of a list of entries, newest first. -/
def ledgerOf (g : Tables) (entries : List (Logged G)) : Ledger G := entries.reverse.foldl (Ledger.step g) {}
/-- A call of open_signing at host h showed a handle for a session on m. Its batch names the signers S and stands on the
stored share s, and an approval of m under the name of s stood in that process when the call came. -/
def Starts (k : Kit G) (w : World P g) (h : Party G) (s : Saved) (S : Finset (Party G)) (m : Bytes) : Prop :=
  ∃ newer e older b o d a, w.log = newer ++ e :: older ∧ e.host = h ∧ e.call = .openSigning b o ∧ openingOf o = m ∧
    (∃ handle y, e.shown = .started (some handle) y) ∧
    (ledgerOf g older).runs.find? (fun x => x.1 = h ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) = some (h, e.proc, b, d) ∧
    (∀ i, w.SignsIn d i ↔ i ∈ S) ∧ w.HoldsShare k h a s ∧ (∃ q ∈ decodeParts d, List.ofFn a = q.getD 3 [] ∧ s.called = q.getD 5 []) ∧
    (h, e.proc, s.called, m) ∈ (ledgerOf g older).approved
/-- For some set of at least T signers of one committee, the host of each honest signer started a session on m with these
signers, on a share of the key of r and under a standing approval. -/
def Consented (k : Kit G) (w : World P g) (r : Saved) (m : Bytes) : Prop := ∃ ρ S, S ⊆ G.members ρ ∧ S.Nonempty ∧
  G.threshold ρ ≤ #S ∧ ∀ j ∈ S \ G.corrupt, ∃ s : Saved, s.rho = r.rho ∧ s.t = r.t ∧ Starts k w (k.host j) s S m
/-- Each signing session on m under the key of r has an honest signer at whose host no opening on m for its committee found
an approval. This is the clause on sessions of the verdict Won. -/
def Unopened (k : Kit G) (w : World P g) (r : Saved) (m : Bytes) : Prop :=
  ∀ x ∈ w.ledger.sessions, x.2.2.2 = m → ∀ d, (x.1, x.2.1, x.2.2.1, d) ∈ w.ledger.runs →
    (∃ a' rec, w.HoldsShare k x.1 a' rec ∧ rec.rho = r.rho ∧ rec.t = r.t ∧ ∃ q ∈ decodeParts d, List.ofFn a' = q.getD 3 [] ∧
      rec.called = q.getD 5 []) →
    ∃ j, w.SignsIn d j ∧ j ∉ G.corrupt ∧ ∀ y ∈ w.committees, y.1 = G.committee j → (k.host j, hashOf g y.2, m) ∉ w.ledger.opened
/-- Each run under the key of r has an honest signer that started no session on m with these signers. This is the clause of
the verdict Unsigned. -/
def Unjoined (k : Kit G) (w : World P g) (r : Saved) (m : Bytes) : Prop :=
  ∀ x ∈ w.ledger.runs, (∃ a' rec, w.HoldsShare k x.1 a' rec ∧ rec.rho = r.rho ∧ rec.t = r.t ∧
    ∃ q ∈ decodeParts x.2.2.2, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) → ¬ w.SignedOn k x.2.2.2 m r.rho r.t
/-- The host holds the stored share r for the named committee, and Verify accepts the signature under its public key. -/
def Valid (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) (r : Saved) : Prop :=
  w.HoldsShare k o.host o.committee r ∧ Accepts g (r.pk g).encode o.message o.signature o.context
/-- A valid signature on a message with too few approvals, or with no consent of a set of signers. -/
def Forged (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop := ∃ r, Valid k g o w r ∧
  (Underapproved k w r o.context o.message ∨ ¬ Consented k w r (formatted o.context o.message))
/-- A forgery, inconsistent reports, a stored share with no approval, or a file other than a mark that no run wrote. -/
def Defeated (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop :=
  Forged k g o w ∨ Broken k g () w ∨ Granted k g () w ∨ Unwritten k w

/-! ## The solvers and the bound -/
/-- The signature that sigDecode (Algorithm 27) reads from bytes, with no hints if the hint does not decode. -/
def decoded (signature : Bytes) : Sig :=
  let s := Fips204.sigDecode Fips204.ml65 signature
  ⟨s.1, modq (Fips204.toVec s.2.1), s.2.2.elim (fun _ => false) Fips204.toVec⟩
/-- A forgery as the game reads it: the formatted message and the decoded signature. -/
def Forgery.read (o : Forgery G) : Named G :=
  .inl (.forged o.host o.committee (formatted o.context o.message) (decoded o.signature))
/-- The attacker with its output decoded. -/
def reading (A : Attacker G (Forgery G)) : Attacker G (Named G) := fun pk => Forgery.read <$> A pk
/-- Z bounds the solver of the multi-user game of ML-KEM, and Y bounds the solvers of MLWE and SelfTargetMSIS together at
each key. These are the premises of BoundOnCode. -/
def Solved (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) (Y Z : ℝ) : Prop := let B := OnBytes.front k 0 (adversary k N A)
  ManyKeys.advantage k ((safe k false).run ((OnBytes.probed k 0).run B)) ≤ Z ∧
  ∀ κ < G.maxKeys, let D := (Reduction.keyFree G.caps).run ((Reduction.oneKey G.caps κ).run
      ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i)))
    Chain.mlwe ((Reduction.toMLWE G.caps).run D) + selfTarget ((Reduction.toSelfTarget G.caps).run D) ≤ Y
/-- The price of naming a commitment hash on which SampleInBall needs more than 256 bytes. It is the gain v.search of the
attacker in a search for such a hash, beside the calls of the honest parties. -/
def longBall (v : Gains) (M : ℕ) : ℝ := max 0 (v.search 2 (calls (sent M)) ballChance)
/-- The game's bound at q quantum calls in depth d and h classical calls, with the relay's calls added, plus the stops, equal
host keys and longBall. The gains v are what such an attacker can win in the generic games on oracles. -/
def bound (k : Kit G) (v : Gains) (q d h M : ℕ) (Y Z : ℝ) : ℝ :=
  OnBytes.bound q d (h + own M : ℕ) G.maxKeys 0 Y Z + (stops v M + clashes k + longBall v M)
/-- The chance that a call does not return, or that Defeated holds at the end, is at most bound. The claim holds for quantum
attackers and for classical attackers with h calls, under the premises of CombinedOnCode. -/
def OnCode (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    OnBytes.Caps k (sent M) → Reach k M → ∀ r Y Z,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M → Solved k N (reading A.shadow) Y Z →
    chance k N (P G) r (Defeated k) A.shadow ≤ bound k (Mix.mixed q d h) q d h M Y Z) ∧
  ∀ (A : Attacker G (Forgery G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    Solved k N (reading A) Y Z → chance k N (P G) r (Defeated k) A ≤ bound k (Gains.counted h) 0 0 h M Y Z

/-! ## Uniform streams under ExpandA -/
/-- A call of SHAKE128 at an input of ExpandA, or a move of the game on code. -/
abbrev Ask (G : Setup) := ExpandA.Ask fun _ : Move G => True
/-- An attacker that may also call SHAKE128. -/
abbrev Reader (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Ask G) (ExpandA.Ask.Reply Move.Reply) α
/-- The attacker whose calls of SHAKE128 get the streams x. -/
def given (x : ExpandA.Spot → ExpandA.Stream) (A : Reader G α) : Attacker G α :=
  fun pk => (A pk).via fun | .x p => pure (x p) | .send y _ => call y
/-- The tables whose SHAKE128 starts with the stream x p at each input p of ExpandA, and whose matrices are ExpandA of these
streams (StreamsRead). All else is as drawn in d. -/
def onStreams (k : Kit G) (r : Rest) (d : Drawn) (x : ExpandA.Spot → Full) : Tables :=
  Tables.of k { r with ux := fun p => ⟨ExpandA.fill 0 (x p).1, by rw [ExpandA.taken_fill]; exact (x p).2⟩ } fun
    | .inl (.a rho) => fun row column => intt (rej (x (rho, row, column)).1)
    | z => d z
/-- The chance of a win when the first 1,344 bytes of SHAKE128 at the inputs of ExpandA are uniform. If one of these streams
holds fewer than 256 values below q, the attacker wins at once. -/
def streamChance (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (win : (g : Tables) → α → World P g → Prop)
    (A : Reader G α) : ℝ :=
  upper fun d => ∑' x, PMF.uniformOfFintype (ExpandA.Spot → ExpandA.Stream) x *
    if full : ∀ p, 256 ≤ (ExpandA.taken (x p)).length then
      (play k N P (onStreams k r d fun p => ⟨x p, full p⟩) (given x A)).toOuterMeasure {e | e.2.broke ∨ win _ e.1 e.2}
    else 1
/-- The attacker for the solvers. The layer ExpandA.narrow answers a call of SHAKE128 by one call for the matrix, whose entry
it writes into a stream from a private oracle. So the solvers program SHAKE128, and the cost of their private streams is not
counted. ML-KEM also reads SHAKE128 at inputs of this form, and the model keeps it apart from these streams. -/
def narrowed (A : Reader G α) : Attacker G α :=
  (ExpandA.narrow _ Move.Reply α (fun _ => True) (fun rho => .ora (.a rho)) fun _ a => a).run A
/-- The claim on uniform streams. Calls of SHAKE128 count as oracle calls. The last term bounds the chance that some stream
among the 30 * 2^256 runs out. -/
def OnStreams (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    OnBytes.Caps k (sent M) → Reach k M → ∀ r Y Z, let o : Ask G → Bool := ExpandA.Ask.isOra Move.isOra
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G)) (q d h : ℕ), A.Caps o 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends o A.shadow M → Solved k N (reading (narrowed A.shadow)) Y Z →
    streamChance k N (P G) r (Defeated k) A.shadow ≤ bound k (Mix.mixed q d h) q d h M Y Z + 30 / 2 ^ 1144) ∧
  ∀ (A : Reader G (Forgery G)) h, (∀ i, Law.Calls o (A i) h) → h + own M ≤ 2 ^ 180 → Sends o A M →
    Solved k N (reading (narrowed A)) Y Z →
    streamChance k N (P G) r (Defeated k) A ≤ bound k (Gains.counted h) 0 0 h M Y Z + 30 / 2 ^ 1144
/-- At the tables onStreams the code and the verifier read x through SHAKE128, and Algorithm 32 gives the matrix of the
tables. -/
def StreamsRead : Prop := ∀ (G : Setup) (k : Kit G) (r : Rest) (d : Drawn) (x : ExpandA.Spot → Full),
  (∀ p (i : Fin 1344), (onStreams k r d x).shake128
    (List.ofFn p.1 ++ Fips204.integerToBytes p.2.2 1 ++ Fips204.integerToBytes p.2.1 1) i = (x p).1 i) ∧
  ∀ rho b, 448 ≤ b.ntt → ∃ a ∈ Fips204.expandA Fips204.ml65 (xof (onStreams k r d x)) b (List.ofFn rho),
    Fips204.toMat a = (onStreams k r d x).ora (.a rho)

/-! ## The two verifiers, and the clauses on sessions -/
/-- How the verdict stands to the game's. The bytes of the public key are pkEncode (Algorithm 22) of ρ and the high part of
Power2Round (Algorithm 35). Where 256 bytes serve SampleInBall, Verify accepts exactly if the context has at most 255
bytes, the signature has 3,309 bytes, its hint decodes and it passes the game's verifier. The clauses on sessions of Won and
Unsigned each exclude Consented. So on a formatted message Forged counts each valid signature that these clauses count. -/
structure Agree : Prop where
  key : ∀ g (r : Saved), (r.pk g).encode = Fips204.pkEncode Fips204.ml65 (List.ofFn r.rho)
    (Vector.ofFn fun i => Vector.ofFn fun j => (Fips204.power2Round (r.t (finProdFinEquiv (i, j)))).1)
  verify : ∀ g (r : Saved) message signature context, ¬ Short (g.ora (.h (signature.take 48))) →
    (Accepts g (r.pk g).encode message signature context ↔ context.length ≤ 255 ∧ signature.length = 3309 ∧
      (Fips204.sigDecode Fips204.ml65 signature).2.2.isSome ∧ Verifies g (r.pk g) (formatted context message) (decoded signature))
  won : ∀ (G : Setup) (k : Kit G) (P : Program G) g (w : World P g) h a m σ,
    Won k g (.forged h a m σ) w ↔ ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧ Unopened k w r m
  unsigned : ∀ (G : Setup) (k : Kit G) (P : Program G) g (w : World P g) h a m σ,
    Unsigned k g (.forged h a m σ) w ↔ ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧ Unjoined k w r m
  wider : ∀ (G : Setup) (k : Kit G) (P : Program G) g (w : World P g) r m, G.Ok → Unopened k w r m ∨ Unjoined k w r m →
    ¬ Consented k w r m
end Refine.MoulinMajorityFull.Stock

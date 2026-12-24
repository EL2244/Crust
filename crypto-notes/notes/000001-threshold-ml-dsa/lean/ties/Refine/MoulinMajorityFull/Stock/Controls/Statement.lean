import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimFedCombined
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Stock.Circuits.Statement
import Refine.MoulinMajorityFull.Witness.Top.Control
/-! # Controls: programs that the claims on forgery exclude, and one that they admit

A claim on programs has force only if some program fails it. Here two programs written by hand fail claims of
Statement.Verdict and Statement.Plain, each with a chance near 1 where the bound is at most 2^-81. The first panics at each
start. The second stores a share of the zero key, and the attacker signs under this key by three calls of H. No play breaks
this second program, so it fails a plain bound only by the verdict of that bound. One of its two forgers approves the message
at one honest host, which brings the count of approving and corrupt parties to T - 1. OnCode and OnStreams fail for it with
no forgery too, since their verdict counts a file that no run wrote. The attackers are classical. Read as quantum ones, they
also refute the quantum clause of the plain bound at circuits by itself. No control takes the quantum clause of OnCode or
OnStreams by itself. No play here starts a session, so no control tests Starts or Consented.

A third program refuses each start and meets the claims. So the bounds do not say that a program ever stores a key or
signs. The claim Follows closes a part of this gap. It implies the bounds, the translated Signer meets it, and the second
and third programs fail it. It asks nothing once two host keys are equal. The relay itself answers starts of processes,
aborts and refusals, so on these moves Follows holds the code to the relay's text (Proof.RelayLayer). No theorem takes the
translated Signer past the first message of a run, and the compiled runs in ties/test/moulin-majority-full, which reach
signatures, are tests.

None of the programs is the translated code with a test removed. The plays use three parties with threshold 3, of which
one is corrupt, and the stand-in for ML-KEM of Witness.Top.Spec, which has no security. The names committeeOf, rec0, j1
and calm come from Witness.Top.Control. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Common Shared.Games Moulin.Proof MoulinMajority TopWitness
variable {α : Type}

/-! ## The programs -/
/-- The program whose start panics. -/
def panics (G : Setup) : Program G :=
  ⟨fun _ => Unit, fun _ _ _ _ _ _ => .fail .panic, fun _ _ _ _ => .ok (.word false, ()), fun _ _ _ => none⟩
/-- The program that refuses each start. -/
def refuses (G : Setup) : Program G :=
  ⟨fun _ => Unit, fun _ _ _ _ _ _ => .ok none, fun _ _ _ _ => .ok (.word false, ()), fun _ _ _ => none⟩
/-- The file of a share of the key with ρ = 0 and t = 0 for this committee, if it has fewer than 2^64 bytes. -/
def zeroFile (g : Tables) (committee : Bytes) : Option Bytes :=
  if ((rec0 committee).bytes g).length < 2 ^ 64 then some ((rec0 committee).bytes g) else none
/-- The program that passes each call. With no approval, it writes this file under each free name of its disk, and it keeps each
file that stands. -/
def zeroKey (G : Setup) : Program G :=
  ⟨fun _ => Bytes × (Dig → Option Bytes), fun _ _ _ committee _ box => .ok (some (committee, box.disk)),
    fun g _ box s => .ok (.word true, (s.1, fun a => (box.disk a).or (zeroFile g s.1))), fun _ s => s.2⟩

/-! ## The plays -/
/-- The setup of Witness.Top.Spec with a cap of R key generations. -/
def trio (R : ℕ) : Setup := { big with maxKeys := R }
/-- The stand-in for ML-KEM on it, with a cap of m ciphertexts. -/
def kit (R m : ℕ) : Kit (trio R) := ⟨kem2, id, m⟩
/-- The kit at the game's caps on keys and ciphertexts. -/
abbrev fullKit := kit (2 ^ 23) (2 ^ 39)
/-- The attacker that registers the committee, starts the process of party 1 and goes on as p. -/
def starting {R : ℕ} (p : (Party (trio R) → Bytes) → Prog (Move (trio R)) Move.Reply α) : Attacker (trio R) α := fun pk =>
  .ask (.committee 0 (committeeOf pk)) fun _ => .ask (.spawn j1 (committeeOf pk) (List.replicate 64 0) 0 calm) fun _ => p pk
/-- The signature with the commitment hash c, the zero vector and no hints. -/
def zeroSignature (c : Bytes) : Bytes :=
  Fips204.sigEncode Fips204.ml65 c (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ false))
/-- The forger. It makes the call x at party 1, asks for the hash of the committee, and forms tr, μ and the commitment hash of
the zero vector for the empty message under the zero key. -/
def forger (R : ℕ) (x : Public) : Attacker (trio R) (Forgery (trio R)) := starting fun pk =>
  .ask (.ask j1 x calm 0) fun _ =>
  .ask (.fn (.hash (encode [label "cohort", committeeOf pk]))) fun a =>
  .ask (.ora (.h (PK.encode ⟨0, 0, 0⟩))) fun tr =>
  .ask (.ora (.h (take 64 tr ++ formatted [] []))) fun mu =>
  .ask (.ora (.h (take 64 mu ++ w1Encode fun _ => useHint false 0))) fun c => .ret ⟨j1, a, [], [], zeroSignature (take 48 c)⟩
/-- The forger whose call approves nothing. -/
abbrev plainForger := forger (2 ^ 23) .withdrawVouches
/-- The forger whose call approves the message at the host of party 1. -/
abbrev approvingForger := forger (2 ^ 23) (.approve [] [] [])
/-- An attacker read as one that may call SHAKE128. -/
def asReader {G : Setup} (A : Attacker G α) : Reader G α := fun pk => (A pk).via fun y => .ask (.send y trivial) .ret
/-- The premises of the classical clauses of OnCode and PlainFor hold for A at h oracle calls and M messages, with both
advantages zero, and both bounds are then at most 2^-81. -/
def Meets {G : Setup} (k : Kit G) (N : ℕ) (A : Attacker G (Forgery G)) (h M : ℕ) : Prop :=
  k.Ok ∧ k.Takes ∧ OnBytes.Caps k (sent M) ∧ Reach k M ∧ keyClash k ≤ 1 / 2 ^ 200 ∧ (∀ i, Law.Calls Move.isOra (A i) h) ∧
  h + own M ≤ 2 ^ 180 ∧ Sends Move.isOra A M ∧ Solved k N (reading A) 0 0 ∧
  bound k (Gains.counted h) 0 0 h M 0 0 ≤ 1 / 2 ^ 81 ∧ plainBound 0 0 h M G.maxKeys 0 0 ≤ 1 / 2 ^ 81
/-- A read as a quantum attacker has the shadow A and meets the caps at 2^128 quantum calls in depth 2^32, where the plain bound
with both advantages zero is at most 2^-81. -/
def MeetsLifted {G : Setup} (A : Attacker G (Forgery G)) (h M : ℕ) : Prop :=
  (lifted A).shadow = A ∧ (lifted A).Caps Move.isOra 1 (2 ^ 128) (2 ^ 32) h ∧
  plainBound (2 ^ 128 : ℕ) (2 ^ 32 : ℕ) h M G.maxKeys 0 0 ≤ 1 / 2 ^ 81

/-! ## The claims -/
/-- The quantum clause of Circuits.PlainFor by itself, at 2^128 quantum calls in depth 2^32. -/
def QuantumClause (win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop) (N : ℕ)
    (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    OnBytes.Caps k (sent M) → Reach k M → keyClash k ≤ 1 / 2 ^ 200 → ∀ r,
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (h : ℕ), A.Caps Move.isOra 1 (2 ^ 128) (2 ^ 32) h →
    h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M → Circuits.AtCircuits k N A (2 ^ 128) (2 ^ 32) h M fun Y Z =>
      chance k N (P G) r (win k) A.shadow ≤ plainBound (2 ^ 128 : ℕ) (2 ^ 32 : ℕ) h M G.maxKeys Y Z
/-- QuantumClause is a part of Circuits.PlainFor, and the translated Signer meets it for the whole verdict. -/
def QuantumClauseMet : Prop :=
  (∀ (win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop) N P,
    Circuits.PlainFor win N P → QuantumClause win N P) ∧ Circuits.OnSigner (QuantumClause Defeated)
/-- The plain bound for this verdict is false of the program, and so is its quantum clause at circuits. -/
def Fails (win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop) (N : ℕ)
    (P : (G : Setup) → Program G) : Prop := ¬ PlainFor win N P ∧ ¬ QuantumClause win N P
/-- The verdict Forges, where the host of some honest party approved the context and the message. -/
def ForgesApproved {G : Setup} {P : Program G} (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) : Prop :=
  Forges k g o w ∧ ∃ i ∉ G.corrupt, Approved w (k.host i) o.context o.message
/-- The program follows the game. Up to a stop, each call returns and shows what the game on bytes shows behind the relay
(Proof.ClaimFollow). If the attacker names a forgery o for which Defeated holds, the game's event holds, unless o has a
commitment hash of 48 bytes on which 256 bytes do not serve SampleInBall. -/
def Follows (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes → Reach k M → ∀ r,
  Keeps k N (P G) r M (besideFedCombined k (relayPlain k N finEnd) outEnd) fun g named w => ∃ o : Forgery G, named = o.read ∧
    Defeated k g o w ∧ ¬ ((o.signature.take 48).length = 48 ∧ Short (g.ora (.h (o.signature.take 48))))

/-- At caps of 2^23 keys and 2^39 ciphertexts, an attacker with two messages meets the premises and makes the program panic. So
OnCode, OnStreams, the plain bound for each verdict and its quantum clause at circuits are false of this program. -/
structure PanicFails (N : ℕ) : Prop where
  meets : ∀ o, Meets fullKit N (starting fun _ => pure o) 0 2
  wins : ∀ (o : Forgery (trio (2 ^ 23))) r,
    1 - 1 / 2 ^ 256 ≤ chance fullKit N (panics _) r (fun _ _ _ => False) (starting fun _ => pure o)
  onCode : ¬ OnCode N panics
  onStreams : ¬ OnStreams N panics
  plain : ∀ win, ¬ PlainFor win N panics
  quantum : ∀ win, ¬ QuantumClause win N panics
/-- No play breaks the program that stores the zero key, so both bounds hold for it at the verdict that never holds. On the setup of
PanicFails each forger meets the premises with four oracle calls and three messages, and Verify of FIPS 204 accepts its
signature. For the first forger no host approves the message and no party backs it. For the second, one honest host approves it
beside one corrupt party at threshold 3. So both bounds fail for each of the four verdicts on forgery, and for ForgesApproved.
On uniform streams the first forger meets the premise on the solvers and keeps its chance, while a stream that runs out
gives no more than 30 / 2^1144. -/
structure ForgeryFails (N : ℕ) : Prop where
  unbroken : ∀ (G : Setup) (k : Kit G) g (A : Attacker G (Forgery G)), (play k N (zeroKey G) g A).toOuterMeasure {e | e.2.broke} = 0
  twin : PlainFor (fun _ _ _ _ => False) N zeroKey ∧ QuantumClause (fun _ _ _ _ => False) N zeroKey
  meets : Meets fullKit N plainForger 4 3 ∧ MeetsLifted plainForger 4 3
  wins : ∀ r, 1 - 1 / 2 ^ 255 ≤ upper fun d => (play fullKit N (zeroKey _) (Tables.of fullKit r d) plainForger).toOuterMeasure
    {e | ¬ e.2.broke ∧ ForgesUnapproved fullKit _ e.1 e.2 ∧ ForgesUnbacked fullKit _ e.1 e.2}
  approvingMeets : Meets fullKit N approvingForger 4 3 ∧ MeetsLifted approvingForger 4 3
  approvingWins : ∀ r, 1 - 1 / 2 ^ 255 ≤ upper fun d =>
    (play fullKit N (zeroKey _) (Tables.of fullKit r d) approvingForger).toOuterMeasure {e | ¬ e.2.broke ∧ ForgesApproved fullKit _ e.1 e.2}
  forged : Fails Forged N zeroKey
  unbacked : Fails ForgesUnbacked N zeroKey
  underapproved : Fails Forges N zeroKey
  unapproved : Fails ForgesUnapproved N zeroKey
  approved : Fails ForgesApproved N zeroKey
  streamsMet : Solved fullKit N (reading (narrowed (asReader plainForger))) 0 0
  streamsWon : ∀ r, 1 - 1 / 2 ^ 255 ≤ streamChance fullKit N (zeroKey _) r (ForgesUnapproved fullKit) (asReader plainForger)
  streamsTwin : ∀ (G : Setup) (k : Kit G) r (A : Reader G (Forgery G)),
    streamChance k N (zeroKey G) r (fun _ _ _ => False) A ≤ 30 / 2 ^ 1144
  onCode : ¬ OnCode N zeroKey
  onStreams : ¬ OnStreams N zeroKey
  strays : ¬ Follows N zeroKey
/-- A limit. The program that refuses each start meets the claims. -/
def RefusalMeets (N : ℕ) : Prop := OnCode N refuses ∧ OnStreams N refuses ∧ Plain N refuses
/-- With 64-bit words the translated Signer follows the game, at the classes of outside functions that Circuits.OnSigner names. -/
def SignerFollows : Prop := Circuits.OnSigner Follows
/-- Each program that follows the game meets the bounds. -/
def FollowingBounds : Prop := ∀ (N : ℕ) (P : (G : Setup) → Program G), Follows N P → OnCode N P ∧ OnStreams N P ∧ Plain N P
/-- With 64-bit words, the program that refuses each start does not follow the game once a process may take two calls. -/
def RefusalStrays : Prop := System.Platform.numBits = 64 → ∀ N, 2 ≤ N → ¬ Follows N refuses
end Refine.MoulinMajorityFull.Stock.Controls

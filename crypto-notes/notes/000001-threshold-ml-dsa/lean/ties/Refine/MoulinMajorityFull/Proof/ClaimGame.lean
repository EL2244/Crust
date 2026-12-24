import Refine.MoulinMajorityFull.Proof.ClaimBad
import Refine.MoulinMajorityFull.Proof.KeyShareForm
/-! # The game on code

A program on bytes stands for the public calls of a party's process: for each table of the oracles it has states, a
start and calls. A host is a party that the kit names as its own host. World.Fits gives no corrupt party the key of a
host, so each run at a host is an honest party's. The attacker holds the coordinator, the corrupt parties and the
operators. It registers committees as in the game on bytes, starts and restarts the processes of hosts, and makes each
public call, with faults of the host's source and disk. This module names no translated type. Proof.SignerProgram
builds the program from the translated Signer, and Proof.AbsLine models its host.

*Ideal.* H, ExpandA, the hash, G and the PRF are random functions, and ExpandA gives whole matrices. G at "tie" (the
tie weights, Proof.ClaimBad) starts with a row of the ideal signer's table, as in the game on bytes. Apart from this
row the functions are independent of one another, though the code builds all from Keccak. The attacker gets whole
matrices and the first 256 bytes of H, and has no call of SHAKE128. A stream on which ExpandA needs more than 1,344
bytes is outside the tables, and only the claims on uniform streams in the folder Stock pay for it. ML-KEM is the
scheme of the kit, which calls none of these functions, and corruption is static. The source of each call gives fresh
uniform bytes. The parts of the tables that the game never reads (Rest) are arbitrary.

*What the attacker sees.* It sees the bytes that leave for the coordinator, where an empty message counts as none, the
handle of a run that starts, the bytes of a report, and whether an operator's call passed. Ready, Missed and the
errors of a run all show as nothing, though operators can tell them apart. A real coordinator also tells an empty
message from the silence after an error, in a round in which the party has no field. The game on bytes hides this one
bit, and no theorem covers it. The attacker sees neither the names that a
withdrawal returns nor the words that a draw rejects. A call that does not return, by a panic, an overflow or an
endless loop, is a win.

*What restricts the attacker.* A refused move changes nothing.
- A process starts only on a committee that the game holds, and a task runs only if it decodes and names such
committees. So hosts serve no committee outside the game, which the game on bytes allows through one move.
- A new party joins a resharing only on a stored share that some host holds with the task's name, old committee and
key. The code cannot make this test, so no claim covers a join on a key file that cheaters made.
- No start or join runs under a failing source. A later call may fail it.
- A host runs one process at a time, and a new process drops the runs and approvals of the old one. Each Signer has
the number 0, as when each runs in its own process of the operating system.
- The game draws the seed of each host key.
- A process takes at most N calls, and at most 2^39.
- Strings of 2^60 bytes or more and numbers of 2^64 or more are refused. So are a start or join at a count of the
source of 2^64 - 5 or more, and a step at 2^64 - 4 or more.
- Key generations and resharings stay within the game's caps, counted more strictly than the game counts them. Each
start or join that passes the tests is charged 256 ciphertexts, whatever it shows, where the game charges those that a
run makes, at most 255. Each start at a leading host counts against the cap on its kind, also if it fails. So these
tests can refuse honest work that the game admits: a cap of 2^39 ciphertexts lets 2^31 starts and joins pass.
- The disk keeps its duty. A call that changes or drops a file counts as one that does not return. The model of the
host writes a file whole under a free name, and confirms only a write of a share that it made.

*What gives the attacker more.* It names the hedge of each process, the count of the source at each call, and each
fault within the disk's duty. It also names the disk's answers on a mark, whether its write is confirmed and whether it
stands, so the game keeps no marks. The tests on typed values that an operator names (a committee's hash, a title, Kept, the
word of a resharing) are absent, since the program forms these values rightly. Main.Calls shows that the code refuses
a wrong value with no change.

*Left out.* The calls that only read (asked, attempts_left, resharings_left, key_generations_left), the names of
errors, the kind of a step that carries a message, copies of a process or a disk, writes by another process, a write
that lands late, a read that fails or is damaged, a call cut short, time and memory. The claims say nothing of runs in
which these occur. -/
open Common.ExpandA MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open Aeneas.Std (Result)
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- A table of the drawn oracles, with one value at each point. -/
abbrev Drawn := (z : Point) → z.Ans
/-- The distribution of the value at a point, which is uniform. -/
def Point.dist : (z : Point) → PMF z.Ans | .inl z => z.law | .inr f => f.law
instance (z : Point) : MeasurableSpace z.Ans := ⊤
/-- The distribution of the tables. Values at distinct points are independent. -/
def Drawn.dist : Measure Drawn := Measure.infinitePi fun z => (Point.dist z).toMeasure
/-- The parts of the code's tables that no step of the game reads. The claims hold for each choice of them. -/
structure Rest where
  /-- The bytes of SHAKE256 after the 256 bytes of H's answer. -/
  (hx : Bytes → ℕ → Fin 256)
  /-- For each entry of a matrix, a stream of 1,344 bytes with at least 256 values below q. SHAKE128 at that entry's input
  starts with this stream, whose first 256 such values are replaced by the transform of the entry (Proof.FipsShake). -/
  (ux : Spot → Full)
  /-- SHAKE128 at all other inputs and places. -/
  (x128 : Bytes → ℕ → Fin 256)
  /-- The bytes of G and of the PRF from the place 2^25 on. -/
  (more : Fun → ℕ → Fin 256)
  /-- A number whose rest mod 4 stands for the alignment of a buffer, which changes no value. -/
  (align : ℕ)
/-- The code's tables: the drawn values, the kit's ML-KEM with its test of a host key, and the rest. -/
def Tables.of (k : Kit G) (r : Rest) (d : Drawn) : Tables :=
  ⟨fun f => d (.inr f), fun z => d (.inl z), k.K, fun b => decide (k.K.key b), r.hx, r.ux, r.x128, r.more, r.align⟩

/-- A value of 64 bytes. -/
abbrev Sixty := Fin 64 → Fin 256
/-- The faults of a host's source and disk, which the attacker sets at each start and call. -/
structure Fault where
  /-- With fails set the source fails, and with taken set the disk does not say that a name is free, whether or not a file
  stands under it. With writes set a write under a free name is made, and with confirms set the disk confirms a write
  that it made. At a report and at vouch, confirms is the disk's answer on the mark. -/
  (fails taken writes confirms : Bool)
/-- What a process gets from its host at one call. -/
structure Box where
  /-- Three values of 64 fresh bytes, which the source gives in turn. -/
  (fresh : Fin 3 → Sixty)
  /-- The faults that the attacker sets. -/
  (fault : Fault)
  /-- The disk, which maps the hash of a committee to the bytes stored under it. -/
  (disk : Dig → Option Bytes)
  /-- The count of the source, which the attacker names. -/
  (count : ℕ)

/-- The handle of a run: the number of the Signer, which is 0 in each process, and the run's own number. -/
abbrev Handle := ℕ × ℕ
/-- The public calls of Signer, on bytes. A key file holds the bytes of GroupKey::to_stored, and new the bytes of a
committee. The typed values that an operator also names are no arguments, and the program forms them as an operator
who names them rightly. -/
inductive Public
  /-- approve_key_generation, on the committee of the process. -/
  | approveKey | approve (file context message : Bytes) | vouch (report : Bytes)
  | withdraw (context message : Bytes)
  /-- withdraw, on the message that certifies this report. -/
  | withdrawVouch (report : Bytes) | withdrawVouches
  /-- approve_resharing, for this many runs. -/
  | approveResharing (file new : Bytes) (runs : ℕ)
  /-- approve_joining, for this many runs. -/
  | approveJoining (file new : Bytes) (runs : ℕ)
  | start (task : Bytes) | join (task : Bytes)
  /-- open_signing, on a batch. -/
  | openSigning (batch : Handle) (opening : Bytes)
  /-- step, on a reply with its broadcast part, its private part and the number of its round. -/
  | step (run : Handle) (common private' : Bytes) (roundNo : ℕ)
  /-- disclose. -/
  | disclose (run : Handle)
  /-- end. -/
  | abort (run : Handle)
/-- What the attacker sees of a call: whether an operator's call passed, a message or none, the handle and first message
of a start, or a report. A refused call shows word false. -/
inductive Shown
  | word (ok : Bool) | sent (m : Option Bytes) | started (run : Option Handle) (m : Option Bytes) | report (r : Bytes)
/-- A bound on the count of the source after a call at the count c, which must stay below 2^64: c + 5 for a start or join,
c + 4 for a step, and else c. A first read moves the count up by at most 3 to its purpose. A start reads at most twice
and a step at most once. The draws so put out of reach are that of a batch at the count 2^64 - 2 and the wide draw of
a key generation at 2^64 - 1. -/
abbrev Public.lastCount (x : Public) (c : ℕ) : ℕ := match x with | .start _ | .join _ => c + 5 | .step .. => c + 4 | _ => c
theorem Public.le_lastCount (x : Public) (c : ℕ) : c ≤ x.lastCount c := by
  cases x <;> simp [Public.lastCount]
/-- The byte strings that a call names. -/
def Public.strings : Public → List Bytes
  | .approve f c m => [f, c, m] | .vouch r | .withdrawVouch r => [r] | .withdraw c m => [c, m]
  | .approveResharing f n _ | .approveJoining f n _ => [f, n] | .start d | .join d | .openSigning _ d => [d]
  | .step _ c p _ => [c, p] | _ => []

/-- The numbers that a call names: handles, round numbers and counts of runs. -/
def Public.nums : Public → List ℕ
  | .approveResharing _ _ n | .approveJoining _ _ n => [n] | .openSigning b _ | .disclose b | .abort b => [b.1, b.2]
  | .step r _ _ n => [r.1, r.2, n] | _ => []

/-- The code of a process, at each table of the oracles. -/
structure Program (G : Setup) where
  /-- The states of a process. -/
  (σ : Tables → Type)
  /-- The start, from the seed of the host key, the hedge, the bytes of a committee, the count of the source and a box. It
  gives none where the code refuses these values. -/
  (start : ∀ g, Bytes → Bytes → Bytes → ℕ → Box → Result (Option (σ g)))
  /-- A public call, which gives what the attacker sees and the next state. -/
  (call : ∀ g, Public → Box → σ g → Result (Shown × σ g))
  /-- The disk after a call. -/
  (disk : ∀ g, σ g → Dig → Option Bytes)

/-- The attacker's moves. A move that calls no oracle is a message. -/
inductive Move (G : Setup)
  /-- A call of H, of ExpandA or of the table of tie weights. -/
  | ora (z : Ora)
  /-- A call of the hash, of G or of the PRF. -/
  | fn (f : Fun)
  /-- Registers the bytes of committee ρ. -/
  | committee (ρ : ℕ) (data : Bytes)
  /-- Starts a new process at host h on the bytes of a committee. -/
  | spawn (h : Party G) (committee hedge : Bytes) (count : ℕ) (fault : Fault)
  /-- A public call at the process of host h. -/
  | ask (h : Party G) (x : Public) (fault : Fault) (count : ℕ)
/-- An oracle's answer, what a call shows, or whether a committee or a new process was accepted. -/
abbrev Move.Reply : Move G → Type | .ora z => z.Ans | .fn f => f.Ans | .ask .. => Shown | _ => Bool
/-- The oracle calls. -/
def Move.isOra : Move G → Bool | .ora _ | .fn _ => true | _ => false
/-- An attacker on code, which gets the host keys. -/
abbrev Attacker (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Move G) Move.Reply α

/-- The hash of a committee's bytes, under which a disk keeps its stored share. -/
def hashOf (g : Tables) (data : Bytes) : Bytes := g.hashed "cohort" [data]

/-- An entry of the log of calls. -/
structure Logged (G : Setup) where
  /-- The host at which the call ran. -/
  (host : Party G)
  /-- The number of the host's process. -/
  (proc : ℕ)
  /-- The bytes of the committee on which that process started. -/
  (committee : Bytes)
  /-- The call. -/
  (call : Public)
  /-- What the call showed. -/
  (shown : Shown)
  /-- The host's disk after the call. -/
  (disk : Dig → Option Bytes)
/-- The state of the game on code. -/
structure World (P : Program G) (g : Tables) where
  /-- The host keys. -/
  (pk : Party G → Bytes)
  /-- The seeds of the host keys. -/
  (seeds : Party G → Dig)
  /-- The committees that the game holds, each with its number and its bytes. -/
  (committees : List (ℕ × Bytes) := [])
  /-- The state of each host's process, if one runs. -/
  (proc : Party G → Option (P.σ g) := fun _ => none)
  /-- The number of calls that each host's present process has taken. -/
  (calls : Party G → ℕ := 0)
  /-- The number of processes started so far, at all hosts. -/
  (made : ℕ := 0)
  /-- The disk of each host. -/
  (disk : Party G → Dig → Option Bytes := fun _ _ => none)
  /-- The number of each host's process, which is the count of starts before it, and the bytes of its committee. -/
  (started : Party G → ℕ × Bytes := fun _ => (0, []))
  /-- The calls that reached a process and did not break the world, newest first. -/
  (log : List (Logged G) := [])
  /-- Whether a start or a call has not returned, or has broken the rule on disks. -/
  (broke : Bool := false)
/-- The bytes pass the game's test for committee ρ: the threshold, size and parameter set, the length, distinct host keys,
a new number and new bytes, each honest party at its host's key, and no corrupt party at a host's key. The game also
bars hashes that served a committee outside it, and here no move makes one. -/
def World.Fits (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (ρ : ℕ) (data : Bytes) : Prop :=
  let n := (G.members ρ).card; let key (p : ℕ) := (data.drop (3 + 1568 * p)).take 1568
  data.take 3 = [G.threshold ρ, n, Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ data.length = 3 + 1568 * n + 96 ∧
    ((List.range n).map key).Nodup ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2 ≠ data) ∧
    ∀ j ∈ G.members ρ, if j ∈ G.corrupt then ∀ i, key (G.point j - 1) ≠ w.pk (k.host i) else key (G.point j - 1) = w.pk (k.host j)
/-- The game holds a committee with this hash. -/
def World.Holds {P : Program G} {g : Tables} (w : World P g) (y : Bytes) : Prop := ∃ x ∈ w.committees, hashOf g x.2 = y
/-- The task of a start or join decodes and names committees that the game holds. Its parts 0 to 5 are a tag, the kind,
the number of attempts, the committee's hash, the parties and the name of the stored share. Then come the new
committee's hash in a resharing or the counts of slots and signers in a packed batch, and last the key's hash, which a
key generation lacks. -/
def World.Admits {P : Program G} {g : Tables} (w : World P g) : Public → Prop
  | .start d | .join d => ∃ p ∈ decodeParts d, w.Holds (p.getD 3 []) ∧ (p.getD 1 [] = [3] → w.Holds (p.getD 6 []))
  | _ => True
/-- The disk of some host holds a stored share with this name, this hash of its committee and this hash of its key. -/
def World.Stored (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (named old key : Bytes) : Prop :=
  ∃ h a b r, k.host h = h ∧ w.disk h a = some b ∧ savedIn g named b = some r ∧ hashOf g r.committee = old ∧ g.keyHash r.rho r.t = key
/-- The task d lists party j of the committee that it names. The helpers of a packed batch count too. -/
def World.Lists {P : Program G} {g : Tables} (w : World P g) (d : Bytes) (j : Party G) : Prop :=
  ∃ p ∈ decodeParts d, ∃ x ∈ w.committees, hashOf g x.2 = p.getD 3 [] ∧ G.committee j = x.1 ∧
    (.ofNat 256 (G.point j) : Fin 256) ∈ (p.getD 4 []).tail
/-- Host h is the host of the least honest party that the task d lists. -/
def World.Leads (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (d : Bytes) (h : Party G) : Prop :=
  ∃ j, k.host j = h ∧ j ∉ G.corrupt ∧ w.Lists d j ∧ ∀ j', w.Lists d j' → j' ∉ G.corrupt → j ≤ j'
/-- The kind of a task, as one byte: 1 for a key generation, 2 for a batch, 3 for a resharing and 4 for a packed batch. -/
def taskKind (d : Bytes) : Bytes := ((decodeParts d).getD []).getD 1 []
/-- The entry is a start or join of a key generation or a resharing, whatever it showed. -/
def Logged.Keygen (e : Logged G) : Prop :=
  ∃ d, (e.call = .start d ∨ e.call = .join d) ∧ (taskKind d = [1] ∨ taskKind d = [3])
/-- The entry is a start of a task of kind c at the host that leads it, whatever it showed. -/
def World.LedRun (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (c : Bytes) (e : Logged G) : Prop :=
  ∃ d, e.call = .start d ∧ taskKind d = c ∧ w.Leads k d e.host
/-- The game's caps on key generations and resharings, read on the log. A start or join of such a run needs 256 (c + 1) ≤
k.m, where c counts the earlier ones, and a start at the leading host needs fewer earlier such starts than the cap on
its kind. These counts are at least the game's, so the world refuses no later than the game. -/
def World.Caps (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (h : Party G) (x : Public) : Prop :=
  ∀ d, (x = .start d ∨ x = .join d) →
    ((taskKind d = [1] ∨ taskKind d = [3]) → 256 * ((w.log.filter fun e => decide e.Keygen).length + 1) ≤ k.m) ∧
    (x = .start d → taskKind d = [1] → w.Leads k d h → (w.log.filter fun e => decide (w.LedRun k [1] e)).length < G.maxKeys) ∧
    (x = .start d → taskKind d = [3] → w.Leads k d h → (w.log.filter fun e => decide (w.LedRun k [3] e)).length < G.maxReshares)
/-- The call may reach the process of host h: its strings have fewer than 2^60 bytes, its numbers lie below 2^64, the
process has taken fewer than N and fewer than 2^39 calls, and a task is admitted within the caps. A join also needs a
stored share with the task's name, old committee and key on the disk of some host. -/
def World.Passes (k : Kit G) (N : ℕ) {P : Program G} {g : Tables} (w : World P g) (h : Party G) (x : Public) : Prop :=
  k.host h = h ∧ (∀ b ∈ x.strings, b.length < 2 ^ 60) ∧ (∀ n ∈ x.nums, n < 2 ^ 64) ∧ w.calls h < N ∧ w.calls h < 2 ^ 39 ∧
    w.Admits x ∧
    (∀ d, x = .join d → ∃ p ∈ decodeParts d, w.Stored k (p.getD 5 []) (p.getD 3 []) (p.getD 7 [])) ∧ w.Caps k h x

/-- The value that a call returns, if it returns. -/
def returned (r : Result β) : Option β := if h : ∃ x, r = .ok x then some h.choose else none
/-- The world after a start at host h with the result r. A new process replaces the old one and the disk stays. A refused
start changes nothing, and a start that does not return breaks the world. -/
def World.spawn {P : Program G} {g : Tables} (w : World P g) (h : Party G) (committee : Bytes) (r : Result (Option (P.σ g))) :
    Bool × World P g :=
  match returned r with
  | some (some s) => (true, { w with
      proc := update w.proc h (some s), calls := update w.calls h 0, made := w.made + 1, started := update w.started h (w.made, committee) })
  | some none => (false, w)
  | none => (false, { w with broke := true })
/-- The new disk holds each file of the old one, unchanged. -/
def Keeps' (old new : Dig → Option Bytes) : Prop := ∀ a, old a ≠ none → new a = old a
/-- Each file on the disk has fewer than 2^64 bytes. -/
def Fit (d : Dig → Option Bytes) : Prop := ∀ a b, d a = some b → b.length < 2 ^ 64
/-- The world after a call at host h with the result r, which enters the log. A call that does not return, changes or
drops a file, or leaves a file of 2^64 bytes or more breaks the world. -/
def World.take {P : Program G} {g : Tables} (w : World P g) (h : Party G) (x : Public) (r : Result (Shown × P.σ g)) :
    Shown × World P g :=
  match returned r with
  | some (z, s') => if ¬ (Keeps' (w.disk h) (P.disk g s') ∧ Fit (P.disk g s')) then (.word false, { w with broke := true }) else (z, { w with
      proc := update w.proc h (some s'), calls := update w.calls h (w.calls h + 1), disk := update w.disk h (P.disk g s')
      log := ⟨h, (w.started h).1, (w.started h).2, x, z, P.disk g s'⟩ :: w.log })
  | none => (.word false, { w with broke := true })
/-- One move at the table g, with the three fresh values u. A move that fails its tests gets false and changes nothing. -/
def World.move (k : Kit G) (N : ℕ) (P : Program G) (g : Tables) (u : Fin 3 → Sixty) :
    (x : Move G) → World P g → x.Reply × World P g
  | .ora z, w => (g.ora z, w)
  | .fn f, w => (g.call f, w)
  | .committee ρ data, w => if w.Fits k ρ data then (true, { w with committees := (ρ, data) :: w.committees }) else (false, w)
  | .spawn h committee hedge c f, w => if k.host h = h ∧ (∃ x ∈ w.committees, x.2 = committee) ∧ hedge.length = 64 ∧ c < 2 ^ 64 then
      w.spawn h committee (P.start g (List.ofFn (w.seeds h)) hedge committee c ⟨u, f, w.disk h, c⟩) else (false, w)
  | .ask h x f c, w => match w.proc h with
    | some s => if w.Passes k N h x ∧ x.lastCount c < 2 ^ 64 ∧ (f.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d) then
        w.take h x (P.call g x ⟨u, f, w.disk h, c⟩ s) else (.word false, w)
    | none => (.word false, w)
/-- The distribution of the result and the last state of a program whose calls ans answers. -/
def distOn {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → PMF (α × σ)
  | .ret a, s => PMF.pure (a, s)
  | .draw p f, s => p.bind fun b => distOn ans (f b) s
  | .ask x f, s => (ans x s).bind fun r => distOn ans (f r.1) r.2
/-- The play of the attacker at the table g. The seeds of the host keys are uniform, and each move draws three fresh
values. -/
def play (k : Kit G) (N : ℕ) (P : Program G) (g : Tables) (A : Attacker G α) : PMF (α × World P g) :=
  (PMF.uniformOfFintype (Party G → Dig)).bind fun s =>
    distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move k N P g u x w)
      (A fun j => (k.K.gen (s j)).1) ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World P g)
/-- The mean of f over the drawn tables, taken from above, so that f need not be measurable. -/
def upper (f : Drawn → ℝ≥0∞) : ℝ := (⨅ (u) (_ : Measurable u) (_ : f ≤ u), ∫⁻ d, u d ∂Drawn.dist).toReal
/-- The chance that the world breaks or that the verdict win holds at the end, for the rest r. -/
def chance (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (win : (g : Tables) → α → World P g → Prop) (A : Attacker G α) : ℝ :=
  upper fun d => (play k N P (Tables.of k r d) A).toOuterMeasure {e | e.2.broke ∨ win _ e.1 e.2}
end Refine.MoulinMajorityFull

import Refine.MoulinMajorityFull.Proof.RelaySteps
/-! # The relay as a layer

The relay answers each move of an attacker on code by calls below, to the layer of approvals.
- An oracle call goes below as it is.
- The bytes of a committee go below. The relay never uses a host key for a committee outside the game
(ByteMove.outside), so the wire bars no hash and tests what World.Fits tests.
- A start of a process restarts the host below, and the new process holds no approval. If the committee fails
Committee::from_bytes (KeysOk), the code refuses the start. So does the relay, with no call below.
- A call at a process must pass the tests of World.Passes, which the relay makes on its mirror. It keeps its own
counts for the caps on key generations and resharings. The call then goes to the answer of its kind (Proof.RelayWords,
RelayRuns and RelaySteps).

The relay never asks which words a draw rejects (ByteMove.refused), and the game on code does not show them. The last
step, fin, turns the attacker's output into the one that the game reads. Proof.RelayCosts counts the calls below.

*What it reads.* The relay reads what the attacker knows: public bytes, the moves with their faults and counts, the
setup with its caps and its set of corrupt parties, and the map of hosts. Some of its tests are stated as propositions
and decided by choice, such as the kit's test of a key, the fit of a list and the reading of a report. Only its calls
are counted, and no theorem bounds its running time. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

/-- The number of each Signer. A start is a new process of the operating system, whose one Signer takes the first value of
the counter MADE. -/
def processNumber : ℕ := 0

/-- The relay holds a committee with this hash (World.Holds). -/
def St.Holds (s : St G) (y : Bytes) : Prop := ∃ x ∈ s.committees, x.2.2 = y
/-- The task of a start or a join decodes and names committees that the relay holds (World.Admits). -/
def St.Admits (s : St G) : Public → Prop
  | .start d | .join d => ∃ p ∈ decodeParts d, s.Holds (p.getD 3 []) ∧ (p.getD 1 [] = [3] → s.Holds (p.getD 6 []))
  | _ => True
/-- A host holds a share of this name, on the committee with this hash and for the key with this hash (World.Stored). -/
def St.Stored (k : Kit G) (s : St G) (named old key : Bytes) : Prop :=
  ∃ e ∈ s.stored, e.called = named ∧ e.committee = old ∧ e.key = key ∧ k.host e.host = e.host
/-- The task d lists party j of its committee (World.Lists). -/
def St.Lists (s : St G) (d : Bytes) (j : Party G) : Prop :=
  ∃ p ∈ decodeParts d, ∃ x ∈ s.committees, x.2.2 = p.getD 3 [] ∧ G.committee j = x.1 ∧ (.ofNat 256 (G.point j) : Fin 256) ∈ (p.getD 4 []).tail
/-- Host h leads the run of the task d: it hosts the least honest party that d lists (World.Leads). -/
def St.Leads (k : Kit G) (s : St G) (d : Bytes) (h : Party G) : Prop :=
  ∃ j, k.host j = h ∧ j ∉ G.corrupt ∧ s.Lists d j ∧ ∀ j', s.Lists d j' → j' ∉ G.corrupt → j ≤ j'
/-- The caps of World.Caps on the relay's counts. Each start or join of a key generation or resharing is charged 256
ciphertexts against the kit's cap. The starts at a leading host stay within the setup's caps on keys and on
resharings. -/
def St.Caps (k : Kit G) (s : St G) (h : Party G) (x : Public) : Prop :=
  ∀ d, (x = .start d ∨ x = .join d) →
    ((taskKind d = [1] ∨ taskKind d = [3]) → 256 * (s.keygen + 1) ≤ k.m) ∧
    (x = .start d → taskKind d = [1] → s.Leads k d h → s.keysLed < G.maxKeys) ∧
    (x = .start d → taskKind d = [3] → s.Leads k d h → s.resharingsLed < G.maxReshares)
/-- The tests of World.Passes on the mirror. h is a host, strings have fewer than 2^60 bytes, numbers lie below 2^64, and
the process has taken fewer than N and fewer than 2^39 calls. The task is admitted, a join names a share that some
host holds, and the caps hold. -/
def St.Passes (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (x : Public) : Prop :=
  k.host h = h ∧ (∀ b ∈ x.strings, b.length < 2 ^ 60) ∧ (∀ n ∈ x.nums, n < 2 ^ 64) ∧ p.calls < N ∧ p.calls < 2 ^ 39 ∧
    s.Admits x ∧
    (∀ d, x = .join d → ∃ q ∈ decodeParts d, s.Stored k (q.getD 5 []) (q.getD 3 []) (q.getD 7 [])) ∧ s.Caps k h x
/-- The counts after a start, or a join if new is set, that passed the tests. It counts whatever the call showed, as
World.Caps counts the log. -/
def St.count (k : Kit G) (h : Party G) (new : Bool) (d : Bytes) (_z : Shown) (s : St G) : St G := { s with
  keygen := s.keygen + if taskKind d = [1] ∨ taskKind d = [3] then 1 else 0
  keysLed := s.keysLed + if new = false ∧ taskKind d = [1] ∧ s.Leads k d h then 1 else 0
  resharingsLed := s.resharingsLed + if new = false ∧ taskKind d = [3] ∧ s.Leads k d h then 1 else 0 }
theorem caps_iff (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (s : St G)
    (hL : ∀ d j, w.Lists d j ↔ s.Lists d j) (h1 : s.keygen = (w.log.filter fun e => decide e.Keygen).length)
    (h2 : s.keysLed = (w.log.filter fun e => decide (w.LedRun k [1] e)).length)
    (h3 : s.resharingsLed = (w.log.filter fun e => decide (w.LedRun k [3] e)).length) (h : Party G) (x : Public) :
    w.Caps k h x ↔ s.Caps k h x := by
  have hl : ∀ d h, w.Leads k d h ↔ s.Leads k d h := fun d h => by simp only [World.Leads, St.Leads, hL]
  simp only [World.Caps, St.Caps, hl, h1, h2, h3]

theorem St.count_caps (k : Kit G) {P : Program G} {g : Tables} (w : World P g) (s : St G)
    (hL : ∀ d j, w.Lists d j ↔ s.Lists d j) (h1 : s.keygen = (w.log.filter fun e => decide e.Keygen).length)
    (h2 : s.keysLed = (w.log.filter fun e => decide (w.LedRun k [1] e)).length)
    (h3 : s.resharingsLed = (w.log.filter fun e => decide (w.LedRun k [3] e)).length)
    (h : Party G) (new : Bool) (d : Bytes) (z : Shown) (e : Logged G)
    (he : e.call = if new then .join d else .start d) (hh : e.host = h) :
    (St.count k h new d z s).keygen = ((e :: w.log).filter fun e => decide e.Keygen).length ∧
    (St.count k h new d z s).keysLed = ((e :: w.log).filter fun e => decide (w.LedRun k [1] e)).length ∧
    (St.count k h new d z s).resharingsLed = ((e :: w.log).filter fun e => decide (w.LedRun k [3] e)).length := by
  have hl : w.Leads k d h ↔ s.Leads k d h := by simp only [World.Leads, St.Leads, hL]
  cases new <;> simp only [St.count, List.filter_cons, Logged.Keygen, World.LedRun, he, hh, if_true, if_false,
    Bool.false_eq_true, h1, h2, h3] <;> refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all

/-- The answer to the call x at host h, with the fault f and the count c of the source. As in the game on code, a refusal
shows and nothing changes if the host has no process, St.Passes fails, the count would reach 2^64, or a start or join
meets a source that fails. The relay refuses an approval of key generation or of joining if the host holds a share on
that committee, the latter after certRead, since the code verifies the file before it reads the disk. -/
def St.ask (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (x : Public) (f : Fault) (c : ℕ) : Dn G (Shown × St G) :=
  match s.procs h with
  | none => pure (.word false, s)
  | some p =>
    if s.Passes k N h p x ∧ x.lastCount c < 2 ^ 64 ∧ (f.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d) then
      let p := { p with calls := p.calls + 1 }
      let s := s.put h p
      match x with
      | .start d => (fun r => (r.1, St.count k h false d r.1 r.2)) <$> s.start h p f c false d
      | .join d => (fun r => (r.1, St.count k h true d r.1 r.2)) <$> s.start h p f c true d
      | .openSigning b o => s.sign h p c b o
      | .step b cm pr φ => s.step h p f c b cm pr φ
      | .disclose b => s.disclose h p b
      | .abort b => pure (s.finish h p b)
      | w =>
        let held := match w with
          | .approveKey => ∃ e ∈ s.committees, e.2.1 = p.committee ∧ s.Has h e.2.2
          | .approveJoining _ new _ => ∃ e ∈ s.committees, e.2.1 = new ∧ s.Has h e.2.2
          | _ => False
        if held then (fun _ => (.word false, s)) <$> (match w with | .approveJoining d _ _ => certRead d | _ => pure ())
        else (fun y => (.word y.1, s.put h y.2)) <$> p.word k h f w
    else pure (.word false, s)
/-- The relay's answer to a move. It starts a process under the tests of World.move and KeysOk, and does not read the
fault of that start. -/
def St.host (k : Kit G) (N : ℕ) : (x : Move G) → St G → Dn G (x.Reply × St G)
  | .ora z, s => (·, s) <$> real (.ora z)
  | .fn f, s => (·, s) <$> real (.fn f)
  | .committee ρ data, s => do
    let y ← real (.committee ρ data)
    match y with
    | some _ => (fun a => (true, { s with committees := (ρ, data, a) :: s.committees })) <$> hashing "cohort" [data]
    | none => pure (false, s)
  | .spawn h committee hedge c _, s =>
    if k.host h = h ∧ (∃ x ∈ s.committees, x.2.1 = committee) ∧ hedge.length = 64 ∧ c < 2 ^ 64 ∧ KeysOk k committee then
      (fun _ => (true, { s.put h ⟨processNumber, committee, hedge, c, 0, false, 0, [], [], [], [], [], 0⟩ with made := s.made + 1 }))
        <$> saying (.restart h)
    else pure (false, s)
  | .ask h x f c, s => s.ask k N h x f c

/-- The relay for the kit k and the cap N on the calls of a process, with the last step fin. It has no oracle of its own
and hands the host keys on. -/
def relay (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) :
    Layer (Party G → Bytes) (Move.Reply (G := G)) α (Party G → Bytes) (Approvals.Reply (G := G)) β where
  σ := St G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, { pk := pk })
  host x s := St.host k N x s
  last a s := fin a s
end Refine.MoulinMajorityFull

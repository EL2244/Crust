import ExactSeeds.Robust.Statement.Protocol
import ExactSeeds.Statement.Completes
/-! # The robust form: honest runs over the ideal engine

An honest coordinator drives the parties of `Robust/Statement/Protocol`. It has a message approved, lets one list of preparers make attempts and
another list make gates, and starts a run among any `2f + 1` or more parties that lie in both lists. In each round it reads the places that
the schedule names, gives their values as the reply to all honest online parties, and lets each check pass. This stands for corrupt
parties that send their true messages. The ideal engine has no messages, so no claim of this file says that a run ends beside a party
that lies or is silent.

The claims follow from Lemma 3 of `proofs/yedoma.md` for these runs. They hold for every valid profile, rule, corrupt set, hash, matrix and
short key, start from the empty state, and cover one carry at most. No rate of signing is claimed. Slots are names that the request
gives, so the premises on slots say nothing on where wires lie, and preparers become ready with no locks. -/
noncomputable section
namespace ExactSeeds.Robust.Completes
open Classical Finset Common
open Protocol (topsIn)
open ExactSeeds.Completes (Outcome expected cappedPass carried)
open LowerBounds.Exact (law fixedHash)

section Driver
variable (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key)
/-- A program of the coordinator, under a fixed function in place of the hash. -/
abbrev Driver := Prog (Empty ⊕ Ask Γ ρ) (Two (fun _ => Unit) fun _ => Answer ρ)
def ask (x : Ask Γ ρ) : Driver Γ ρ (Answer ρ) := call (R := Two (fun _ => Unit) fun _ => Answer ρ) (Sum.inr x)
/-- One ask for each honest member of `P`, in turn. It gives the last answer. -/
def toAll (P : Finset (Fin Γ.N)) (x : Fin Γ.N → Ask Γ ρ) : Driver Γ ρ (Answer ρ) :=
  (P \ C).toList.foldlM (fun _ j => ask Γ ρ (x j)) .done
/-- One ask for each attempt of a request, and the value that `get` reads from each answer. -/
def forAttempts {α : Type} [Zero α] (r : Request Γ) (x : ℕ → Ask Γ ρ) (get : Answer ρ → α) : Driver Γ ρ (ℕ → α) :=
  (fun v a => if h : a < r.attempts.length then get (v ⟨a, h⟩) else 0) <$> each r.attempts.length fun a => ask Γ ρ (x a)
/-- Batch `b` is named and joined, goes on, and all honest preparers become ready. -/
def batch (b : ℕ) (q : BatchReq Γ.N) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) : Driver Γ ρ Unit := do
  let _ ← ask Γ ρ (.name q)
  let _ ← toAll Γ ρ C q.prep (.join · b)
  let _ ← ask Γ ρ (.go b z named)
  let _ ← toAll Γ ρ C q.prep (.verdict · b true)
/-- The rounds of a run that is number `n` at each honest online party, from the view `v` and the answer to the last reply. It ends with
a signature or none, and with the last view. -/
def rounds (r : Request Γ) (n : ℕ) : ℕ → List Reply → Answer ρ → Driver Γ ρ (Option Sig × List Reply)
  | 0, v, _ => pure (none, v)
  | left + 1, v, last => do
    let c ← challenges (fun x => pure (H x)) pk r v
    let next (x : Reply) := do rounds r n left (v ++ [x]) (← toAll Γ ρ C r.O (.reply · n x))
    match r.step (fun a => scale (c a).2 (low pk.2)) v, last with
    | .top, _ => do next (.tops (← forAttempts Γ ρ r (fun a => .top (r.name a)) fun | .tops w => w | _ => 0))
    | .shift _, _ => do next (.shifts (← forAttempts Γ ρ r (.look r v · 0) fun | .value (.shifts y) => y | _ => 0))
    | .mark _, _ => do next (.marks (← forAttempts Γ ρ r (.look r v · 0) fun | .value (.marks y) => y | _ => 0))
    | .levels .., _ | .commit .., _ => next .tick
    | .reveal .., _ => next .pass
    | .low .., .value (.residues y) => next (.low y)
    | .band .., .value (.residues y) => next (.band y)
    | .release a, .response z => pure (some (assemble pk.1.2 pk.2 (topsIn v a) (c a).1 (c a).2 z), v)
    | _, _ => pure (none, v)
/-- A run: the start, five rounds up to the last Mark, at most nine for each attempt, and the release. -/
def run (r : Request Γ) (n : ℕ) : Driver Γ ρ (Option Sig × List Reply) := do
  let _ ← toAll Γ ρ C r.O (.start · r)
  rounds H Γ ρ C pk r n (9 * r.attempts.length + 6) [] .done

/-- The preparers of attempts and of gates, the online parties, the message, the values that the adversary names for the batches and
for the gates, and the slots of attempts and gates. -/
structure Session where
  (prep prep' O : Finset (Fin Γ.N)) (msg : Bytes) (z z' : ρ.Z) (named : ℕ → Vec 6 ℤ) (slot gateSlot : ℕ → Fin (Γ.f + 1))
variable {Γ ρ} (x : Session Γ ρ)
/-- The first run names the `k` attempts of batch 0 and the `g` gates of batch 1. -/
def Session.request (k g : ℕ) : Request Γ := ⟨x.msg, x.O, (List.range k).map (0, ·), (List.range g).map (1, ·), x.slot, x.gateSlot⟩
/-- The approval, a batch of `k` attempts on new parts, a batch of `g` gates, and the first run. -/
def opening (k g : ℕ) : Driver Γ ρ (Option Sig × List Reply) := do
  let _ ← toAll Γ ρ C x.O (.approve · x.msg)
  batch Γ ρ C 0 ⟨x.prep, none, k, k, 0, (List.range k).map fun i => ((0, i), (0, i))⟩ x.z 0
  batch Γ ρ C 1 ⟨x.prep', none, 0, 0, g, []⟩ x.z' x.named
  run H Γ ρ C pk (x.request k g) 0
def sign (k g : ℕ) : Driver Γ ρ (Option Sig) := Prod.fst <$> opening H C pk x k g
/-- One attempt. If it closes at its low part, after three replies, the other preparers close it too. A third batch then makes a fresh
part and carries the kept part, and a second run takes the gate of the first. -/
def signCarried : Driver Γ ρ (Option Sig) := do
  let (o, v) ← opening H C pk x 1 1
  if v.length = 3 then
    let _ ← toAll Γ ρ C (x.prep \ x.O) (.closeAttempt · (0, 0))
    batch Γ ρ C 2 ⟨x.prep, none, 0, 1, 0, [((0, 0), (2, 0))]⟩ x.z 0
    Prod.fst <$> run H Γ ρ C pk { x.request 1 1 with attempts := [(2, 0)] } 1
  else pure o
/-- One attempt and its audit: the signature or none, the last answer to the list, and what the audit tells. -/
def signAudited : Driver Γ ρ (Option Sig × Answer ρ × Answer ρ) := do
  let (o, v) ← opening H C pk x 1 1
  let l : List (Refusal Γ) := [⟨x.request 1 1, v, 0⟩]
  pure (o, ← toAll Γ ρ C x.O (.audit · l), ← ask Γ ρ (.audited x.O l))
end Driver

/-- The result of a coordinator `P` against the parties under the key `s`, with the last state. -/
def play (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair) {α : Type}
    (P : Online.Key → Driver Γ ρ α) : PMF (α × State Γ (Held ρ)) :=
  law ((P (a, image a.2 s)).serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
    (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
/-- Its output, the pairs that are given, and the signed messages. -/
def outcome (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (P : Online.Key → Driver Γ ρ (Option Sig)) : PMF Outcome :=
  (play H C cap a s P).map fun r => (r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed})
/-- Attempts in turn, by their positions, on the nonces `y` and the gates `m`. An attempt with a mark takes no gate, and another takes
the first free gate of its slot. The run ends at the first signature, or if this slot has no gate left. -/
def inTurn {Q S : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes)
    (y : ℕ → Vec 5 ℤ) (m : ℕ → Vec 6 ℤ) (slot gateSlot : ℕ → S) : List ℕ → List ℕ → Prog Q R (Option Sig)
  | [], _ => pure none
  | a :: more, free => do
    let w := A.app (modq (y a))
    let (_, c) ← challengeOf hash mu (tops w)
    if σ.low.Clear (leakW w (scale c s.2)) ∧ σ.ClearY (leakY (y a) (scale c s.1)) then
      match free.find? fun g => gateSlot g = slot a with
      | none => pure none
      | some g => do
        (← honest hash σ B A s mu (y a) (m g)).elim (inTurn hash σ B A s mu y m slot gateSlot more (free.erase g)) fun x => pure (some x)
    else inTurn hash σ B A s mu y m slot gateSlot more free

/-! ## The claims -/

/-- The profile is valid and admits the message, at most `f` parties are corrupt, `2f + 1` or more online parties lie in both lists, the
named values lie in range, the key is short, and `k ≥ 1` attempts within the cap and `g` gates take the same slots. -/
structure Fits {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ) (s : Pair) (x : Session Γ ρ) (k g : ℕ) : Prop where
  valid : Γ.Valid
  admits : Γ.admits x.msg
  corrupt : #C ≤ Γ.f
  sets : 2 * Γ.f + 1 ≤ #x.O ∧ x.O ⊆ x.prep ∧ x.O ⊆ x.prep'
  named : ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ Γ.f * 1023
  short : size s.1 ≤ 4 ∧ size s.2 ≤ 4
  count : 0 < k ∧ k ≤ cap
  slots : (range k).image x.slot = (range g).image x.gateSlot
/-- **A run on `k` attempts and `g` gates** gives what the steps on true values give, on the nonces and gates that the batches draw. -/
def Signs : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (k g : ℕ), Fits C cap s x k g →
  outcome H C cap a s (sign H C · x k g) = expected H a s x.msg fun mu => do
    let kept ← several k (nonce 3) 0; let fresh ← several k (nonce 2) 0; let m ← several g (unif Gate) 0
    inTurn (fixedHash H) Γ.σ Γ.setting.B a.2 s mu (fun i => join (kept i) (fresh i)) (fun i p => (m i p).val + x.named i p)
      x.slot x.gateSlot (List.range k) (List.range g)
/-- **The standard's loop.** If each slot has at least as many gates as attempts, a run on `k` attempts is the loop of the stock signer with
`k` passes, where a pass also fails if a part overflows. -/
def StockLoop : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (k g : ℕ), Fits C cap s x k g → (∀ t, #{i ∈ range k | x.slot i = t} ≤ #{i ∈ range g | x.gateSlot i = t}) →
  outcome H C cap a s (sign H C · x k g) = expected H a s x.msg fun mu => firstSome (cappedPass (fixedHash H) Γ.σ a.2 s mu) k
/-- **A carried part.** If the profile carries kept parts, a later batch signs on the kept part of an attempt that closed at its low part. -/
def Carried : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ), Fits C cap s x 1 1 → Γ.carry = true → 2 ≤ cap →
  outcome H C cap a s (signCarried H C · x) = expected H a s x.msg fun mu => carried (fixedHash H) Γ.σ Γ.setting.B a.2 s mu (x.named 0)
/-- **The stock verifier accepts** each signature that these coordinators give out. -/
def Accepted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (k g : ℕ) (o : Outcome) (σ : Sig), Fits C cap s x k g → o.1 = some σ →
  o ∈ (outcome H C cap a s (sign H C · x k g)).support ∨
    (k = 1 ∧ g = 1 ∧ Γ.carry = true ∧ 2 ≤ cap ∧ o ∈ (outcome H C cap a s (signCarried H C · x)).support) →
  accepts (fixedHash H) 55 (.of a (image a.2 s)) x.msg σ = pure True
/-- **A run can sign.** At the design's test slots a run gives a signature with positive chance, for every hash, matrix and short key. -/
def CanSign : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (k g : ℕ), Fits C cap s x k g → Γ.σ = design → 0 < (outcome H C cap a s (sign H C · x k g)).toOuterMeasure {o | o.1 ≠ none}
/-- **Audits of honest runs pass.** A run on one attempt signs, and then the last honest party refuses an audit on it and nothing is told, or it
gives no signature, and then this party accepts the audit, which tells that all rows are true. The claim covers a list of one attempt, directly after its run. -/
def Audited : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ), Fits C cap s x 1 1 → ∀ r ∈ (play H C cap a s (signAudited H C · x)).support,
  r.1.2 = if r.1.1 = none then (.done, .truth True) else (.refused, .refused)
/-- **True rows of a refusal.** Whatever the coordinator does, the rows of a refused attempt of an honest party are all true only if the
standard refuses this nonce on this message too, or a part overflows its test slots. A reply of another kind, a pass that is withheld, a
close that the adversary forces and a restart leave no refusal, and what an audit tells reaches no honest party. So no claim here limits selective aborts. -/
def AuditSound : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : Driver Γ ρ α), Γ.Valid → #C ≤ Γ.f → size s.1 ≤ 4 → size s.2 ≤ 4 → ∀ r ∈ (play H C cap a s fun _ => B).support,
  ∀ j ∉ C, ∀ y ∈ (r.2.party j).refused,
    let n := r.2.values.nonce y.name
    y.Sound r.2 (tops (a.2.app (modq n))) →
      (digest (fixedHash H) (.of a (image a.2 s)) y.req.msg >>= fun mu => pass (fixedHash H) a.2 s mu n) = pure none ∨
        Γ.σ.Over (leakW (a.2.app (modq n)) 0) (leakY n 0)
end ExactSeeds.Robust.Completes

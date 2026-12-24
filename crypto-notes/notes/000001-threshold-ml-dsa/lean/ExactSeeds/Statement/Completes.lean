import ExactSeeds.Statement.Protocol
/-! # Honest parties sign

An honest coordinator drives the parties of `Statement.Protocol`. It has a message approved, names a batch, lets the honest
preparers join and pass it, and starts a run. In each round it reads the places that the schedule names, gives their values as
the reply to all honest online parties, and lets each check pass. This stands for corrupt parties that send their true messages.
The ideal engine has no messages, so no claim here says that a run ends if a party is absent or stops. In the design all online
parties send, and one that stops ends the run.

The claims hold for every valid profile, rule, corrupt set, hash, matrix and short key. A run gives the signature of the steps
on true values (`honest`), or none. So it is the standard's loop, in which a pass also fails if a part overflows its slots, and
the stock verifier accepts what it gives. The same holds for a second batch that carries the kept part of an attempt that closed
at its low part. All claims start from the empty state, and cover one carry at most. No rate of signing is claimed here. -/
noncomputable section
namespace ExactSeeds.Completes
open Classical Finset Common Protocol
open LowerBounds.Exact (law fixedHash)

/-! ## The honest coordinator -/

section Driver
variable (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (pk : Online.Key)
/-- A program of the coordinator, under a fixed function in place of the hash. -/
abbrev Driver := Prog (Empty ⊕ Ask Γ.N ρ) (Two (fun _ => Unit) fun _ => Answer ρ)
def ask (x : Ask Γ.N ρ) : Driver Γ ρ (Answer ρ) := call (R := Two (fun _ => Unit) fun _ => Answer ρ) (Sum.inr x)
/-- One ask for each honest member of `P`, in turn. It gives the last answer. -/
def toAll (P : Finset (Fin Γ.N)) (x : Fin Γ.N → Ask Γ.N ρ) : Driver Γ ρ (Answer ρ) :=
  (P \ C).toList.foldlM (fun _ j => ask Γ ρ (x j)) .done
/-- One ask for each attempt of a request, and the value that `get` reads from each answer. -/
def forAttempts {α : Type} [Zero α] (r : RunReq Γ.N) (x : ℕ → Ask Γ.N ρ) (get : Answer ρ → α) : Driver Γ ρ (ℕ → α) :=
  (fun v a => if h : a < r.attempts.length then get (v ⟨a, h⟩) else 0) <$> each r.attempts.length fun a => ask Γ ρ (x a)
/-- Batch `b` is named and joined, goes on and passes. -/
def batch (b : ℕ) (q : BatchReq Γ.N) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) : Driver Γ ρ Unit := do
  let _ ← ask Γ ρ (.name q)
  let _ ← toAll Γ ρ C q.prep (.join · b)
  let _ ← ask Γ ρ (.go b z named)
  let _ ← toAll Γ ρ C q.prep (.verdict · b true)
/-- The rounds of a run that is number `n` at each honest online party, from the view `v` and the answer to the last reply. The
coordinator follows the schedule of the parties. It ends with a signature or none, and with the last view. -/
def rounds (r : RunReq Γ.N) (n : ℕ) : ℕ → List Reply → Answer ρ → Driver Γ ρ (Option Sig × List Reply)
  | 0, v, _ => pure (none, v)
  | left + 1, v, last => do
    let c ← challenges Γ (fun x => pure (H x)) pk r v
    let next (x : Reply) := do rounds r n left (v ++ [x]) (← toAll Γ ρ C r.O (.reply · n x))
    match step Γ r (fun a => scale (c a).2 (low pk.2)) v, last with
    | .top, _ => do next (.tops (← forAttempts Γ ρ r (fun a => .top (r.attempts.getD a default)) fun | .tops w => w | _ => 0))
    | .shift _, _ => do next (.shifts (← forAttempts Γ ρ r (.look r v · 0) fun | .value (.shifts y) => y | _ => 0))
    | .mark _, _ => do next (.marks (← forAttempts Γ ρ r (.look r v · 0) fun | .value (.marks y) => y | _ => 0))
    | .levels .., _ => next .tick
    | .verdict .., _ => next .pass
    | .low .., .value (.residues y) => next (.low y)
    | .band .., .value (.residues y) => next (.band y)
    | .release a, .response z => pure (some (assemble pk.1.2 pk.2 (topsIn v a) (c a).1 (c a).2 z), v)
    | _, _ => pure (none, v)
/-- A run: the start, the round of approval if there is one, five rounds up to the last Mark, at most six for each attempt, and
the release. -/
def run (r : RunReq Γ.N) (n : ℕ) : Driver Γ ρ (Option Sig × List Reply) := do
  let _ ← toAll Γ ρ C r.O (.start · r)
  let _ ← if Γ.approval = true ∧ r.again = false then toAll Γ ρ C r.O (.approved · n) else pure .done
  rounds H Γ ρ C pk r n (6 * r.attempts.length + 6) [] .done

/-- The preparers, the online parties, the approvers, the message, and the values that the adversary names for a batch and for
its gates. -/
structure Session where (prep O S : Finset (Fin Γ.N)) (msg : Bytes) (z : ρ.Z) (named : ℕ → Vec 6 ℤ)
variable {Γ ρ} (x : Session Γ ρ)
/-- The online set that batches name. -/
def Session.online : Option (Finset (Fin Γ.N)) := if Γ.fixed then some x.O else none
/-- The first batch makes `k` attempts on new parts, and `g` gates. -/
def Session.first (k g : ℕ) : BatchReq Γ.N := ⟨x.prep, x.online, k, k, g, (List.range k).map fun i => ((0, i), (0, i))⟩
/-- The first run names all of them. -/
def Session.request (k g : ℕ) : RunReq Γ.N := ⟨x.msg, x.O, x.S, (List.range k).map (0, ·), (List.range g).map (0, ·), false⟩
/-- The approval, the first batch and the first run. -/
def opening (k g : ℕ) : Driver Γ ρ (Option Sig × List Reply) := do
  let _ ← toAll Γ ρ C x.S (.approve · x.msg)
  batch Γ ρ C 0 (x.first k g) x.z x.named
  run H Γ ρ C pk (x.request k g) 0
/-- One batch and one run on `k` attempts and `g` gates. -/
def sign (k g : ℕ) : Driver Γ ρ (Option Sig) := Prod.fst <$> opening H C pk x k g
/-- One attempt. If it closes at its low part, after three replies, the other preparers close it too. A second batch then makes
a fresh part and carries the kept part. The second run takes the gate of the first, and names its round of approval. -/
def signCarried : Driver Γ ρ (Option Sig) := do
  let (o, v) ← opening H C pk x 1 1
  if v.length = 3 then
    let _ ← toAll Γ ρ C (x.prep \ x.O) (.closeAttempt · (0, 0))
    batch Γ ρ C 1 ⟨x.prep, x.online, 0, 1, 0, [((0, 0), (1, 0))]⟩ x.z 0
    Prod.fst <$> run H Γ ρ C pk ⟨x.msg, x.O, x.S, [(1, 0)], [(0, 0)], Γ.approval⟩ 1
  else pure o
end Driver

/-! ## What a run gives -/

/-- The output of the coordinator, the pairs for which an honest party has sent Release, and the signed messages. -/
abbrev Outcome := Option Sig × Set (Bytes × Sig) × Set Bytes
/-- The outcome of a coordinator `P` against the parties, under the key `s`. -/
def outcome (H : Bytes → Out) {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (P : Online.Key → Driver Γ ρ (Option Sig)) : PMF Outcome :=
  law ((fun r => (r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed})) <$>
    (P (a, image a.2 s)).serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
      (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))
/-- The outcome in which `msg` alone is signed, and the output of `p` on its digest is the output and the one pair given. -/
def expected (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes)
    (p : Bytes → Prog Empty (fun _ => Unit) (Option Sig)) : PMF Outcome :=
  law ((fun o => (o, {y | ∃ σ ∈ o, y = (msg, σ)}, {msg})) <$> (digest (fixedHash H) (.of a (image a.2 s)) msg >>= p))

section Values
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes)
/-- Attempts in turn, on lists of nonces and gates. An attempt with a mark takes no gate. The first signature ends the run. -/
def inTurn : List (Vec 5 ℤ) → List (Vec 6 ℤ) → Prog Q R (Option Sig)
  | y :: ys, m :: ms => do
    let w := A.app (modq y)
    let (_, c) ← challengeOf hash mu (tops w)
    if σ.low.Clear (leakW w (scale c s.2)) ∧ σ.ClearY (leakY y (scale c s.1)) then
      (← honest hash σ B A s mu y m).elim (inTurn ys ms) fun x => pure (some x)
    else inTurn ys (m :: ms)
  | _, _ => pure none
/-- A pass of the standard's loop on a fresh nonce, which also fails if a part overflows its slots. -/
def cappedPass : Prog Q R (Option Sig) := do
  let y ← sample (nonce 5)
  if σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then pure none else pass hash A s mu y
/-- An attempt, and if its low part has a mark, a second attempt on the same kept part and gate. -/
def carried (named : Vec 6 ℤ) : Prog Q R (Option Sig) := do
  let k ← sample (nonce 3); let f ← sample (nonce 2); let m ← sample (unif Gate); let f' ← sample (nonce 2)
  let w := A.app (modq (join k f))
  let (_, c) ← challengeOf hash mu (tops w)
  honest hash σ B A s mu (join k (if σ.low.Clear (leakW w (scale c s.2)) then f else f')) fun p => (m p).val + named p
end Values

/-! ## The claims -/

/-- The profile is valid, at most `f` parties are corrupt, the sets and the named values fit the profile, and the key is short. -/
structure Fits {Γ : Profile} {ρ : Rule} (C : Finset (Fin Γ.N)) (s : Pair) (x : Session Γ ρ) : Prop where
  valid : Γ.Valid
  corrupt : #C ≤ Γ.f
  sets : #x.prep = Γ.M ∧ x.O ⊆ x.prep ∧ #x.O = Γ.T ∧ x.S ⊆ x.O ∧ #x.S = Γ.approvers
  named : ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ Γ.f * 1023
  short : size s.1 ≤ 4 ∧ size s.2 ≤ 4
/-- **A run on `k` attempts and `g` gates** gives what the steps on true values give, on the nonces and gates that the batch draws. -/
def Signs : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
    (x : Session Γ ρ) (k g : ℕ), Fits C s x → 0 < k → 0 < g → k ≤ cap →
  outcome H C cap a s (sign H C · x k g) = expected H a s x.msg fun mu => do
    let kept ← several k (nonce 3) 0; let fresh ← several k (nonce 2) 0; let m ← several g (unif Gate) 0
    inTurn (fixedHash H) Γ.σ Γ.setting.B a.2 s mu ((List.range k).map fun i => join (kept i) (fresh i))
      ((List.range g).map fun i p => (m i p).val + x.named i p)
/-- **One attempt** gives the result of `honest` on a uniform nonce and gate. `Online.Distribution` is about this distribution. -/
def OneAttempt : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (x : Session Γ ρ), Fits C s x → 1 ≤ cap →
  outcome H C cap a s (sign H C · x 1 1) = expected H a s x.msg fun mu => do
    let y ← sample (nonce 5); let m ← sample (unif Gate)
    honest (fixedHash H) Γ.σ Γ.setting.B a.2 s mu y fun p => (m p).val + x.named 0 p
/-- **The standard's loop.** With a gate for each attempt, a run on `k` attempts is the loop of the stock signer with `k` passes,
where a pass also fails if a part overflows. -/
def StockLoop : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (x : Session Γ ρ) (k g : ℕ), Fits C s x → 0 < k → k ≤ g → k ≤ cap →
  outcome H C cap a s (sign H C · x k g) = expected H a s x.msg fun mu => firstSome (cappedPass (fixedHash H) Γ.σ a.2 s mu) k
/-- **A carried part.** If the profile carries kept parts, a second batch signs on the kept part of an attempt that closed at its
low part. -/
def Carried : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (x : Session Γ ρ), Fits C s x → Γ.carry = true → 2 ≤ cap →
  outcome H C cap a s (signCarried H C · x) = expected H a s x.msg fun mu =>
    carried (fixedHash H) Γ.σ Γ.setting.B a.2 s mu (x.named 0)
/-- **The stock verifier accepts** each signature that these coordinators give out. -/
def Accepted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (x : Session Γ ρ) (k g : ℕ) (o : Outcome) (σ : Sig), Fits C s x → o.1 = some σ →
  (0 < k ∧ 0 < g ∧ k ≤ cap ∧ o ∈ (outcome H C cap a s (sign H C · x k g)).support) ∨
    (Γ.carry = true ∧ 2 ≤ cap ∧ o ∈ (outcome H C cap a s (signCarried H C · x)).support) →
  accepts (fixedHash H) 55 (.of a (image a.2 s)) x.msg σ = pure True
/-- **A run can sign.** At the design's slots a run gives a signature with positive chance, for every hash, matrix and short key. -/
def CanSign : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (x : Session Γ ρ) (k g : ℕ), Fits C s x → Γ.σ = design → 0 < k → 0 < g → k ≤ cap →
  0 < (outcome H C cap a s (sign H C · x k g)).toOuterMeasure {o | o.1 ≠ none}
end ExactSeeds.Completes

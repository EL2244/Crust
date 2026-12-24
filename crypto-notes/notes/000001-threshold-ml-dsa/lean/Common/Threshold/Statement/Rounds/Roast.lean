import Common.Threshold.Statement.Rounds.Frost
/-! # A coordinator in the shape of ROAST is robust with no clock

ROAST (Ruffing, Ronge, Jin, Schneider-Bensch and Schröder, ePrint 2022/550, Figure 4) wraps a signer such as FROST. The
coordinator keeps the set of *ready* parties, which owe no reply and have sent a token. As soon as `T` parties are ready it
starts a signing attempt with them, and each reply brings a share and a new token. It never waits for a given party: it
goes on at each reply, and it ends when one attempt has all its shares. A party owes a reply in one attempt at most, so
each stuck attempt holds a party of its own, and at most `#pool - T + 1` attempts start (their Theorem 4.3).

Four points differ from the figure. The coordinator asks for the first tokens. A round here may bring several replies, so
an attempt takes all ready parties, which are exactly `T` if replies come one by one. A request lists all tokens in place of
one aggregate, and no reply comes unasked. And a program is finite, so the coordinator stops after a number of rounds that
covers all requests that it can make.

**Claims.** Under adaptive corruption of `T - 1` parties, no cheaters win the goal with no clock against `T` responsive
parties, none win the goal with deadlines, and none frame a party (`Robust`, `RobustInForm`). Attempts, requests and waits are counted
(`Counts`). The committee signs beside obedient corrupt parties (`Serves`). Two coordinators lose the goal with no clock,
with nobody corrupt: the two-round one of `Statement/Rounds/Frost`, to one lost reply (`TwoRoundsHang`), and one that waits
out a timeout, though it meets the goal with deadlines (`PatienceHangs`). `Frost.PremisesMet` gives a setting that meets
the premises.

**Limits.** The key is dealt, the coordinator is honest, links are authentic, and unforgeability under concurrent attempts,
on which ROAST rests, is not shown for this toy. With no clock a round is one wait of the coordinator. The network may bring
replies one by one, so the count of rounds is a count of waits and not of round trips. Robustness needs `T` honest parties:
at 67 of 100 it bears 33 faulty ones, in at most 34 attempts and 3,501 waits. The coordinator names no silent party, so a
session that fails by silence has no finding, and completeness of blame is not claimed. -/
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N}
/-- What the coordinator knows in a session: the number of each party's next run, the tokens of the ready parties, what
each party owes (a token alone, or a share for a request), the attempts, the shares that passed and the parties whose
reply failed. -/
structure Desk (F G : Type) (N : ℕ) where
  (count : Fin N → ℕ) (token : Fin N → Option (G × G) := fun _ => none)
  (owes : Fin N → Option (Option (Request (types F G N))) := fun _ => none) (attempts : List (Request (types F G N)) := [])
  (share : Request (types F G N) → Fin N → Option F := fun _ _ => none) (bad : Finset (Fin N) := ∅)
/-- The parties of `R` get a request, for a token alone or for a share. -/
def Desk.send (d : Desk F G N) (R : Finset (Fin N)) (x : Option (Request (types F G N))) : Desk F G N := { d with
  count c := if c ∈ R then d.count c + 1 else d.count c
  token c := if c ∈ R then none else d.token c
  owes c := if c ∈ R then some x else d.owes c
  attempts := x.toList ++ d.attempts }
/-- The replies `o` have come, and `ok` says which of them pass. A party whose reply passes is ready again. -/
def Desk.hear (d : Desk F G N) (o : Fin N → Option (Option F × (G × G))) (ok : Fin N → Prop) : Desk F G N :=
  let Came (c : Fin N) := (d.owes c).isSome ∧ (o c).isSome
  { d with
    token c := if Came c ∧ ok c then (o c).map (·.2) else d.token c
    owes c := if Came c then none else d.owes c
    share r c := if d.owes c = some (some r) ∧ Came c ∧ ok c then (o c).bind (·.1) else d.share r c
    bad := d.bad ∪ univ.filter fun c => Came c ∧ ¬ ok c }
/-- The attempt has all its shares. -/
def Desk.Full (d : Desk F G N) (r : Request (types F G N)) : Prop := ∀ c ∈ r.signers, (d.share r c).isSome
/-- The parties of the pool that owe nothing and have sent a token. -/
def Desk.ready (d : Desk F G N) (P : Finset (Fin N)) : Finset (Fin N) := {c ∈ P | (d.token c).isSome}
variable (Φ) (pub : G × (Fin N → G)) (s : ℕ)
/-- The request goes to each party of `R`, in its next run. -/
def asks (d : Desk F G N) (R : Finset (Fin N)) (x : Option (Request (types F G N))) (c : Fin N) : Option (Input (scheme Φ)) :=
  if c ∈ R then some (Nat.pair s (d.count c), .inl (x.elim (.other 0) .sign)) else none
/-- The reply to a request to sign passes if it holds a share that meets the check. -/
def check (d : Desk F G N) (o : Fin N → Option (Option F × (G × G))) (c : Fin N) : Code F G N Prop := match d.owes c, o c with
  | some (some r), some y => (fun v => ∃ z ∈ y.1, Φ.Passes r v c (pub.2 c) z) <$> challenge r
  | _, _ => pure True
/-- One round: send the request to the parties of `R`, hear what comes, and check each share. -/
def turn (d : Desk F G N) (R : Finset (Fin N)) (x : Option (Request (types F G N))) : Lead Φ id (Desk F G N) := do
  let o ← call (Act.round (asks Φ s d R x))
  let ok ← hashing (each N (check Φ pub (d.send R x) o))
  pure ((d.send R x).hear o ok)
variable (h : Holding (types F G N)) (P : Finset (Fin N)) (m : ℕ)
/-- At most `n` more rounds. The session ends with a signature once an attempt has all its shares, and with none if too many
replies have failed. Otherwise the ready parties start an attempt if they are enough, and the coordinator waits. -/
def loop (n : ℕ) (d : Desk F G N) : Lead Φ id (Verdict (types F G N) × (Fin N → ℕ)) :=
  match d.attempts.find? fun r => decide (d.Full r), n with
  | some r, _ => (fun v => ({ sig := some (v.2.1, ∑ c ∈ r.signers, (d.share r c).getD 0), found := guilty d.bad }, d.count)) <$>
      hashing (challenge r)
  | none, 0 => pure ({ found := guilty d.bad }, d.count)
  | none, n + 1 =>
    if #P < Φ.T + #d.bad then pure ({ found := guilty d.bad }, d.count)
    else if Φ.T ≤ #(d.ready P) then
      turn Φ pub s d (d.ready P) (some ⟨h, d.ready P, m, fun c => (d.token c).getD 0⟩) >>= loop n
    else turn Φ pub s d ∅ none >>= loop n
/-- The number of requests that the coordinator can make: one for a token and one in each attempt, for each party. -/
def fuel (T : ℕ) (P : Finset (Fin N)) : ℕ := #P * (#P - T + 2)
/-- The coordinator remembers the number of each party's next run. It first asks each party of the pool for a token. A
*patient* one then waits one more round for late tokens, as a coordinator with a timeout does. -/
abbrev coordinator (patient : Bool := false) : Coordinator (scheme Φ) where
  Mem := Fin N → ℕ
  fresh := 0
  lead pub s t k := match t with
    | .sign h P m => if h = Φ.holding pub.1 then do
        let d ← turn Φ pub s { count := k } P none
        let d ← if patient then turn Φ pub s d ∅ none else pure d
        loop Φ pub s h P m (fuel Φ.T P) d
      else pure ({}, k)
    | _ => pure ({}, k)
variable {Φ}
/-- The rounds that send a command to sign. -/
def startsAttempt : Act (scheme Φ) → Bool
  | .round ask => decide (∃ c run r, ask c = some (run, .inl (.sign r)))
  | _ => false
/-- The rounds that send a request to the party `c`. -/
def asksParty (c : Fin N) : Act (scheme Φ) → Bool | .round ask => (ask c).isSome | _ => false

/-- **Robust with no clock, and no framing.** Let `T` parties of the pool be honest, and let the network bring some reply in
each round in which one of them owes one. Then the session ends with a valid signature and never waits in vain, whatever
the other parties do. So it also signs if `T` parties are honest and on time. A party that is named has been corrupted.
The rule of the model may limit the steps in runs of other coordinators. -/
def Robust : Prop := Always fun Φ => ∀ rule (B : Cheaters (scheme Φ)) C n, Free B.name rule →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv B M E C n (K.hung M {}) = 0 ∧ K.adv B M E C n (K.stalled M {}) = 0 ∧
    K.adv B M E C n (K.framed M 1) = 0
/-- **The same in the form of a claim**, with error 0, where the rule allows each step. -/
def RobustInForm : Prop := Always fun Φ => ∀ keep, let K := coordinator Φ; let M := model Φ
  FixedAndRandom fun E => K.Claims M keep E [.hung {}, .stalled {}, .framed 1] fun _ _ _ => 0
/-- **Counts.** At most `#P - T + 1` rounds start an attempt, and each party gets at most `#P - T + 2` requests. So at most
`#P (#P - T + 2)` replies come. The coordinator waits at most once more than that, since its loop stops after `fuel` rounds. This holds whatever the replies and
the hash values are. -/
def Counts : Prop := Always fun Φ => ∀ pub s h P m k, let p := (coordinator Φ).lead pub s (.sign h P m) k
  p.Calls startsAttempt (#P - Φ.T + 1) ∧ (∀ c, p.Calls (asksParty c) (#P - Φ.T + 2)) ∧
    p.Calls Act.isRound (#P * (#P - Φ.T + 2) + 1)
/-- **The positive claim.** Beside fewer than `T` corrupt parties that follow the protocol, the whole committee signs with no
finding, whatever tasks came before. -/
def Serves : Prop := Always fun {_ _ _ _ _ N} Φ => ∀ rule C s next n, Free s rule → #C < Φ.T → Φ.T ≤ N →
  (∀ pub l, l.length = n → ∃ m, next pub l = .sign (Φ.holding pub.1) univ m) → let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv (obedient s next) M E C (n + 1) (K.served M {}) = 1
/-- **A control on waiting for all.** With nobody corrupt and more than `T` parties in the pool, the loss of one party's reply
makes the two-round coordinator end with no signature, so it loses the goal with no clock with chance 1. -/
def TwoRoundsHang : Prop := Always fun Φ => ∀ P j, 0 < Φ.T → Φ.T < #P → j ∈ P →
  let K := Frost.coordinator Φ; let M := model Φ
  let B := meddling Φ id P (fun _ => pure ()) fun o => update o j none
  FixedAndRandom fun E => K.adv B M E ∅ 1 (K.hung M {}) = 1
/-- **A control on clocks.** The patient coordinator is never stalled while deadlines hold. With no clock it waits for a reply
that nobody owes, so it loses with chance 1 beside obedient cheaters. The goal with no clock thus asks more than the goal
with deadlines. -/
def PatienceHangs : Prop := Always fun Φ => let K := coordinator Φ true; let M := model Φ
  (∀ B C n, FixedAndRandom fun E => K.adv B M E C n (K.stalled M {}) = 0) ∧ ∀ P m, 0 < Φ.T → Φ.T ≤ #P →
    FixedAndRandom fun E => K.adv (obedient 0 fun pub _ => .sign (Φ.holding pub.1) P m) M E ∅ 1 (K.hung M {}) = 1
end Common.Threshold.Rounds.Roast

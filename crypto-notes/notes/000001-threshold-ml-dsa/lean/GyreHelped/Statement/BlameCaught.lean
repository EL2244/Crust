import GyreHelped.Statement.Blame
/-! # Public blame: a false value is caught in the run

`GyreHelped.Blame.FalseSumCertifies` and `FalseShareCertifies` speak of one step and of a tag that fails its test.
`Completeness` bounds how often an honest checker accepts a false value. This file joins the two within one run: a false sum or
message that reaches an honest checker while it waits for it leaves that checker with a certificate against its author, but
for the chance that `Completeness` gives.

The state of the game holds what honest parties sent, accepted and published, and not what the adversary handed to them. So
the game here is `play` with a *record* beside it: each ask, with the state in which it was made. No party reads the record,
and an event that does not read it keeps its chance (`SameRun`). A sum is *false* if it differs from the hidden row, which on
the nonce row is `ψ = ξ + 8 c s₁` under the signer's challenge. A message is *false* if its share or one of its tag shares for
the signers differs from what its author's coins and key share give under the coordinator's challenge.

The model and its limits are those of `GyreHelped.Blame`: static corruption, and ideal key generation, preprocessing,
loading, message signatures and commitments to the checkers' seeds. An ask carries no label, so each value counts as signed
under its checker's own challenge. A checker that has dropped the batch, or does not wait for the row, ignores the ask, and
the claims say nothing on it. In round 3 the first sum whose tag fails is published. It may be the other of the two, and its
value may be true. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Function Common
open Layer (shamir)
variable {N r : ℕ}

/-! ## The game with a record -/

/-- The asks of a run, newest first, each with the state in which it was made. -/
abbrev Record (N r : ℕ) := List (Ask N r × State N r)
/-- The parties of `parties`, beside a record of the asks that no party reads. -/
def recorded {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
    (E : Engine Q R N r σ) (x : Q₀ ⊕ Ask N r) (z : (State N r × σ) × Record N r) :
    Prog Q R (Two R₀ Ask.Reply x × ((State N r × σ) × Record N r)) := do
  let y ← parties up Γ E x z.1
  pure (y.1, y.2, x.elim (fun _ => z.2) fun x => (x, z.1.1) :: z.2)
/-- The run of `play`, with an event that reads the record too. -/
def playRecorded {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r)
    (goal : Final N r → Record N r → Prop) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s
  let (C, x) ← F.first (a, t)
  if T ≤ C.card then pure False else do
    let coef ← sample (unif (Fin (T - 1) → Vec 5 Fq))
    let share : Fin N → Vec 5 Fq := shamir (modq s.1) coef
    let Γ : Setting N := ⟨H, a, t, T, C⟩
    let (out, (st, X), past) ← (F.rest x fun j => if j ∈ C then some (share j) else none).serve
      (recorded (fun y => call y) Γ (trueEngine a.2 share)) (([], 0), [])
    pure (goal ⟨Γ, s, share, out, st, X⟩ past)

/-! ## A lie that leaves no certificate -/

/-- The ask hands signer `i` this sum of a row, with its tag, for attempt `a` of batch `b`. Round 3 hands two sums. -/
inductive Hands (b a : ℕ) (i : Fin N) : Ask N r → Row → Vec 6 Fq × Tag r → Prop
  | digits (s) : Hands b a i (.second b a i s) .digits s
  | nonce (s s') : Hands b a i (.third b a i s s') .nonce s
  | rounding (s s') : Hands b a i (.third b a i s s') .rounding s'
  | mask (s) : Hands b a i (.fourth b a i s) .mask s

namespace Final
variable (f : Final N r) (past : Record N r)
/-- At the end of the run the checker `v` of batch `b` has published the statement `x`, and on it the judge names `p`. -/
def Holds (b : ℕ) (v : Party N) (x : Stmt N r) (p : Party N) : Prop :=
  ∃ B, f.st[b]? = some B ∧ B.cert v = some x ∧ judge f.Γ f.st x = some p
/-- At some time a corrupt coordinator handed a false sum to an honest signer `i` that was waiting for it (it had sent its
message for the row, had accepted no sum of the row and had not dropped the batch), and at the end `i` has not published a
sum of that ask, under its challenge of that time, on which the judge names the coordinator. -/
def MissedSum : Prop := ∃ x st, (x, st) ∈ past ∧ ∃ b a B t i row s, find st b a = some (B, t) ∧ B.honest = false ∧
  (t.sent i row).isSome ∧ t.took i row = none ∧ B.cert (some i) = none ∧
  Hands b a i x row s ∧ s.1 ≠ f.truth b a row (t.chalOf f.Γ i) ∧
  ¬ ∃ row' s', Hands b a i x row' s' ∧
    f.Holds b (some i) (.sum b a row' (rowChal row' (t.chalOf f.Γ i)) i s'.1 s'.2) none
/-- At some time a corrupt signer `j` sent a false message (on its share or on a tag share for a signer) to an honest
coordinator that was waiting for it (the row was due, it had accepted no message of `j` for the row and had not closed the
batch), and at the end the coordinator has not published that message, under its challenge of that time, with the judge
naming `j` on it. -/
def MissedShare : Prop := ∃ b a row j m st, (Ask.deliver b a row j m, st) ∈ past ∧ ∃ B t, find st b a = some (B, t) ∧
  B.honest = true ∧ j ∈ B.S ∩ f.Γ.C ∧ t.Due f.Γ B.S row ∧ t.got j row = none ∧ B.cert none = none ∧
  ¬ (m.1 = (message B t j row (t.chal0 f.Γ B.S)).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row (t.chal0 f.Γ B.S)).2.1 i) ∧
  ¬ f.Holds b none (.share b a row (rowChal row (t.chal0 f.Γ B.S)) j m) (some j)
end Final

/-! ## The claims -/

/-- **The record changes nothing.** An event that does not read the record has the chance that it has in `play`. -/
def SameRun : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T : ℕ) (F : Forger H expandA N r)
  (goal : Final N r → Prop), (W H expandA).Pr (playRecorded T F fun f _ => goal f) = (W H expandA).Pr (play T F goal)
/-- **A false sum is caught.** But for `T q^-r` for each batch, each false sum that a corrupt coordinator hands to an honest
signer that waits for it leaves that signer with a certificate against the coordinator, on a sum of the same round. -/
def FalseSumCaught : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q → (W H expandA).Pr (playRecorded T F Final.MissedSum) ≤ nb * T / (q : ℝ) ^ r
/-- **A false message is caught.** But for `q^-r` for each batch, each false message that a corrupt signer sends to an honest
coordinator that waits for it leaves the coordinator with a certificate against that signer, on that message. -/
def FalseShareCaught : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
  F.Bounds nb n → N < q → (W H expandA).Pr (playRecorded T F Final.MissedShare) ≤ nb / (q : ℝ) ^ r
end GyreHelped.Blame

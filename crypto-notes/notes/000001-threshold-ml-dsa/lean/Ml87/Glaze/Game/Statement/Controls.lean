import Ml87.Glaze.Game.Statement.Honest
-- A copy of `Glaze.Game.Statement.Controls` at the constants of ML-DSA-87.
/-! # Glaze over the ideal check: controls

Each control changes one rule of the model or of the scheme, and prints an adversary that then wins. A guess wins with a positive
chance in every scheme. Two controls win for certain. The other three win as often as the honest network signs, which says more than a guess
only as far as that rate is known. `Statement/Signing` bounds it by a share that is measured and not proved. No control speaks of the rules that tie a pool to the row of its size. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-- The result of a network, named as a forgery on `M` under the dealt key. -/
def forging (M : Bytes) (A : Adversary 𝒮 (Option Sig)) : Adversary 𝒮 (Forgery (types Γ)) := fun x =>
  (fun σ => ⟨holding x.1.1, M, σ.getD ⟨[], 0, fun _ => false⟩⟩) <$> A x

/-- **A corrupt set of signers forges.** In the model that bears as many corrupt parties as the set has members, the network runs the code of all members and asks no honest
party. For a set of `T` members this is one party more than the model of the claims bears. The next control needs only `T` parties. -/
def ThresholdForges : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits Qa Qs →
  let M := { model Γ Qa Qs with tolerates _ B := #B ≤ #J.S }
  J.signs Qa Qs C ≤ M.adv (world Γ).env J.S (M.unapproved 0) (forging J.M J.network)
/-- The blocks of the plain experiment, under the key `k` and the deal `d`. -/
def Job.blocks (J : Job Γ) (k : Public) (d : Deal Γ.ρ) : (world Γ).Prog (Option Sig) := do
  let mu ← digest (world Γ).hash k.pk J.M
  let t ← each J.B fun _ => each Γ.ρ.K fun _ => plainAttempt J.S k d mu
  pure (if ∀ b n, (t b n).1 then (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? (·.2)).join else none)
/-- The network with the corrupt parties `S`. It draws a deal that passes the dealer's check and agrees with all that they hold, and it makes the
draws of all members itself. If `S` has `T` parties, they hold all pieces, and only the noises of the other groups are drawn anew. -/
def Job.alone (J : Job Γ) (S : Finset (Party Γ.ρ)) : Adversary (scheme Γ) (Option Sig) := fun x => do
  let d ← sample (given (given (deal Γ.ρ) Γ.Δ.pass) fun d => ∀ i ∈ S, (x.2 i).map (·.2.2.key) = some (d.heldBy i))
  (J.blocks x.1.1 d).via fun y => call (Q := Move (scheme Γ)) (.oracle y)
/-- **`T` corrupt parties forge**, in the model that bears them, also where a set has more than `T` signers. -/
def ThresholdAlone : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) S, Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits Qa Qs → #S = Γ.ρ.T →
  let M := { model Γ Qa Qs with tolerates c B := #B ≤ c.T }
  J.signs Qa Qs C ≤ M.adv (world Γ).env S (M.unapproved 0) (forging J.M (J.alone S))
/-- **`T` corrupt parties hold the key.** Their shares sum to `D` times the dealt key, up to `u₀`. -/
def ThresholdRecovers : Prop := ∀ (Γ : Setting) Qa Qs (S : Finset (Party Γ.ρ)), Γ.ρ ∈ rows → #S = Γ.ρ.T →
  (model Γ Qa Qs).adv (world Γ).env S
    (fun x g => pure (∃ d : Deal Γ.ρ, (∀ i, (g.state i).2.2.key = d.heldBy i) ∧ g.log.pub.1.2 = image g.log.pub.1.1.2 d.secret ∧
      x = Γ.ρ.D • d.secret))
    (fun (pub, st) => pure (∑ i ∈ S, (st i).elim 0 (·.2.2.key.share S i) - Γ.ρ.D • pub.2)) = 1

/-- The scheme with no check of the approval: each input names a message, and Reveal binds the block to it. -/
abbrev lax (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) :=
  { scheme Γ with
    In := In Γ × Bytes
    step i run x u s := match x with
      | .inl t => (scheme Γ).step i run (.inl t) u s
      | .inr (x, M) => (scheme Γ).step i run (.inr x) u (s.1, { s.2.1 with approved := fun _ => some M }, s.2.2) }
/-- The honest coordinator, which now skips the approval and names the message itself. -/
def Job.unasked (J : Job Γ) : Adversary (lax Γ) (Option Sig) := carrying J.S fun pub => (J.lead pub).run.via fun
  | .oracle x => call (Q := Act (lax Γ)) (.oracle x)
  | .net x => call (Q := Act (lax Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some .done
  | .round (.inr x) => call (Q := Act (lax Γ)) (.round (.inr (x, J.M)))
/-- **The approval must be checked.** Without the check, fewer than `T` corrupt parties, or none, are enough to forge. -/
def LaxForged : Prop := ∀ (Γ : Setting) Qa Qs C C' (J : Job Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits Qa Qs → #C' < Γ.ρ.T →
  let M : Model (lax Γ) := .static fun c => c.T - 1
  J.signs Qa Qs C ≤ M.adv (world Γ).env C' (M.unapproved 0) (forging J.M J.unasked)

/-- The scheme with one more input: a party responds on the attempt and challenge that the network names, with no check and as often
as it is asked. It still adds its nonce and its masks. -/
abbrev careless (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) :=
  { scheme Γ with
    In := In Γ ⊕ B32 × Finset (Party Γ.ρ) × ℕ × Chal
    step i run x u s := match x with
      | .inl t => (scheme Γ).step i run (.inl t) u s
      | .inr (.inl x) => (scheme Γ).step i run (.inr x) u s
      | .inr (.inr (id, S, n, c)) => (fun r => ((.response r.1, []), s)) <$> operate s.1 i (.respond id S n 0 c 0) s.2.2 }
/-- After any run `A`, asks party `i` twice on one attempt, and takes the difference. -/
def twice (A : Adversary (careless Γ) α) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (c : Chal) :
    Adversary (careless Γ) Response := fun x => do
  let ask (c : Chal) : Prog (Move (careless Γ)) Move.Reply Response :=
    (fun | some (.response z, _) => z | _ => 0) <$> call (Q := Move (careless Γ)) (.step i 0 (.inr (.inr (id, S, n, c))))
  let _ ← A x
  pure ((← ask c) - (← ask 0))
/-- **Two responses on one nonce show the share.** The network learns `c` times the first part of the share of an honest party, modulo `q`, for certain. -/
def TwiceShows : Prop := ∀ (Γ : Setting) (α : Type) (A : Adversary (careless Γ) α) C i id S n c, i ∉ C →
  (Model.static (S := careless Γ) fun c => c.T - 1).adv (world Γ).env C
    (fun z g => pure (z = timesShare (Γ := Γ) c ((g.state i).2.2.key.share S i))) (twice A i id S n c) = 1

end Glaze.Game

import Ml87.Glaze.Joined.Statement.Honest
-- A copy of `Glaze.Joined.Statement.Controls` at the constants of ML-DSA-87.
/-! # The joined form: controls over the check and over session and board

Each control changes one rule of the model or of the scheme, and prints an adversary that then wins or moves the test. A guess wins with a positive chance in every scheme. The controls on approval and
threshold win as often as the honest network signs, which says more than a guess only as far as that rate is known, and no claim bounds it. Those on verifiers and links show a coin that one member shifts at will, and
that the rule catches the same member. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-- The result of a network, named as a forgery on `M` under the dealt key. -/
def forging (M : Bytes) (A : Adversary 𝒮 (Option Sig)) : Adversary 𝒮 (Forgery (types Γ)) := fun x =>
  (fun σ => ⟨holding x.1.1, M, σ.getD ⟨[], 0, fun _ => false⟩⟩) <$> A x

/-! ## Threshold and approval -/
/-- The network with the corrupt parties `S`. It draws a deal that passes the dealer's check and agrees with all that they hold, and it makes the draws of all members itself. -/
def Job.alone (J : Job Γ) (S : Finset (Party Γ.ρ)) : Adversary (scheme Γ) (Option Sig) := fun x => do
  let d ← sample (given (given (deal Γ.ρ) Γ.Δ.pass) fun d => ∀ i ∈ S, (x.2 i).map (·.2.2.key) = some (d.heldBy i))
  (J.blocks x.1.1 d (fun _ => untested) 0).via fun y => call (Q := Move (scheme Γ)) (.oracle y)
/-- **`T` corrupt parties forge**, in the model that bears them, also where a set has more than `T` signers. -/
def ThresholdAlone : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) S, Γ.OnLines → J.Fits Qa Qs → #S = Γ.ρ.T →
  let M := { model Γ Qa Qs with tolerates c B := #B ≤ c.T }
  J.signs Qa Qs C ≤ M.adv (world Γ).env S (M.unapproved 0) (forging J.M (J.alone S))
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
def LaxForged : Prop := ∀ (Γ : Setting) Qa Qs C C' (J : Job Γ), Γ.OnLines → J.Fits Qa Qs → #C' < Γ.ρ.T →
  let M : Model (lax Γ) := .static fun c => c.T - 1
  J.signs Qa Qs C ≤ M.adv (world Γ).env C' (M.unapproved 0) (forging J.M J.unasked)

/-! ## Responses and shares -/
/-- The scheme with one more input: a party responds on the attempt and challenge that the network names, with no check and as often as it is asked. It still adds its nonce and its masks. -/
abbrev careless (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) :=
  { scheme Γ with
    In := In Γ ⊕ Sid × Finset (Party Γ.ρ) × ℕ × Chal
    step i run x u s := match x with
      | .inl t => (scheme Γ).step i run (.inl t) u s
      | .inr (.inl x) => (scheme Γ).step i run (.inr x) u s
      | .inr (.inr (id, S, n, c)) => (fun r => ((.response r.1, []), s)) <$> operate s.1 i (.respond id S n 0 0 (0, c) 0 0) s.2.2 }
/-- After any run `A`, asks party `i` twice on one attempt, and takes the difference. -/
def twice (A : Adversary (careless Γ) α) (i : Party Γ.ρ) (id : Sid) (S : Finset (Party Γ.ρ)) (n : ℕ) (c : Chal) : Adversary (careless Γ) Response := fun x => do
  let ask (c : Chal) : Prog (Move (careless Γ)) Move.Reply Response :=
    (fun | some (.response z, _) => z | _ => 0) <$> call (Q := Move (careless Γ)) (.step i 0 (.inr (.inr (id, S, n, c))))
  let _ ← A x
  pure ((← ask c) - (← ask 0))
/-- **Two responses on one nonce show the share.** The network learns `c` times the first part of the share of an honest party, modulo `p'`, for certain. -/
def TwiceShows : Prop := ∀ (Γ : Setting) (α : Type) (A : Adversary (careless Γ) α) C i id S n c, i ∉ C →
  (Model.static (S := careless Γ) fun c => c.T - 1).adv (world Γ).env C
    (fun z g => pure (z = timesShare (Γ := Γ) c ((g.state i).2.2.key.share S i))) (twice A i id S n c) = 1
/-- **A share may not be kept as its residue in `[0, q)`.** Its residue in `[0, q)` is the true share modulo `p'` at the entries that are not negative and at no others, so the error of a response reads the signs. -/
def ResidueShows : Prop := ∀ x : Common.Vec 7 ℤ, (∀ i, |x i| < q) → ∀ i, modp (fun i => x i % q) i = modp x i ↔ 0 ≤ x i

/-! ## The ring of verifiers -/
/-- The `T - 2` members before `i`. -/
def nearer (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : Finset (Party Γ.ρ) :=
  {j ∈ S | (#{l ∈ S | l < i} + #S - #{l ∈ S | l < j}) % #S ∈ Icc 1 (Γ.ρ.T - 2)}
/-- **The count is exact.** In a set of `T` or more members, each of at most `T - 1` cheaters has an honest verifier. With one verifier less, some set of fewer than `T` cheaters leaves one of them unchecked. -/
def RingExact : Prop := ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)), 2 ≤ Γ.ρ.T → Γ.ρ.T ≤ #S → ∀ j ∈ S,
  (∀ C : Finset (Party Γ.ρ), #C < Γ.ρ.T → j ∈ C → ∃ i ∈ S \ C, j ∈ before S i) ∧ ∃ C ⊆ S, #C < Γ.ρ.T ∧ j ∈ C ∧ ∀ i ∈ S \ C, j ∉ nearer S i
/-- The scheme in which a party takes the proof of the farthest of its `T - 1` members as true. -/
abbrev sparse (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) :=
  { scheme Γ with step i run x _ s := (fun r => ((r.1.1, []), s.1, r.1.2, r.2)) <$> (control s.1 i run x s.2.1).serve (fun
      | .check id y, v => if ∃ p ∈ s.2.1.pools id, y.who ∈ nearer p.set i then operate s.1 i (.check id y) v else pure (true, v)
      | y, v => operate s.1 i y v) s.2.2 }
/-- The code of the cheaters: member `j` adds `δ` to each score, and they prove and check its true score. -/
def raising (j i : Party Γ.ρ) (δ : Score) (p : Calls Γ α) : Calls Γ α :=
  let lower (x : Claimed Γ) : Claimed Γ := if x.who = j then { x with o := x.o - δ } else x
  p.via fun
    | .inr (.share id n) => (·.map fun E => if i = j then E + δ else E) <$> ask (.share id n)
    | .inr (.prove id x r) => ask (.prove id (lower x) r)
    | .inr (.check id x) => ask (.check id (lower x))
    | y => call y
/-- The honest coordinator on a scheme with the messages of `scheme`, with this code for the cheaters. -/
def Job.raised (J : Job Γ) (j : Party Γ.ρ) (δ : Score) : Adversary (scheme Γ) (Option Sig) :=
  carrying J.S (fun pub => (J.lead pub).run) fun i x u s => raising j i δ ((scheme Γ).step i 0 x u s)
def Job.raised' (J : Job Γ) (j : Party Γ.ρ) (δ : Score) : Adversary (sparse Γ) (Option Sig) :=
  carrying J.S (fun pub => (J.lead pub).run.via fun
    | .oracle x => call (Q := Act (sparse Γ)) (.oracle x) | .net x => call (Q := Act (sparse Γ)) (.net x) | .round x => call (Q := Act (sparse Γ)) (.round x))
    fun i x u s => raising j i δ ((scheme Γ).step i 0 x u s)
/-- **With `T - 2` verifiers a false score passes.** If no honest member checks `j`, the run has the distribution of the plain experiment with the coin `E + δ`. -/
def FewerPass : Prop := ∀ (Γ : Setting) (J : Job Γ) C j (δ : ℤ), Γ.OnLines → J.Fits J.B.size J.B.blocks → j ∈ J.S → j ∈ C → (∀ i ∈ J.S \ C, j ∉ nearer J.S i) →
  (world Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (Model.static (S := sparse Γ) fun c => c.T - 1).play C (J.raised' j δ)) =
    (world Γ).env.law (J.plain (fun _ => untested) δ)
/-- **With `T - 1` verifiers it does not.** In the scheme itself the same network gets no signature. -/
def RingCatches : Prop := ∀ (Γ : Setting) (J : Job Γ) C j (δ : Score), Γ.OnLines → J.Fits J.B.size J.B.blocks → j ∈ J.S → j ∈ C → #C < Γ.ρ.T → δ ≠ 0 →
  (Model.static (S := scheme Γ) fun c => c.T - 1).adv (world Γ).env C (fun σ _ => pure (σ ≠ none)) (J.raised j δ) = 0

/-! ## The links -/
/-- The steps, where a pool becomes ready also if the final check of the session fails. -/
def trusting (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (step₂ false i run x s).via fun | .inr (.inl (.passed _)) => pure (some 0) | y => call y
/-- The code of a member that adds `δ` to its share of each coin. -/
def adding (δ : Score) (p : Calls₂ Γ α) : Calls₂ Γ α := p.via fun
  | .inr (.inl (.take id S B)) => (·.map fun u g => u g + (fun _ => δ, 0)) <$> run₂ (.take id S B)
  | y => call y
/-- **If a failed final check is ignored, a false total passes.** With one corrupt member `j`, the run has the distribution of the plain experiment with the coin `E + δ`. -/
def FalseTotal : Prop := ∀ (Γ : Setting) τ (J : Job Γ) last j (δ : ℤ) R, Γ.OnLines → Γ.Sound R → J.Fits J.B.size J.B.blocks → 0 < J.B.blocks → last ∈ J.S → j ∈ J.S → last ≠ j →
  (world₂ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (Model.static (S := stepped τ trusting) fun c => c.T - 1).play {j}
    (carrying J.S (fun pub => (J.lead₂ pub last).run) ((stepped τ fun i run x s => adding δ (trusting i run x s)).step · 0))) =
  (world Γ).env.law (J.plain (testedBy τ {j}) δ)
/-- **The final check catches it.** With the steps of the scheme itself, the same network gets a signature with a chance of at most `P⁻⁴`. -/
def FalseCaught : Prop := ∀ (Γ : Setting) τ (J : Job Γ) last j (δ : Score), Γ.OnLines → J.Fits J.B.size J.B.blocks → last ∈ J.S → j ∈ J.S → last ≠ j → δ ≠ 0 →
  (Model.static (S := stepped τ (step₂ false)) fun c => c.T - 1).adv (world₂ Γ).env {j} (fun σ _ => pure (σ ≠ none))
    (carrying J.S (fun pub => (J.lead₂ pub last).run) ((stepped τ fun i run x s => adding δ (step₂ false i run x s)).step · 0)) ≤ 1 / (prime : ℝ) ^ 4

end Glaze.Game.Joined

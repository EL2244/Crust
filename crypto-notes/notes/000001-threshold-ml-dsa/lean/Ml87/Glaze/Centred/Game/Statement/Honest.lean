import Ml87.Glaze.Centred.Game.Statement
import Ml87.Glaze.Centred.Game.Statement.Rotation
-- A copy of `Glaze.Centred.Game.Statement.Honest` at the constants of ML-DSA-87.
/-! # Glaze over the ideal check: the honest run

A scheme that never signs meets every bound on forgery. This file states what the honest coordinator of section 9 of specs/glaze.md
obtains from the parties of `Statement/Protocol`. The coordinator is a program (`lead`). The network carries its messages and runs the code of
the corrupt parties (`network`), and it is an adversary of the same game and model as in the bound on forgery.

* `Correct`: the stock verifier accepts each signature that Combine returns.
* `Runs`: key and result have exactly the distribution of an experiment with no messages, pads, masks or shares of coins (`plain`). It
  draws nonce and score for the rest of each member, and forms the response from the whole key.
* `SignsUnder`, `SignsPrinted` and `Signs`: a signature comes with a positive chance, under each good key and on each row. The attempt of the proof, on a constant hash, passes with the shares of another key too.

No rate is shown in numbers. It is the chance that `plain` returns a signature, which depends on the gain of steering. Here a block is
committed just before it is used, where the specification commits blocks ahead of the message. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-! ## The network -/
/-- What a coordinator does: call an oracle, call the resource in the name of the network, or send one input to all members. -/
inductive Act (𝒮 : Scheme (types Γ) O RO) | oracle (x : O) | net (x : 𝒮.Ask) | round (x : Command (types Γ) ⊕ 𝒮.In)
abbrev Act.Ans : Act 𝒮 → Type | oracle x => RO x | net _ => Unit | round _ => Party Γ.ρ → Option 𝒮.Out
/-- The states of the corrupt parties. -/
abbrev Captured (𝒮 : Scheme (types Γ) O RO) := Party Γ.ρ → Option 𝒮.State
/-- The code that the network runs for each corrupt party. -/
abbrev Codes (𝒮 : Scheme (types Γ) O RO) := Party Γ.ρ → Command (types Γ) ⊕ 𝒮.In → 𝒮.Coins → 𝒮.State →
  Prog (O ⊕ 𝒮.Ask) (Two RO 𝒮.Ans) ((𝒮.Out × List (Note (types Γ))) × 𝒮.State)
/-- Brings an input to party `i`. An honest party takes its step in the game, and the code of a corrupt one runs on its state. -/
def deliver (code : Codes 𝒮) (x : Command (types Γ) ⊕ 𝒮.In) (i : Party Γ.ρ) : StateT (Captured 𝒮) (Prog (Move 𝒮) Move.Reply) (Option 𝒮.Out) := fun st =>
  (st i).elim ((·.map (·.1), st) <$> call (R := Move.Reply) (.step i 0 x)) fun s => do
    let r ← Rounds.obey i (code i x (← sample 𝒮.coins) s)
    pure (r.map (·.1.1), update st i (some (r.elim s (·.2))))
def carry (code : Codes 𝒮) (S : Finset (Party Γ.ρ)) : (x : Act 𝒮) → Captured 𝒮 → Prog (Move 𝒮) Move.Reply (x.Ans × Captured 𝒮)
  | .oracle x, st => (·, st) <$> call (R := Move.Reply) (.oracle x)
  | .net x, st => (fun _ => ((), st)) <$> call (R := Move.Reply) (.ideal none x)
  | .round x, st => forMembers S none (deliver code x) st
/-- The network that serves a coordinator with the members `S`. By default corrupt parties follow the scheme. -/
def carrying (S : Finset (Party Γ.ρ)) (K : Public × Pair → Prog (Act 𝒮) Act.Ans α) (code : Codes 𝒮 := (𝒮.step · 0)) : Adversary 𝒮 α :=
  fun x => Prod.fst <$> (K x.1).serve (carry code S) x.2

/-! ## Steer and Combine -/
/-- What steering returns: the offset `U`, `w₁`, the commitment hash and the challenge. -/
structure Pick where (offset : Common.Vec 7 ℤ) (high : High) (ct : Bytes) (c : Chal)
/-- Steer, with all that Combine reads. -/
def steered {M : Type → Type 1} [Monad M] (R : Rules) (hash : Bytes → M Out) (k : Public) (mu : Bytes) (x : Pad 11) : M (Option Pick) := do
  let y ← each 64 fun j => hash (mu ++ w1Encode (R.high k x j))
  let c ← challenges (fun ct => hash (List.ofFn ct)) y
  pure ((R.pick k x c).map fun j => ⟨R.offset k x, R.high k x j, take 64 (y j), c j⟩)
/-- Combine, on the sum of the responses. -/
def combine (k : Public) (u₀ : Pair) (p : Pick) (sum : Response) : Option Sig :=
  let z := modq p.offset + sum - scale p.c (modq u₀.1)
  let r := k.1.2.app z - scale p.c (scaleUp (high k.2))
  let h : Common.Vec 8 Bool := fun i => highBits r i ≠ p.high i
  if size (centred z) < 524288 - 120 ∧ (∀ i, useHint (h i) (r i) = p.high i) ∧ Common.weight h ≤ 75 then some ⟨p.ct, z, h⟩ else none

/-! ## The coordinator -/
/-- One pool on the order `B` for the set `S`, and one message. -/
structure Job (Γ : Setting) where (S : Finset (Party Γ.ρ)) (id : B32) (B : Order Γ) (M : Bytes)
/-- A program of the coordinator, which may give up. -/
abbrev Lead (𝒮 : Scheme (types Γ) O RO) := OptionT (Prog (Act 𝒮) Act.Ans)
variable (J : Job Γ) (pub : Public × Pair)
def act (x : Act 𝒮) : Lead 𝒮 x.Ans := OptionT.lift (call x)
/-- One round. It gives up unless `read` finds a value in the reply of each member. -/
def Job.round [Zero α] (x : Command (types Γ) ⊕ 𝒮.In) (read : 𝒮.Out → Option α) : Lead 𝒮 (Party Γ.ρ → α) := do
  let y ← act (.round x)
  if ∀ i ∈ J.S, ((y i).bind read).isSome then pure fun i => ((y i).bind read).getD 0 else .fail
/-- Commit, Reveal, Score, Prove, Answer and Combine on block `b`. -/
def Job.block (b : ℕ) : Lead (scheme Γ) Sig := do
  let cm ← J.round (.inr (.commit J.id b)) fun | .commit cm padded => some (cm, padded) | _ => none
  let sums := ∑ i ∈ J.S, (cm i).2
  let seeds ← J.round (.inr (.reveal J.id b (fun i => (cm i).1) sums)) fun | .seed sd => some sd | _ => none
  let os ← J.round (.inr (.score J.id b seeds)) fun | .scores o => some o | _ => none
  let mu ← digest (fun x => act (𝒮 := scheme Γ) (.oracle (.inl x))) pub.1.pk J.M
  let picks ← each J.B.K fun n => do
    let pads ← forMembers J.S 0 fun j => act (𝒮 := scheme Γ) (.oracle (.inr (.cellPad J.id j b (seeds j) n)))
    steered J.B.rules (fun x => act (𝒮 := scheme Γ) (.oracle (.inl x))) pub.1 mu (sums n - ∑ j ∈ J.S, trim J.B.rules.ten (pads j))
  let some (n, p) := (List.finRange J.B.K).findSome? fun n : Fin J.B.K => if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, os j n) then (picks n).map (n, ·) else none
    | .fail
  let _ ← J.round (.inr (.prove J.id b n (os · n))) fun | .proved .. => some () | _ => none
  let z ← J.round (.inr (.answer J.id b)) fun | .response z => some z | _ => none
  (combine pub.1 pub.2 p (∑ i ∈ J.S, z i)).getM
/-- The members approve the message and make the pool. Then the blocks are tried in turn until one gives a signature. -/
def Job.lead : Lead (scheme Γ) Sig := do
  let done : Said Γ → Option Unit := fun | .done => some () | _ => none
  let _ ← J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) done
  let _ ← J.round (.inr (.join J.id J.S J.B)) done
  act (𝒮 := scheme Γ) (.net (.toss J.id))
  let _ ← J.round (.inr (.ready J.id)) done
  (List.range J.B.blocks).firstM (J.block pub)
/-- The honest network. -/
def Job.network : Adversary (scheme Γ) (Option Sig) := carrying J.S fun pub => (J.lead pub).run
/-- The set has the size of the row, the pool stays within the caps, and the set is listed at the row. -/
def Job.Fits (Qa Qs : ℕ) : Prop := #J.S = (Γ.row J.B.row).T' ∧ J.B.size < 2 ^ 16 ∧ J.B.size ≤ Qa ∧ J.B.blocks ≤ Qs ∧ Γ.Δ.listed J.S J.B.row

/-! ## The same draws with no messages -/
/-- One attempt. It tells whether all entries fit. It gives `none` if the attempt is void or misses the window, `some none` if a proof
fails or Combine refuses, and else the signature with `z = U + Σ y₁ + c s₁`. A control adds `δ` to the coin. -/
def plainAttempt (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (mu : Bytes) (δ : ℤ := 0) :
    (world Γ).Prog (Prop × Option (Option Sig)) := do
  let x (i : S) := Γ.Δ.rest d S i
  let e ← sample (indep fun i : S => listed (Γ.Δ.shape B.row (x i)))
  let ω ← sample (tossed Γ.ρ Γ.R); let E ← sample (Γ.row B.row).coin
  let y ← sample (indep fun i : S => committed (Γ.row B.row) k.1.2 (x i) (e i) (ω i))
  let some p ← steered B.rules (world Γ).hash k mu (∑ i, cellsAt B.rules.ten (image k.1.2 (y i).2)) | pure (∀ i, (e i).1.Fits, none)
  let θ ← sample (indep fun i : S => scored (Γ.row B.row) (x i) (e i).1.κ (y i).1.2 p.c)
  pure (∀ i, (e i).1.Fits, if (Γ.row B.row).InWindow (E.1 + δ + ∑ i, θ i : ℤ) then
    some (if ∀ i, (e i).1.Proves (Γ.row B.row) (ω i) p.c (y i).1.1 (θ i) then
      combine k 0 p (modq (∑ i, (y i).2.1) + scale p.c (modq d.secret.1)) else none) else none)
/-- The key, and `B` blocks of attempts. In each block the first attempt that passes decides, and the first signature counts. -/
def Job.plain (δ : ℤ := 0) : (world Γ).Prog (Public × Option Sig) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let mu ← digest (world Γ).hash k.pk J.M
  let t ← each J.B.blocks fun _ => each J.B.K fun _ => plainAttempt J.S J.B k d mu δ
  pure (k, if ∀ b n, (t b n).1 then (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? (·.2)).join else none)

/-! ## The claims -/
/-- Random oracles, or any fixed table in their place. -/
def AllTables (P : Env (Bytes ⊕ Ora Γ) (Hashes Γ) → Prop) : Prop := P (world Γ).env ∧ ∀ g, P (.fixed g)
/-- The network returns a signature, and the verdict of the stock verifier on `M` and the public key meet `P`. -/
def returns (M : Bytes) (P : Prop → Public → Prop) : Goal 𝒮 (Option Sig) := fun σ g =>
  σ.elim (pure False) fun σ => (P · g.log.pub.1) <$> 𝒮.verify g.log.pub g.log.pub.1.pk M σ
/-- The chance of a valid signature under a key that meets `P`, with the corrupt parties `C`. -/
def Job.signs (Qa Qs : ℕ) (C : Finset (Party Γ.ρ)) (P : Public → Prop := fun _ => True) : ℝ :=
  (model Γ Qa Qs).adv (world Γ).env C (returns J.M fun ok k => ok ∧ P k) J.network

/-- **The verifier accepts what Combine returns.** -/
def Correct : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ),
  AllTables fun E => (model Γ Qa Qs).adv E C (returns J.M fun ok _ => ¬ ok) J.network = 0
/-- **The honest run is the plain experiment**, for each set of corrupt parties whose code the network runs. -/
def Runs : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits Qa Qs →
  AllTables fun E => E.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model Γ Qa Qs).play C J.network) = E.law J.plain
/-- **Each good key signs.** If an honest proof fails with a chance of at most one half, a signature comes with a positive chance under
each matrix with even cosets and each deal that the dealer can hand out. -/
def SignsUnder : Prop := ∀ (Γ : Setting) (n : Numbers) C (J : Job Γ), Γ.Fits n → n.fail ≤ 1 / 2 → J.Fits n.Qa n.Qs → 0 < J.B.blocks →
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
    0 < J.signs n.Qa n.Qs C (· = (a, image a.2 d.secret))
/-- **The printed rotation signs**, with each sound dealer and all rules. -/
def SignsPrinted : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) r, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound r → J.Fits Qa Qs → 0 < J.B.blocks →
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
    0 < J.signs Qa Qs C (· = (a, image a.2 d.secret))
/-- **Each row signs** under each list of sets, with some rotation, some sound dealer and the rules of the specification. -/
def Signs : Prop := ∀ ρ ∈ rows, ∀ L, ∃ (R : Rotation) (Δ : Dealer ρ) (r : ℝ), Δ.listed = L ∧ (∀ r, Δ.row r = ρ) ∧ Δ.Sound r ∧
  ∀ heavy Qa Qs C (J : Job ⟨ρ, R, Δ, Δ.steering, heavy⟩), J.Fits Qa Qs → 0 < J.B.blocks → 0 < J.signs Qa Qs C

end Glaze.Game

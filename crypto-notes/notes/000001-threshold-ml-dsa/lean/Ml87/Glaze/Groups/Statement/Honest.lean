import Ml87.Glaze.Groups.Statement.Numbers
-- A copy of `Ml87.Glaze.Joined.Statement.Honest` for keys on small groups.
/-! # The joined form: the honest run, over the check and over session and board

A scheme that never signs meets every bound on forgery. This file states what the honest coordinator of section 7 of specs/glaze-joined.md obtains from the parties. The coordinator is a program (`lead`). The
network carries its messages and runs the code of the corrupt parties (`network`), and it is an adversary of the same game and model as in the bound on forgery.

* `Correct`: the stock verifier accepts each signature that Combine returns. Combine reads the response modulo `p'` and tests the hints on it, so a sum that wrapped gives no false signature.
* `Runs` and `Runs₂`: key and result have exactly the distribution of an experiment with no messages, pads, trees, masks, links or shares of coins (`plain`).
* `SignsUnder`: a signature comes with a positive chance under each good key. The attempt of the proof, on a constant hash, passes with the shares of another key too. `Statement/Runs` and `Played` carry this up to the argument, names and seeds, over the ideal session.

No rate is shown in numbers. A block is committed just before it is used, where the specification commits blocks ahead of the message. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-! ## The network -/
/-- What a coordinator does: call an oracle, call the resource in the name of the network, or send one input to all members. -/
inductive Act (𝒮 : Scheme (types Γ) O RO) | oracle (x : O) | net (x : 𝒮.Ask) | round (x : Command (types Γ) ⊕ 𝒮.In)
abbrev Act.Ans : Act 𝒮 → Type | oracle x => RO x | net _ => Unit | round _ => Party Γ.ρ → Option 𝒮.Out
/-- The states of the corrupt parties, and the code that the network runs for each of them. -/
abbrev Captured (𝒮 : Scheme (types Γ) O RO) := Party Γ.ρ → Option 𝒮.State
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
/-- What steering returns: the offset `U`, `w₁`, the commitment hash, the challenge and the cost. -/
structure Pick where (offset : Common.Vec 7 ℤ) (high : High) (seed : Dig) (c : Chal) (cost : ℤ)
/-- Steer, with all that the call and Combine read. -/
def steered {M : Type → Type 1} [Monad M] (R : Rules) (hash : Bytes → M Out) (k : Public) (mu : Bytes) (x : Pad 11) : M (Option Pick) := do
  let y ← each 1024 fun j => hash (mu ++ w1Encode (R.high k x j))
  let c ← challenges (fun ct => hash (List.ofFn ct)) y
  pure ((R.pick k x c).map fun j => ⟨R.offset k x, R.high k x j, seedOf (y j), c j, R.cost k x j (c j)⟩)
/-- Combine, on the sum of the responses modulo `p'`. -/
def combine (k : Public) (u₀ : Pair) (p : Pick) (sum : Response) : Option Sig :=
  let z : Common.Vec 7 Fq := modq fun i => ((modp p.offset + sum - scale p.c (modp u₀.1)) i).valMinAbs
  let r := k.1.2.app z - scale p.c (scaleUp (high k.2))
  let h : Common.Vec 8 Bool := fun i => highBits r i ≠ p.high i
  if size (centred z) < 524288 - 120 ∧ (∀ i, useHint (h i) (r i) = p.high i) ∧ Common.weight h ≤ 75 then some ⟨List.ofFn p.seed, z, h⟩ else none
/-- The call: the first attempt of least cost among those that are offered. -/
def called {K : ℕ} (f : Fin K → Option (ℤ × α)) : Option α := (((List.finRange K).filterMap f).argmin (·.1)).map (·.2)

/-! ## The coordinator -/
/-- One pool on the order `B` for the set `S`, and one message. -/
structure Job (Γ : Setting) where (S : Finset (Party Γ.ρ)) (id : Sid) (B : Order Γ) (M : Bytes)
/-- A program of the coordinator, which may give up. -/
abbrev Lead (𝒮 : Scheme (types Γ) O RO) := OptionT (Prog (Act 𝒮) Act.Ans)
variable (J : Job Γ) (pub : Public × Pair)
def act (x : Act 𝒮) : Lead 𝒮 x.Ans := OptionT.lift (call x)
/-- One round. It gives up unless `read` finds a value in the reply of each member. -/
def Job.round [Zero α] (x : Command (types Γ) ⊕ 𝒮.In) (read : 𝒮.Out → Option α) : Lead 𝒮 (Party Γ.ρ → α) := do
  let y ← act (.round x)
  if ∀ i ∈ J.S, ((y i).bind read).isSome then pure fun i => ((y i).bind read).getD 0 else .fail
/-- Commit, Reveal, Score, Prove, Answer and Combine on block `b`. An attempt with no pick gets zero bytes. -/
def Job.block (b : ℕ) : Lead (scheme Γ) Sig := do
  let hash (x : Bytes) := act (𝒮 := scheme Γ) (.oracle (.inl x)); let ora (z : Ora Γ) := act (𝒮 := scheme Γ) (.oracle (.inr z))
  let cm ← J.round (.inr (.commit J.id b)) fun | .commit cm padded => some (cm, padded) | _ => none
  let sums := ∑ i ∈ J.S, (cm i).2
  let leaves ← each J.B.K fun n => ora (.sumLeaf J.id b n (sums n))
  let tree ← HashTree.grow (fun l r => ora (.sumTree l r)) J.B.depth (padWith 0 leaves)
  let e ← ora (.bound (← ora (.padsListed (onSet J.S fun i => (cm i).1))) tree.top)
  let seeds ← J.round (.inr (.reveal J.id b e)) fun | .seed sd => some sd | _ => none
  let mu ← digest hash pub.1.pk J.M
  let picks ← each J.B.K fun n => do
    let pads ← forMembers J.S 0 fun j => ora (.cellPad J.id j b (seeds j) n)
    steered J.B.rules hash pub.1 mu (sums n - ∑ j ∈ J.S, pads j)
  let os ← J.round (.inr (.score J.id b (padWith 0 fun n => (picks n).elim 0 (·.seed)))) fun | .scores o => some o | _ => none
  let some (n, p) := called fun n : Fin J.B.K => if J.B.line.InWindow (∑ j ∈ J.S, os j n) then (picks n).map fun p => (p.cost, n, p) else none
    | .fail
  let ls ← J.round (.inr (.prove J.id b n (sums n) (tree.path J.B.depth n) seeds (os · n))) fun | .proved ℓ => some ℓ | _ => none
  let z ← J.round (.inr (.answer J.id b ls)) fun | .response z => some z | _ => none
  (combine pub.1 pub.2 p (∑ i ∈ J.S, z i)).getM
/-- The members approve the message and make the pool. Then the blocks are tried in turn until one gives a signature. -/
def Job.lead : Lead (scheme Γ) Sig := do
  let done : Said Γ → Option Unit := fun | .done => some () | _ => none
  let _ ← J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) done
  let _ ← J.round (.inr (.join J.id J.S J.B)) done
  act (𝒮 := scheme Γ) (.net (.toss J.id 0 0))
  act (𝒮 := scheme Γ) (.net (.name J.id 0))
  let _ ← J.round (.inr (.ready J.id)) done
  (List.range J.B.blocks).firstM (J.block pub)
/-- The honest network. -/
def Job.network : Adversary (scheme Γ) (Option Sig) := carrying J.S fun pub => (J.lead pub).run
/-- The set has the size of the row, the pool stays within the caps, and the set is listed at the row. -/
def Job.Fits (Qa Qs : ℕ) : Prop := #J.S = J.B.line.T' ∧ J.B.size < 2 ^ 17 ∧ J.B.size ≤ Qa ∧ J.B.blocks ≤ Qs ∧ Γ.Δ.listed J.S J.B.row

/-! ## The same draws with no messages -/
/-- The test that always keeps a trial, which stands for no test. -/
def untested : Testing := fun _ => pure (some 0)
/-- One attempt under the twists `w`, where member `i` runs the test `τ i`. It gives `none` if the attempt is void or misses the window. Else it gives the cost of the pick, with `none` if a proof or its test fails or Combine refuses, and else with the
signature for `z = U + Σ y₁ + c s₁` modulo `p'`. A control adds `δ` to the coin. -/
def plainAttempt (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (mu : Bytes) (τ : Party Γ.ρ → Testing) (δ : ℤ) (w : Party Γ.ρ → Twist Γ.R) :
    (world Γ).Prog (Option (ℤ × Option Sig)) := do
  let x (i : S) := Γ.Δ.rest d S i
  let e ← sample (indep fun i : S => listed (Γ.Δ.shape B.row (x i))); let E ← sample B.line.coin
  let y ← sample (indep fun i : S => committed B.line k.1.2 (x i) (e i) (w i))
  let some p ← steered B.rules (world Γ).hash k mu (∑ i, cells (image k.1.2 (y i).2)) | pure none
  let θ ← sample (indep fun i : S => scored B.line (x i) (e i).1.κ (y i).1.2 p.c); let t ← sample (indep fun i : S => τ i (e i).1.a)
  pure (if B.line.InWindow (E.1 + δ + ∑ i, θ i : ℤ) then
    some (p.cost, if ∀ i, (e i).1.Proves B.line (w i) p.c (y i).1.1 (θ i) ∧ t i ≠ none then
      combine k 0 p (modp (∑ i, (y i).2.1) + scale p.c (modp d.secret.1)) else none) else none)
/-- The blocks under the key `k` and the deal `d`. Each has one toss. In each block the called attempt decides, and the first signature counts. -/
def Job.blocks (k : Public) (d : Deal Γ.ρ) (τ : Party Γ.ρ → Testing) (δ : ℤ) : (world Γ).Prog (Option Sig) := do
  let mu ← digest (world Γ).hash k.pk J.M
  let t ← each J.B.blocks fun _ => do
    let ω ← sample (spun (Party Γ.ρ) Γ.R J.B.K)
    called <$> each J.B.K fun n => plainAttempt J.S J.B k d mu τ δ fun i => (ω i).at n
  pure ((List.ofFn t).findSome? Option.join)
/-- The key and the result. -/
def Job.plain (τ : Party Γ.ρ → Testing := fun _ => untested) (δ : ℤ := 0) : (world Γ).Prog (Public × Option Sig) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  (k, ·) <$> J.blocks k d τ δ

/-! ## The claims over the check -/
/-- Random oracles, or any fixed table in their place. -/
def AllTables (P : Env (Bytes ⊕ Ora Γ) (Hashes Γ) → Prop) : Prop := P (world Γ).env ∧ ∀ g, P (.fixed g)
/-- The network returns a signature, and the verdict of the stock verifier on `M` and the public key meet `P`. -/
def returns (M : Bytes) (P : Prop → Public → Prop) : Goal 𝒮 (Option Sig) := fun σ g =>
  σ.elim (pure False) fun σ => (P · g.log.pub.1) <$> 𝒮.verify g.log.pub g.log.pub.1.pk M σ
/-- The chance of a valid signature under a key that meets `P`, with the corrupt parties `C`. -/
def Job.signs (Qa Qs : ℕ) (C : Finset (Party Γ.ρ)) (P : Public → Prop := fun _ => True) : ℝ :=
  (model Γ Qa Qs).adv (world Γ).env C (returns J.M fun ok k => ok ∧ P k) J.network
/-- **The verifier accepts what Combine returns.** -/
def Correct : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ), AllTables fun E => (model Γ Qa Qs).adv E C (returns J.M fun ok _ => ¬ ok) J.network = 0
/-- **The honest run is the plain experiment**, for each set of corrupt parties whose code the network runs. -/
def Runs : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ), Γ.OnLines → J.Fits Qa Qs →
  AllTables fun E => E.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model Γ Qa Qs).play C J.network) = E.law J.plain
/-- **Each good key signs.** If an honest proof fails with a chance of at most one half, a signature comes with a positive chance under each matrix with even cosets and each deal that the dealer can hand out. -/
def SignsUnder : Prop := ∀ (Γ : Setting) R Z tail fail Qa Qs C (J : Job Γ), Γ.OnLines → Γ.Sound R → Chances J.B.line Γ.R Z tail fail → fail ≤ 1 / 2 → J.Fits Qa Qs → 0 < J.B.blocks →
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support, 0 < J.signs Qa Qs C (· = (a, image a.2 d.secret))

/-! ## Over session and board -/
variable {τ : Testing}
/-- The input of a block, with no proof marked as failed, and the reply without the trial. -/
def In.outer : In Γ → In₂ Γ
  | commit id b => .commit id b | reveal id b e => .reveal id b e | score id b picks => .score id b picks
  | prove id b k sum path seeds os => .prove id b k sum path seeds os | answer id b ls => .answer id b ls fun _ => false | join id S B => .list id S B | ready id => .ready id
def Said₂.plain : Said₂ Γ → Said Γ | inner y => y | proved ℓ _ => .proved ℓ | _ => .refused
/-- A scheme with the messages and resources of `scheme₂` over the session that deals at List, and the given steps. -/
abbrev stepped (τ : Testing) (step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)) :
    Scheme (types Γ) (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ) :=
  { scheme₂ Γ τ (early Γ) with step i run x _ s := (fun r => ((r.1, []), r.2)) <$> (step i run x s).via fun
      | .inl y => call (R := Two (Hashes₂ Γ) (early Γ).Ans) (.inl y) | .inr y => call (R := Two (Hashes₂ Γ) (early Γ).Ans) (.inr (.inr y)) }
variable {step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)}
/-- The acts of a block, over the board. -/
def boarded : (x : Act (scheme Γ)) → Prog (Act (stepped τ step)) Act.Ans x.Ans
  | .oracle (.inl x) => call (Q := Act (stepped τ step)) (.oracle (.inl x))
  | .oracle (.inr z) => call (Q := Act (stepped τ step)) (.oracle (.inr (.inl z)))
  | .net _ => pure ()
  | .round x => (fun y i => (y i).map (·.plain)) <$> call (Q := Act (stepped τ step)) (.round (x.map id (·.outer)))
/-- Approval, the session with `last` as the member whose shares are not named, List, Toss, Link and Check, and the blocks. -/
def Job.lead₂ (last : Party Γ.ρ) : Lead (stepped τ step) Sig := do
  let done : Said₂ Γ → Option Unit := fun | .inner .done => some () | _ => none
  let _ ← J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) done
  act (𝒮 := stepped τ step) (.net (.inl (J.id, J.S, J.B.bare, last, 0)))
  let lines ← J.round (.inr (.list J.id J.S J.B)) fun | .listed x => some x | _ => none
  let secrets ← J.round (.inr (.toss J.id lines)) fun | .secret s => some s | _ => none
  let x ← J.round (.inr (.link J.id secrets)) fun | .links l t => some ((l.getD · 0), t) | _ => none
  let _ ← J.round (.inr (.check J.id ((List.range J.B.quartets).map (∑ i ∈ J.S, (x i).1)) (fun i => (x i).2) fun _ => false)) done
  let _ ← J.round (.inr (.ready J.id)) done
  .mk (((List.range J.B.blocks).firstM (J.block pub)).run.via boarded)
/-- The honest network. -/
def Job.network₂ (τ : Testing) (last : Party Γ.ρ) : Adversary (scheme₂ Γ τ (early Γ)) (Option Sig) := carrying J.S fun pub => (J.lead₂ (step := step₂ false) pub last).run
/-- **The verifier accepts what Combine returns**, on random oracles and on each fixed table. -/
def Correct₂ : Prop := ∀ (Γ : Setting) τ Qa Qs C (J : Job Γ) last,
  let P E := (model₂ Γ τ (early Γ) Qa Qs).adv E C (returns J.M fun ok _ => ¬ ok) (J.network₂ τ last) = 0
  P (world₂ Γ).env ∧ ∀ g, P (.fixed g)
/-- The board runs the test for honest parties alone. -/
def testedBy (τ : Testing) (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : Testing := if i ∈ C then untested else τ
/-- **The honest run is the plain experiment**, where `last` is an honest member. Under a sound dealer each proof on a key block holds. -/
def Runs₂ : Prop := ∀ (Γ : Setting) τ Qa Qs C (J : Job Γ) last R, Γ.OnLines → Γ.Sound R → J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → last ∉ C →
  (world₂ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model₂ Γ τ (early Γ) Qa Qs).play C (J.network₂ τ last)) = (world Γ).env.law (J.plain (testedBy τ C))

end Glaze.Game.Joined

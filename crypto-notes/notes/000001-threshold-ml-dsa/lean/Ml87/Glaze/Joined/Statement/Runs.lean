import Ml87.Glaze.Joined.Statement.Dealt
import Ml87.Glaze.Joined.Statement.Controls
-- A copy of `Glaze.Joined.Statement.Runs` at the constants of ML-DSA-87.
/-! # The joined form: honest runs over the argument and with names, and controls on the argument

The coordinator of `Statement/Honest` now hands the proofs that came with Link and Prove on with Check and Answer. An honest proof checks unless the work ran out of tries, and the matrix of a trial is fresh
unless a masked `y` repeats. So the run has the distribution of the plain experiment with real trials, up to these chances (`Runs₃`). No rate of signing is shown in numbers, so `Signs₃` and `SignsNamed` say apart
that a signature comes with a positive chance. All runs here are over the ideal session.

Of the rules in section 10 of proofs/glaze-joined.md, no control covers these: a leaf at its own place, one release under a rotation, bits before the
combinations, values before the positions, the blind column, both ranges on
the pad, the bound `N₁`, no trial on a failed witness, the size of the set, five random values, List before Toss, pads, the tie in the key statement, `e` before the pad, steering at the call, the first
admissible point and names in hashes. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest MvPolynomial
open Finset hiding image
variable {Γ : Setting} (J : Job Γ)

/-! ## The argument accepts honest proofs -/
/-- **Completeness.** With random oracles, the verifier refuses the opening of a party whose committed values meet the relation of a block with a chance of at most `2⁻¹⁴⁰⁰`. The same holds
for the key block, where the party always gives a proof. -/
def Accepts : Prop := ∀ (Γ : Setting) id i K B κ ν (e : ℕ → Option Leaf), Short κ →
  (∀ (s : FullClaim Γ) x r, Γ.line s.row ∈ lines → Tame s.w.1.rounded → (∀ k, |s.pick.2 k| ≤ 1) → s.n < B * K → (sheetOf (κ, ν) e).Proves x s r →
    (Env.random Ora₃.law).Pr (do
      let m ← commitPool id i K B (κ, ν) e
      (← m.prove id i s r).elim (pure False) fun o => (¬ ·) <$> o.2.check (id, i, s.n / K, m.listed.1.getD (s.n / K) 0) K s.shown) ≤ 2⁻¹ ^ 1400) ∧
  ∀ s : KeyClaim, s.Holds (κ, ν) → (Env.random (Ora₃.law (Γ := Γ))).Pr (do
    let m ← commitPool id i K B (κ, ν) e
    (← m.proveKey id i s).elim (pure True) fun π => (¬ ·) <$> π.checkKey (id, i, m.listed.2) s) ≤ 2⁻¹ ^ 1400

/-! ## The honest run over the argument -/
/-- The acts of the coordinator over the board, with the proofs of the last round. -/
def opened : (x : Act (scheme₂ Γ realTest (early Γ))) → (Party Γ.ρ → Option Evidence) → Prog (Act (scheme₃ Γ (early Γ))) Act.Ans (x.Ans × (Party Γ.ρ → Option Evidence))
  | .oracle (.inl x), m => (·, m) <$> call (Q := Act (scheme₃ Γ (early Γ))) (.oracle (.inl x))
  | .oracle (.inr z), m => (·, m) <$> call (Q := Act (scheme₃ Γ (early Γ))) (.oracle (.inr (.inl z)))
  | .net (.inl x), m => (·, m) <$> call (Q := Act (scheme₃ Γ (early Γ))) (.net (.inl x))
  | .net (.inr _), m => pure ((), m)
  | .round x, m => (fun y => (fun i => (y i).map (·.1), fun i => (y i).bind (·.2))) <$> call (Q := Act (scheme₃ Γ (early Γ))) (.round (x.map id (·, m)))
/-- The coordinator and the honest network. -/
def Job.lead₃ (last : Party Γ.ρ) (pub : Public × Pair) : Prog (Act (scheme₃ Γ (early Γ))) Act.Ans (Option Sig) :=
  Prod.fst <$> (J.lead₂ (τ := realTest) (step := step₂ false) pub last).run.serve opened fun _ => none
def Job.network₃ (last : Party Γ.ρ) : Adversary (scheme₃ Γ (early Γ)) (Option Sig) := carrying J.S (J.lead₃ last)
/-- Whatever answers the rounds and the calls of the resource, the verifier accepts each signature that `K` returns. -/
def Accepted {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (K : Public × Pair → Prog (Act 𝒮) Act.Ans (Option Sig)) : Prop :=
  ∀ g pub (σ : Type) (reply : (x : Act 𝒮) → σ → PMF (x.Ans × σ)) s, (∀ y s, reply (.oracle y) s = pure (g y, s)) →
    ∀ r ∈ (lawWith reply (K pub) s).support, ∀ x ∈ r.1, fixed g (𝒮.verify pub pub.1.pk J.M x) = pure True
/-- **The coordinator is correct for all replies**, so no party can make it return a false signature. -/
def AnyReplies : Prop := ∀ (Γ : Setting) (J : Job Γ) last, Accepted J (J.lead₃ last)
/-- **The honest run is the plain experiment with real trials**, up to `2⁻¹⁰⁰⁰` for each member and block. -/
def Runs₃ : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) last R, Γ.OnLines → Γ.Sound R → Tamed Γ.R → J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → last ∉ C →
  statDist ((world₃ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ (early Γ) Qa Qs).play C (J.network₃ last)))
    ((world Γ).env.law (J.plain fun _ => realTest)) ≤ #J.S * (J.B.blocks + 1) * 2⁻¹ ^ 1000
/-- **The protocol signs**, with the printed rotation, each sound dealer and all rules, under each good key. -/
def Signs₃ : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) last R, Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → last ∉ C →
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
  0 < (model₃ Γ (early Γ) Qa Qs).adv (world₃ Γ).env C (returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (J.network₃ last)

/-! ## Under an installed file -/
/-- The acts of this coordinator under the steering name `sn`. -/
def underName (sn : Sn) : (x : Act (scheme₃ Γ (early Γ))) → Prog (Act (scheme₇ (argued Γ (early Γ)))) Act.Ans x.Ans
  | .oracle z => call (Q := Act (scheme₇ (argued Γ (early Γ)))) (.oracle (.inl z))
  | .net x => call (Q := Act (scheme₇ (argued Γ (early Γ)))) (.net x)
  | .round x => (fun y i => (y i).bind fun | .inner o => some o | _ => none) <$> call (Q := Act (scheme₇ (argued Γ (early Γ))))
      (.round (x.map id fun | (.list id S B, _) => .request id S B.blocks sn | y => .other y))
/-- The members install the file of the job at its row under a kept pass. Then they make a pool under the name that they return, and sign. -/
def installing (kept : Dig) (last : Party Γ.ρ) : Adversary (scheme₇ (argued Γ (early Γ))) (Option Sig) := carrying J.S fun pub => do
  let y ← call (Q := Act (scheme₇ (argued Γ (early Γ)))) (.round (.inr (.install J.B.row J.B.file (some kept))))
  let some (.installed (some sn)) := y last | pure none
  (Job.lead₃ { J with B := { J.B with name := sn.2 } } last pub).via (underName sn)
/-- **A dealt key signs under a name**, with a positive chance, on each listed row and under each string of the right length with a kept pass. -/
def SignsNamed : Prop := ∀ (Γ : Setting) Qa Qs C kept (J : Job Γ) last R, Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 → J.Fits Qa Qs → 0 < J.B.blocks →
  last ∈ J.S → last ∉ C → let P := argued Γ (early Γ)
  0 < (model₇ P Qa Qs).adv (.random (laws₇ P)) C (returns J.M fun ok _ => ok) (installing J kept last)

/-! ## Controls -/
/-- **A mask of a bit must be a bit.** If the law on one mask is dropped, a matrix that meets all laws can be changed at this place alone to meet the others for any score. -/
def FreeMask : Prop := ∀ L ∈ lines, ∀ (t : Spoken) w, (∀ l, eval w (Law.form L t l) = 0) → ∀ o, ∃ u, ∀ l ≠ .bit 182,
  eval (update w (spot 785) u) (Law.form L { t with shown.o := o } l) = 0
/-- **A block may open one leaf.** Two opened leaves of a block show the difference of their values, since they lie under one mask. -/
def TwoLeavesShow : Prop := ∀ (Γ : Setting) (g : (z : Ora₃ Γ) → z.Ans) b K (y : Sheet), ∀ p ∈ (fixed g (commitBlock b K y)).support, ∀ k < K, ∀ k' < K,
  ∀ x ∈ y.leaf (b.2.2 * K + k), ∀ x' ∈ y.leaf (b.2.2 * K + k'), (p.leaf k).1 - (p.leaf k').1 = x.entries - x'.entries

end Glaze.Game.Joined

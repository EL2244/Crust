import Refine.PingoHelped.Statement.Steps
import Refine.Pingo.Statement.Rules
/-! # A block serves once, and Reveal fixes the role -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family}

/-- The five steps of a block, with what the caller gives them. -/
def Signer.steps (K : Signer Γ) (O : Outside) (u : Bytes) (approves : Bool) (own : Option Bytes) :
    List (Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) :=
  [fun y tr _ b => K.commit O y tr b u, fun y tr _ b => K.reveal y tr b approves own, fun y _ _ b => K.score O y b u,
    fun y tr _ b => K.prove O y tr b, fun y tr r b => K.answer O y tr r b]

/-- Each of the five steps (Reveal in either role, past the test of an approval), on a ready pool, changes the named block alone. Step
number i replies only on a block of rank at most i and leaves it at a rank above i, and a refusal on a block uses it up, as Answer does.
So no rank falls, and each step replies at most once on a block. -/
def Once : Prop := ∀ (Γ : Family) (K : Signer Γ) O u a own x tr m request r s, let b := number (request.take 2)
  (∀ i : ℕ, ∀ f ∈ (K.steps O u a own)[i]?, blocking f request (.ready x tr m) = some (r, s) →
    s = .ready x tr m ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
    ∃ y, s = .ready { x with blocks := x.blocks.set b y } tr m ∧ if r.isOk then (x.blocks[b]!).rank ≤ i ∧ i < y.rank else y = .used) ∧
  (blocking (fun y tr r b => K.answer O y tr r b) request (.ready x tr m) = some (r, s) → r.isOk →
    s = .ready { x with blocks := x.blocks.set b .used } tr m)

/-- Reveal replies only on a set V that passes (A2) and holds the signer just if it approves. It binds the block to the content of V, the
cm and the sum of the request, and mu, which is the own one at an approver and the end of the request at a helper. An idle signer sends
its gates, and an active one, whose cm is listed, sends sd, as a keeper under a cover for each party that it waits for. Commit replies only on
a rooted block of an active signer, Score only on a bound one and Prove only on a scored one, the last two keep the content, and Answer
replies only on a block in the state that Reveal leaves at an idle block or that Prove leaves. -/
def Roles : Prop := ∀ (Γ : Family) (K : Signer Γ) O x tr m b y request z,
  (∀ a own, (K.reveal x tr b a own y request).run = some (.ok z) →
    let V := number (request.take 8); let cms := (request.drop 8).take (64 * Γ.row.active); let s := (request.drop 8).drop (64 * Γ.row.active)
    let Mu (n : ℕ) (mu : Bytes) := if a then own = some mu else mu = s.drop n
    K.Admits V ∧ V.testBit (K.party K.j) = a ∧ ((∃ mu, let ct := content tr b mu V cms (s.take 64); Mu 64 mu ∧ y = .idle ∧
        z.1 = (((List.finRange _).filter fun a => Keeps a).flatMap fun a => K.gate (K.seat b a) ct K.j (K.seat b a), .approved ct)) ∨
      ∃ mu leaves tries sd cm, ∃ o ∈ K.slot b, let padded := s.take (K.size * 1920); let ct := content tr b mu V cms (sumName x.pid b padded)
        Mu (K.size * 1920) mu ∧ y = .committed leaves tries sd cm ∧ (cms.drop (64 * o)).take 64 = cm ∧
        z.1 = (((List.finRange _).filter fun i => Keeps o ∧ K.Waits b V i).foldl
          (fun sd i => covered ct i.val (K.party K.j) (K.opener ct mu i) sd) sd, .bound leaves tries ct mu cms padded))) ∧
  (∀ u, (K.commit O x tr b u y request).run = some (.ok z) → (K.slot b).isSome ∧
    ∃ seed leaves tries sd, y = .rooted seed leaves ∧ z.1.2 = .committed leaves tries sd (commitment (input x.pid [b, K.party K.j]) sd)) ∧
  (∀ u, (K.score O x b u y request).run = some (.ok z) →
    ∃ leaves tries ct mu cms padded picks sent, y = .bound leaves tries ct mu cms padded ∧ z.1.2 = .scored leaves tries ct picks sent) ∧
  ((K.prove O x tr b y request).run = some (.ok z) →
    ∃ leaves tries picks sent p, y = .scored leaves tries p.ct picks sent ∧ z.1.2 = .proved p) ∧
  ((K.answer O x tr m b y request).run = some (.ok z) → (∃ ct, y = .approved ct) ∨ ∃ p, y = .proved p)

end Refine.PingoHelped

import Refine.PingoHelped.Statement.DealtSteps
/-! # A block on dealt masks serves once, and Reveal fixes the role -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)

def Block.rank : Block → ℕ
  | .rooted .. => 0 | .committed .. => 1 | .bound .. => 2 | .scored .. => 3 | .proved .. => 4 | .used => 5
/-- The five steps of a block, with what the caller gives them. -/
def Signer.steps (S : Signer) (O : Outside) (u : Bytes) (approves : Bool) (own : Option Bytes) :
    List (Pool → Bytes → Bytes → K × L → ℕ → Block → P (Bytes × Block)) :=
  [fun y tr _ _ b => S.commit O y tr b u, fun y _ l _ b => S.reveal y l b approves own, fun y _ _ _ b => S.score O y b u,
    fun y tr _ _ b => S.prove O y tr b u, fun y tr _ v b => S.answer O y tr v b]

/-- Each of the five steps (Reveal in either role, past the test of an approval), on a ready pool, changes the named block alone, and
Answer also wipes its masks and twins if it replies. Step number i replies only on a block of rank i and leaves it at rank i + 1, and a refusal on a
block uses it up. ahead changes no block, close uses one up, a step of the pool ends a ready pool, and an ended pool stays ended. So no rank falls, and each step
replies at most once on a block. -/
def Once : Prop := ∀ (S : Signer) O u a own x tr l v request,
  (∀ r s, let b := number (request.take 2); ∀ i : ℕ, ∀ f ∈ (S.steps O u a own)[i]?, S.blocking f request (.ready x tr l v) = some (r, s) →
    s = .ready x tr l v ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
    ∃ y, let x' := { x with blocks := x.blocks.set b y }
      s = .ready (if r.isOk ∧ i = 4 then S.forget x' b else x') tr l v ∧ if r.isOk then (x.blocks[b]!).rank = i ∧ y.rank = i + 1 else y = .used) ∧
  (∀ b, ∀ y ∈ S.ahead O b (.ready x tr l v), ∃ w, y.2 = .ready { x with ahead := w } tr l v) ∧
  (∀ b, S.close b (.ready x tr l v) = .ready (if b < x.blocks.length then S.forget { x with blocks := x.blocks.set b .used } b else x) tr l v) ∧
  (∀ w, ∀ f ∈ [S.start O, S.coins O u, S.roots O u w, S.toss O, S.link O u, S.ready O], ∀ s ∈ [Stage.ready x tr l v, .ended],
    Signer.pooling f request s = some (.error .Refused, .ended)) ∧
  (∀ f, S.blocking f request .ended = some (.error .Refused, .ended)) ∧ ∀ b, S.ahead O b .ended = some (.error .Refused, .ended) ∧ S.close b .ended = .ended

/-- Reveal replies only on a set V that passes (A2) and holds the signer just if it approves, and on a committed block whose cm is listed
at the own place. It sends sd and binds the block to the content of V, the cm and the padded sum of the request, and mu, which is the own
one at an approver and the end of the request at a helper. Score and Prove keep the content. -/
def Roles : Prop := ∀ (S : Signer) O x tr l b y request z,
  (∀ a own, (S.reveal x l b a own y request).run = some (.ok z) →
    let V := number (request.take 8); let cms := (request.drop 8).take (64 * 25); let s := (request.drop 8).drop (64 * 25)
    let padded := s.take S.cellsLength
    S.Admits V ∧ V.testBit S.j = a ∧ ∃ mu e tries sd cm, (if a then own = some mu else mu = s.drop S.cellsLength) ∧ y = .committed e tries sd cm ∧
      (cms.drop (64 * S.j)).take 64 = cm ∧ z.1 = (sd, .bound e tries (content l b mu V cms (sumName x.pid b padded)) mu cms padded)) ∧
  (∀ u, (S.score O x b u y request).run = some (.ok z) →
    ∃ e tries ct mu cms padded picks sent, y = .bound e tries ct mu cms padded ∧ z.1.2 = .scored e tries ct picks sent) ∧
  ∀ u, (S.prove O x tr b u y request).run = some (.ok z) → ∃ e tries picks sent q, y = .scored e tries q.ct picks sent ∧ z.1.2 = .proved q

end Refine.PingoHelped.Dealt

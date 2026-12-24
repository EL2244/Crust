import Selection.Spec.HiddenKinds
import Selection.Spec.Mqom.Ideal
/-! # Roots from one seed (`simulators:mqom` (c)) -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params}

/-- `Pre` of the specified signer (Algorithms 3, 13 and 21). -/
def preSeeded (pk : PK P) (w : Vector K 2) : Prog (O P) (scheme P).Presig := do
  let seed ← block
  let salt ← block
  preFrom pk w salt (← tabulate P.tau fun e => dm (nodeKey P salt e P.ell) seed)

def preOf (seeded : Bool) : PK P → Vector K 2 → Prog (O P) (scheme P).Presig := if seeded then preSeeded else pre

/-- The owner's roots come from one seed if `seeded`. -/
abbrev withOwner (P : Params) (seeded : Bool) : Scheme := { scheme P with preOwner := preOf seeded }

/-- The budget is for `D` on a list of `qp` sessions; see `InAdvanceCalls`. -/
def IdealBoundKinds : Prop := ∀ P (H : Hashes P) (ν qp q : Nat) (D : (scheme P).Asker Bool),
  Budget ((scheme P).inAdvance D) qp q →
  let q' := q + genCalls P
  let qE := q' + qp * nodeCalls P
  let adv := icm fun E => (scheme P).advAsk ((cipherIn H).fns E) preOf sim qp D
  let bound := advPgow H (reduction ν qp ((scheme P).inAdvance D)) + ν * (qE + q') / 2 ^ 128 +
    choose qp (ν + 1) / 2 ^ (112 * ν) + qp ^ 2 * (P.tau * (P.ell + 5)) / 2 ^ 240
  adv ≤ bound ∧ -adv ≤ bound

def OwnerSigner : Prop := ∀ P,
  (withOwner P true).preOwner = preSeeded ∧ (withOwner P true).pre = pre ∧ withOwner P false = scheme P

/-- Signatures of the specified signer verify. -/
def CorrectSeeded : Prop := ∀ P F μ, let S := scheme P
  S.probWith F (do
    let (pk, w) ← S.others S.gen
    let p ← S.others (preSeeded pk w)
    let (_, ch) ← S.challenge p.1 p.2.1 μ
    pure (ch.isNone || (← S.check pk μ (← S.fin p μ)))) = 1

end Selection.Mqom

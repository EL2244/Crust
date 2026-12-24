import Gyre.Async.Witness.Control.OutLeak

namespace Gyre.Async

namespace Leak

open Gyre.Async.Wit Gyre.Async.Fallback

def replayed : List (St → List Ac) :=
  upToOne ++ (kingPhases (fun _ => late) (.pre 0) 0).take 4 ++ fallAll ++
    (deciding (fun _ => late) (.deal 2) fun σ => .deal late 2 (stmtsAt σ late 1 [1, 2, 3] ++ [(4, fourSays σ 1)])) ++
    sendAll

def fourPt (σ : St) (i : ℕ) (H : Header ℕ Z) (v : Val) : Z :=
  (σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, i', _, _, _, .deal H' key item⟩ =>
      if y.x.1 = 3 ∧ s = late ∧ i' = i ∧ H' = H then some (ctx.ptFrom late i H 4 key item v) else none
    | _ => none).getD 0

def secondU (σ : St) : Z :=
  ((seen σ 13 1).map fun pay => match pay with
    | .proof _ pf => pf.ts.getD 1 0
    | _ => 0).getD 0

def keyFromProof (σ : St) (D : Stmts ℕ Z) : Z :=
  let own := ctx.wires Faults.none late (onDeals [D]) (fourPt σ)
  let ν := 3 * (51 * (seenHead σ 22 3 - seenHead σ 13 3)) - 2 * own (.a 1 3 0)
  let x := 76 * (seenHead σ 12 1 - (seenHead σ 22 1 - ν))
  3 * seenHead σ 12 1 - 3 * seenHead σ 12 2 + seenHead σ 12 3 + 34 * (4 * (secondU σ - x) - own (.a 1 1 1))

def readsReplay (σ : St) (p : Z → Z → Bool) : Bool :=
  ([12, 13, 22].all fun ty => [1, 2, 3].all fun a => (seen σ ty a).isSome) &&
    onDeal σ fun D => p (keyFromProof σ D) (trueVal D 0)

theorem replay_run : playK ctx (Faults.only .stmtAnyDealing) replayed State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 1 4) σ && readsReplay σ fun a b => decide (a = b))) = true := by
  decide +kernel

theorem keyHidden_needs_number : ctx.Fails (Faults.only .stmtAnyDealing) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree replay_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

end Leak

end Gyre.Async

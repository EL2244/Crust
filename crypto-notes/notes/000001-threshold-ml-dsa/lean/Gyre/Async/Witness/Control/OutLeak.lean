import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Leak

open Gyre.Async.Wit Gyre.Async.Fallback

def acked : List (St → List Ac) :=
  joinLate ++ (dealingNo 1 fun _ => late).take 1 ++
  [fun σ => each fun a => fromFour a (.stmt (fourSays σ 1)) :: goodsOf σ late 1 a [1, 2, 3] ++
      [.loc a (.deal (.state late 1))],
    fun _ => each fun a => [.loc a (.deal (.state late 1))]] ++
  deciding (fun _ => late) (.deal 1) (fun σ => .deal late 1 (stmtsAt σ late 1 [1, 2, 3])) ++
  kingPhases (fun _ => late) (.pre 0) 0 ++ giving (fun _ => late) 4

def givePub (D : Stmts ℕ Z) : Pub ℕ Z :=
  ⟨[D], [], none, [(.pre 0, padded late.f
    (ctx.stepVals Faults.none late ⟨[D], [], none, []⟩ (.pre 0) (ctx.truePt late 0)))]⟩

def trueShare (D : Stmts ℕ Z) (j : ℕ) : Share Z := ctx.giveVals Faults.none late (givePub D) j (ctx.truePt late 0)

def trueVal (D : Stmts ℕ Z) (k : ℕ) : Z :=
  if k < late.chunks' then ctx.newVal late (ctx.shapeOn Faults.none late (givePub D)) (givePub D).vals
    (ctx.wires Faults.none late (givePub D) (ctx.truePt late 0)) k else 0

def keyFrom (sh : ℕ → Share Z) : Z := 3 * ((sh 1).headD 0).1 - 3 * ((sh 2).headD 0).1 + ((sh 3).headD 0).1

def onDeal (σ : St) (p : Stmts ℕ Z → Bool) : Bool :=
  σ.procs.any fun x => hasB x fun y => match y with
    | .held (.deal s b D) => decide (s = late ∧ b = 1) &&
        decide (ctx.needsOn Faults.none late D [] [] (.pre 0) = some (0, [])) &&
        decide (ctx.needsOn Faults.none late D [] (givePub D).vals .give = some (0, [.pre 0])) &&
        ctx.hasStep Faults.none late (givePub D) .give && ctx.runsOn Faults.none late (givePub D) .give && p D
    | _ => false

theorem not_of_shares {σ : St} (hJ : σ.Joined late) (h : ∀ j ∈ [1, 2, 3], ctx.Knows Faults.none σ (.share late j)) :
    ¬ ctx.SharesTotal Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ :=
  ⟨fun hT => absurd (hT late _ hJ (by decide) (by decide) h) (by decide),
    fun hK => (hK late rfl hJ).1 (.valOfShares hJ (by decide) (by decide) (by decide) h)⟩

end Leak

end Gyre.Async

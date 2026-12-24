import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def reshare4 (σ : St) : Sd := reshareTo committee2 σ

def heldByFour (σ : St) (i : ℕ) (_H : Header ℕ Z) (v : Val) : Z :=
  if i = 4 then ctx.dealPt (reshare4 σ) 4 [] [1] (keys 3) (shareFour 0 σ) v 4 else
    (σ.net.findSome? fun y => match y.x.2 with
      | .frame ⟨s, src, _, _, _, .deal H key item⟩ =>
        if y.x.1 = 3 ∧ src = i ∧ s.hd.kind = .reshare then some (ctx.ptFrom s i H 4 key item v) else none
      | _ => none).getD 0

def fourOn (σ : St) (D : Counted ℕ Z) (js : List ℕ) (k : ℕ) : Z :=
  ctx.wire Faults.none (reshare4 σ) [] [js.filterMap fun i => (D.lookup i).map (i, ·)] (heldByFour σ) (.key k)

def bentByFour (σ : St) (pub : Pub ℕ Z) (i : ℕ) (H : Header ℕ Z) : Val → Z
  | .share k =>
    let D := Ctx.counted Faults.none (reshare4 σ) 1 pub.deal
    fourOn σ D [1, 2, 3] k + 3 * 51 * (fourOn σ D [2, 4, 1] k - fourOn σ D [1, 2, 3] k)
  | v => heldByFour σ i H v

def publicOf (σ : St) (st : Step) : Pub ℕ Z :=
  ((σ.procs[0]?).bind fun x => ctx.gate Faults.none x (reshare4 σ) st 1).getD ⟨[], [], none, []⟩

def testOrder : ℕ → List ℕ
  | 0 => [2, 3, 4]
  | 1 => [4, 1, 3]
  | _ => [1, 2, 4]

def orderGives : List (St → List Ac) :=
  keygenDeal ++ keygenKing ++ keygenRest ++
  [fun σ => (each fun a => [.approve a (.committee committee2),
      .approve a (.task .reshare 6 (some (blank σ)) committee1 committee2)]) ++
      reading (.opn (reshare4 σ)) ++ each fun a => [.loc a (.join (reshare4 σ))],
    fun σ => each fun a => [dealBy (reshare4 σ) 1 a, sentBy (reshare4 σ) 4 a (.deal (reshareHd ctx committee2 0 σ)
      (Ctx.keyOf (keys 3) (a + 1)) (ctx.mkItem (reshare4 σ) 4 [] [1] (keys 3) (shareFour 0 σ) (a + 1)))],
    fun σ => each fun a => testBy σ (reshare4 σ) 1 a (testOrder a)] ++
  (deciding reshare4 (.deal 1) fun σ => .deal (reshare4 σ) 1 (lastOf σ (reshare4 σ) 1 [1, 2, 3] ++
    [(4, saidBy (reshare4 σ) 1 4 1 (([0, 1, 2].map fun a => some ⟨hdOf σ (reshare4 σ) 1 a, true, false⟩) ++
      [some ⟨reshareHd ctx committee2 0 σ, true, false⟩]))])) ++
  [fun σ => each fun a => ([1, 2, 3].map fun j => .loc a (.out (.give (reshare4 σ) j))) ++
    [.inject a 3 (.give (reshare4 σ) (a + 1) (ctx.giveVals Faults.none (reshare4 σ) (publicOf σ .give) (a + 1)
      (bentByFour σ (publicOf σ .give))))]]

def bentOpening (st : Step) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.toKings (reshare4 σ) st), sentBy (reshare4 σ) 4 a (.toKing st (kingVec 1
      (ctx.stepVals Faults.none (reshare4 σ) (publicOf σ st) st (bentByFour σ (publicOf σ st))) (a + 1)))],
    fun σ => each fun a => [ar a (.king (reshare4 σ) st [1, 2, 4] (colsCount σ a (reshare4 σ) st))],
    fun σ => each fun a => [ar a (.opened (reshare4 σ) st [1, 2, 3] (colsAt σ a (reshare4 σ) st))]]

def orderPhases : List (St → List Ac) :=
  orderGives ++ [fun σ => each fun a => [.loc a (.out (.decode (reshare4 σ) [1, 2, 4])), .loc a (.out (.ack (reshare4 σ)))]] ++
  deciding reshare4 .fix (fun σ => .fix (reshare4 σ) (acksOf σ (reshare4 σ))) ++
  bentOpening .coms ++ bentOpening .rho ++ bentOpening .pub ++ showing reshare4 committee1

end BoxD

end Gyre.Async

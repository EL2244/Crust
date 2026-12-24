import Gyre.Async.Witness.Control.BoxD
import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def endOn (s : Sd) (p : Val → ℕ → Z) (k x : ℕ) : Z := (ctxCom.forms s 4 [] [1] [] [] k).ev fun v => p v x

def placePt (s : Sd) (sh : Share Z) (v : Val) (x : ℕ) : Z :=
  ctxCom.dealPt s 4 [] [1] (keys 3) sh v x +
    if v = .share 0 then 34 * endOn s (ctxCom.dealPt s 4 [] [1] (keys 3) sh) 2 4 * (1 - (x : Z)) else 0

def placeItem (s : Sd) (sh : Share Z) (l : ℕ) : List Z :=
  (ctxCom.itemVals s 4 [] [1] l).map fun v => placePt s sh v l - ctxCom.stream s 1 4 l (Ctx.keyOf (keys 3) l) (.point v)

def placeHd (s : Sd) (sh : Share Z) : Header ℕ Z :=
  hdOn ctxCom s 4 [1] (keys 3) (placeItem s sh) (placePt s sh) []
    ((List.range 3).map fun k => [0, 1].map fun x => endOn s (placePt s sh) k x)

def placeOf (σ : St) : Header ℕ Z := placeHd (reshareTo committee2 σ) (shareFour 0 σ)

def placeSent : List (St → List Ac) :=
  keygenDeal ++ keygenKing ++ keygenRest ++
  [fun σ => (each fun a => [.approve a (.committee committee2),
      .approve a (.task .reshare 6 (some (blank σ)) committee1 committee2)]) ++
      reading (.opn (reshareTo committee2 σ)) ++ each fun a => [.loc a (.join (reshareTo committee2 σ))],
    fun σ => each fun a => [dealBy (reshareTo committee2 σ) 1 a, sentBy (reshareTo committee2 σ) 4 a (.deal (placeOf σ)
      (Ctx.keyOf (keys 3) (a + 1)) (placeItem (reshareTo committee2 σ) (shareFour 0 σ) (a + 1)))]]

def placePhases : List (St → List Ac) :=
  placeSent ++ [fun σ => each fun a => testBy σ (reshareTo committee2 σ) 1 a ([1, 2, 4].erase (a + 1))] ++
  (deciding (reshareTo committee2) (.deal 1) fun σ => .deal (reshareTo committee2 σ) 1 (lastOf σ (reshareTo committee2 σ) 1 [1, 2, 3] ++
    [(4, saidBy (reshareTo committee2 σ) 1 4 1 [some ⟨hdOf σ (reshareTo committee2 σ) 1 0, true, false⟩,
      some ⟨hdOf σ (reshareTo committee2 σ) 1 1, true, false⟩, none, some ⟨placeOf σ, true, false⟩])])) ++
  giving (reshareTo committee2) 3 ++
  deciding (reshareTo committee2) .fix (fun σ => .fix (reshareTo committee2 σ) (acksOf σ (reshareTo committee2 σ))) ++
  opening (reshareTo committee2) .coms ++ opening (reshareTo committee2) .rho ++ opening (reshareTo committee2) .pub ++
  showing (reshareTo committee2) committee1

theorem outputsTrue_needs_place : ctxCom.Fails (Faults.only .dealerAtPosition) (ctxCom.OutputsTrue Faults.none) :=
  fails_of_run goodCom (preFree_of rfl) (ps := placePhases) (t := wrongKeyB ctxCom) (by rw [playK_steps]; decide +kernel)
    (not_outputsTrue rfl)

end BoxD

end Gyre.Async

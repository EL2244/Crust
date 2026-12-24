import Gyre.Async.Witness.Control.BoxD
import Gyre.Async.Witness.Control.BoxDKeygen

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def reshareFour : Sd := ⟨⟨0, .reshare, committee2, 6, 1, [some 3, some 4, some 5, some 9]⟩, blankOut.chain⟩

def falsePt (s : Sd) (v : Val) (x : ℕ) : Z :=
  ctxD.dealPt s 4 [] [1] (keys 3) [] v x + if v = .opn 0 then 2 - 2 * (x : Z) else 0

def falseItem (s : Sd) (l : ℕ) : List Z :=
  (ctxD.itemVals s 4 [] [1] l).map fun v => falsePt s v l - ctxD.stream s 1 4 l (Ctx.keyOf (keys 3) l) (.point v)

def falseWith (s : Sd) (ends : List (List Z)) : Header ℕ Z :=
  hdOn ctxD s 4 [1] (keys 3) (falseItem s) (falsePt s) [falsePt s (.a 0) 0 - falsePt s (.mask 0) 0] ends

def falseHd (s : Sd) : Header ℕ Z :=
  falseWith s ((List.range 3).map fun k => [0, 1].map fun x => (testForms s [] k).ev fun v => falsePt s v x)

def productPhases (H : Header ℕ Z) : List (St → List Ac) := lift 3 (
  rejoining reshareFour blankOut committee1 [.committee committee1, .committee committee2, .task .reshare 6 (some blankOut) committee1 committee2] ++
  [fun _ => each fun a => [dealBy reshareFour 1 a, .inject a 3 (.frame ⟨reshareFour, 4, 9, a + 1, a + 3,
      .deal H (Ctx.keyOf (keys 3) (a + 1)) (falseItem reshareFour (a + 1))⟩)],
    fun σ => each fun a => testBy σ reshareFour 1 a ([1, 2, 3, 4].erase (a + 1)),
    fun σ => reading (.deal reshareFour 1 (lastOf σ reshareFour 1 [1, 2, 3] ++ [(4, saidBy reshareFour 1 4 1
      (([0, 1, 2].map fun a => some ⟨hdOf σ reshareFour 1 a, true, false⟩) ++ [some ⟨H, true, false⟩]))])) ++
      [.loc 0 (.echo reshareFour (.deal 1))]])

def notBinaryB (H : Header ℕ Z) (τ : St) : Bool :=
  let pt (a : ℕ) : Option Z := ((τ.procs[3 + a]?).bind (·.ptsOn reshareFour 4 H)).bind
    (·[(ctxD.layout reshareFour []).idxOf (.opn 0)]?)
  (pt 0).any fun y => (pt 1).any fun z => decide ((2 * y - z) * (2 * y - z - 1) ≠ 0)

theorem oneFamily_needs_product : ctxD.Fails (Faults.only .goodAnyProduct) (ctxD.OneFamily Faults.none) :=
  fails_of_stage (ps := productPhases (falseHd reshareFour))
    (t := fun τ => offPtsB ctxD reshareFour 4 (falseHd reshareFour) 2 { τ with procs := τ.procs.drop 3 } &&
      notBinaryB (falseHd reshareFour) τ)
    (goodFrom 3) (preFrom 3) keygenStageD (by decide +kernel) fun σ τ h3 h _ =>
      not_oneFamily_in (Bool.and_eq_true_iff.1 h).1 fun x hx => List.mem_append_right _ (by rw [h3]; exact hx)

end BoxD

end Gyre.Async

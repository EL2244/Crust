import Frm.AdWMix
namespace Frm.Ad.W
open Skel Skel.Dist Comp Classical
open Frm.Run
variable {Pt Pb L X O A C : Type}

section
variable (sum : L → Bool) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (b : BSt Pt Pb L X O) (s : S.σ)
noncomputable def mAd : Step (BSt Pt Pb L X O × S.σ) (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) := ((mbox sum B).on S).adv
theorem mAd_log (G) : (mAd sum B S (b, s) (.inl .log)).E G = G (.inl (.log (b.log.map fun x => (x.1, x.2.1))), (b, s)) :=
  (on_l (mbox sum B) S _ _ _ _).trans (E_ret _ _ _ _)
theorem mAd_look (r G) : (mAd sum B S (b, s) (.inl (.look r))).E G =
    G (.inl (.val (if Shown sum B.cor b.log r then some (r.fn (b.c.val B.x0)) else none)), (b, s)) :=
  (on_l (mbox sum B) S _ _ _ _).trans (E_ret _ _ _ _)
theorem mAd_allow (i r G) : (mAd sum B S (b, s) (.inl (.allow i r))).E G = if b.Asked i r ∧ All B.cor b.log r then
    G (.inl (.bit true), ({ b with allowed := (i, r) :: b.allowed }, s)) else G (.inl (.bit false), (b, s)) := by
  refine (on_l (mbox sum B) S _ _ _ _).trans ?_
  simp only [mbox, vbox]; split <;> exact E_ret _ _ _ _
theorem mAd_src (a G) : (mAd sum B S (b, s) (.inr a)).E G = (S.adv s a).E fun r => G (.inr r.1, (b, r.2)) := E_map _ _ _
end

/-- Look at the value of each request in the list. -/
def looks : List (Pt × Req Pt L X O) → Prog (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) (List (Pt × Req Pt L X O × O))
  | [] => .ret []
  | x :: l => .ask (.inl (.look x.2)) fun a => match a with
    | .inl (.val (some v)) => (looks l).map ((x.1, x.2, v) :: ·)
    | _ => Prog.fail

end Frm.Ad.W

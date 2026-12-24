import Frm.AdDef
namespace Frm.Ad
open Comp Classical
variable {Pt Pb L X O A C : Type}

inductive VN (Pt L X O : Type) | log | allow (i : Pt) (r : Req Pt L X O) | look (r : Req Pt L X O)
inductive VD (Pt L X O : Type) | log (l : List (Pt × Req Pt L X O)) | bit (b : Bool) | val (o : Option O)
/-- All honest parties of the set have asked, and there is one. -/
def All (cor : Pt → Bool) (l : List (Pt × Req Pt L X O × O)) (r : Req Pt L X O) : Prop :=
  (∀ j ∈ r.W, cor j = false → ∃ v, (j, r, v) ∈ l) ∧ ∃ j ∈ r.W, cor j = false
/-- The honest interface is that of box (the resource F_open). The log reveals who asked for what, and no value. -/
noncomputable def vbox (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (VN Pt L X O) (VD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O
  t0 := ⟨fun _ => none, [], []⟩
  hon := (box B).hon
  net s q := match q with
    | .log => .ret (.log (s.log.map fun x => (x.1, x.2.1)), s)
    | .allow i r => if s.Asked i r ∧ All B.cor s.log r then .ret (.bit true, { s with allowed := (i, r) :: s.allowed })
        else .ret (.bit false, s)
    | .look r => .ret (.val (if All B.cor s.log r then some (r.fn (s.c.val B.x0)) else none), s)
/-- **Verified sums with adaptive corruptions.** An adaptive corruption reveals nothing. -/
noncomputable def vboxA (fit : List Pt → Prop) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) :
    Res (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) ((VN Pt L X O ⊕ A) ⊕ Unit) ((VD Pt L X O ⊕ C) ⊕ List Pt) :=
  Fam.dyn ⟨BSt Pt Pb L X O × S.σ, ((vbox (par B [])).on S).init, fun c => ((vbox (par B c)).on S).hon,
    fun c => ((vbox (par B c)).on S).adv⟩ fit

end Frm.Ad

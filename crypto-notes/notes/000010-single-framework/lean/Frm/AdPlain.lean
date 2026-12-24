import Frm.AdEng
import Frm.AdDef
namespace Frm.Ad.Eng
open Skel Comp Classical Lean.Grind
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The public data read so far, the shares, the tagged opening shares, and the values that each party has accepted. -/
structure PZ (Pt Pb L X O : Type) where
  c : Cache Pb X := fun _ => none
  sh : Hid Pt X
  tags : List (Ent Pt L X O) := []
  got : Got Pt L X O := fun _ => []
/-- The sharing of x with the sharing u of 0. For Shamir's scheme, ell [] is 1. -/
def Sch.deal (S : Sch K Pt X O) (x : Nat → X) (u : Hid Pt X) : Hid Pt X := fun g i => u g i + S.ell [] i ⋆ S.cut x g
noncomputable def plainH (B : BoxPar Pt X O) (f : List Pt) (z : PZ Pt Pb L X O) : BH Pt L X O → SP Pt Pb X (BB Pb O × PZ Pt Pb L X O)
  | .info i g => (read1 z.c i g).map fun x => (.pub x.1, { z with c := x.2 })
  | .opn i r => if mem f i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (readAll i r.G z.c).map fun x =>
      (.bit x.1, { z with c := x.2, tags := if x.1 then (i, r, r.fn (z.sh · i)) :: z.tags else z.tags })
    else .ret (.bit false, z)
  | .get i r => .ret (.val (look (z.got i) r), z)
noncomputable def plainP (S : Sch K Pt X O) (B : BoxPar Pt X O) (f : List Pt) :
    Proto (BH Pt L X O) (BB Pb O) (EN Pt L X O) (ED Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := PZ Pt Pb L X O
  t0 := { sh := fun _ _ => 0 }
  hon := plainH B f
  net z q := .ret ((ans S f z.sh z.tags z.got q).1, { z with got := (ans S f z.sh z.tags z.got q).2 })
/-- **The MPC layer on an ordinary dealer.** The dealer shares all values at the start and does not know who will be corrupted. -/
noncomputable def plain (S : Sch K Pt X O) (B : BoxPar Pt X O) (D : Dist (Hid Pt X)) (R : Src Pt Pb X A C) (val : R.σ → Nat → X) :
    Res (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) :=
  Fam.dyn ⟨PZ Pt Pb L X O × R.σ, D.bind fun u => R.init.map fun s => ({ sh := S.deal (val s) u }, s),
    fun f => ((plainP S B f).on R).hon, fun f => ((plainP S B f).on R).adv⟩ S.fit

end Frm.Ad.Eng

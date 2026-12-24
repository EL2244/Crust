import Frm.GatInst
namespace Frm.Sum
open Skel Lean.Grind
variable {K X : Type} [Field K]
def ext {n : Nat} (a : Fin n → K) : Nat → K := fun t => if h : t < n then a ⟨t, h⟩ else 0
theorem ext_cov {N n : Nat} (u : Covers K N n) (g : Nat) : ext (fun t : Fin n => covAt u g t) = covAt u g := funext fun t => by
  unfold ext; split
  · rfl
  · next h => unfold covAt; rw [dif_neg fun z => h z.2]
/-- **Masks in a finite module**: n elements of the field for each record. -/
noncomputable def finCover {N n : Nat} {D : Dist (Covers K N n)} (hD : Flat K D) (d : Dist K) : Cover K (Covers K N n) (Fin n → K) D d where
  cov u g t := covAt u g t
  mul a e := dot (ext a) e
  m0 := fun _ => 0
  zero a := dot_zero _
  fit := (fieldCover hD d).fit
  sh := (fieldCover hD d).sh
  pres := (fieldCover hD d).pres
  own g e δ u f ne := by rw [ext_cov, ext_cov]; exact (fieldCover hD d).own g e δ u f ne
  keep g e δ u g' ne := funext fun t => congrFun ((fieldCover hD d).keep g e δ u g' ne) t
theorem finCover_bilinear [Mod K X] {N n : Nat} {D : Dist (Covers K N n)} (hD : Flat K D) (d : Dist K) :
    Bilinear (X := X) (finCover hD d) :=
  ⟨fun e a b r => by
    have : ext ((Mod.toAdd (K := K)).add a (Mod.smul r b)) = fun t => ext a t + r * ext b t := funext fun t => by
      unfold ext; split
      · rfl
      · grind
    show dot (ext ((Mod.toAdd (K := K)).add a (Mod.smul r b))) e = _
    rw [this]; exact dot_left r e _ _, fun l a E E' r => dot_right r E E' l _⟩
end Frm.Sum

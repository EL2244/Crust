import Frm.InvMain
import Frm.PreMain
import Frm.PreGameAbs
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

noncomputable def ecdsaTwo : Pre.Two (K × K) (Pub Pt G G) G In K HX HY where
  gen := (unif (nz u)).map fun x => (x, 0)
  pub k := .key (k.1 •• g)
  pre k := (unif (nz u)).map fun r => (r •• g, (r⁻¹, r⁻¹ * k.1))
  fin _ R st m := .ask (pt m) fun h => .ret (hs h * st.1 + conv R * st.2)
def ecdsaP : Prg Pt (Pub Pt G G) In Nat (K × K) K HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [.key _, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key _, .slot _ R], [] => .ask (pt m) fun h => .ret (some fun v => hs h * (v (a + 1)).1 + conv R * (v (a + 1)).2)
    | _, _ => .ret none
  o0 := 0
def simS (_ : Nat) (_ : List (Pub Pt G G)) (_ : In) (s : K) : Prog HX HY (List K) := .ret [s]
theorem ecdsaP_shape : Pre.Shape (ecdsaP (Pt := Pt) conv pt hs) 1 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    match vs, h with
    | _ :: _, _ => simp only [ecdsaP]
  reads a p m vs := by
    simp only [ecdsaP]
    split
    · intro _ φ h v v' e; cases h; show _ + _ = _ + _; rw [e (a + 1) (by simp)]
    · intro φ h; cases h
theorem ecdsaP_sim (uY : List HY) : Pre.FinSim (ecdsaP (Pt := Pt) conv pt hs) (ecdsaTwo u g conv pt hs) .slot 1 uY simS 0 :=
  fun k z a W m τ _ _ G _ => by
  simp only [Std.trace, ecdsaP, Std.hbind, ecdsaTwo, HP.prog, Std.two, simS, Prog.bind, List.nil_append, Rat.add_zero]
  exact Rat.le_refl
theorem ecdsa_pre (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal (ecdsaP conv pt hs) P (0, 0) uY (Pre.preSrc (ecdsaTwo u g conv pt hs) .slot n))
      (Pre.simPre (ecdsaP conv pt hs) P .slot n simS) (Pre.preRes (ecdsaTwo u g conv pt hs) P uY) :=
  (Pre.pre_realizes P (0, 0) n hY Rat.le_refl (ecdsaP_shape conv pt hs) (ecdsaP_sim u g conv pt hs uY)).mono
    (le_of_eq' (Rat.mul_zero _))
end Frm.Inv

import Model.PP.Phi
import Model.PE.Late
namespace E2E.PP
open Lean.Grind MM Fields Classical E2E.PE
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (R : Par) (t : RunSt)
def aE (ω : Om) (j : Id) (n : Nat) : Int := R.dither (R.viewAt ω t j) n
def ditherB (bk : Bx → Fin (2 ^ 128)) (j : Id) (n : Nat) : Int := aE R t (fun _ => 0, fun _ => 0, bk) j n
def roundQ (n : Nat) (x : FP) (e : Int) : Fq := ((roundL (n % 2816) x.val e : Int) : Fq)
end

theorem castQ_eq {a b : Int} (h : a % 8380417 = b % 8380417) : (a : Fq) = (b : Fq) := (Sig.ZP.intCast_eq_iff a b).2 h
theorem valP_cast (a : Int) : (((a : FP).val : Nat) : Int) = a % 16291530649 := Sig.ZP.val_intCast a
theorem cast_val (x : FP) : (((x.val : Nat) : Int) : FP) = x := by
  have h := valP_cast ((x.val : Nat) : Int)
  have l : x.val < 16291530649 := Zp.val_lt x
  exact Zp.ext (by omega)

/-- The rounded shares of f + 1 rounders sum to the lifted value. -/
theorem carry_sum (f : Nat) (X : Nat → FP) (e : Nat → Int) (Xt : Nat → Int) (d : Dt) (m : Nat)
    (hX : ((Xt m : Int) : FP) = Sig.sumTo (f + 1) X) (he : ∀ i, i < f + 1 → (d m).1 i = e i) (hu : ∀ i, i < f → (d m).2 i = (X i).val) :
    ((lifted f Xt d m : Int) : Fq) = Sig.sumTo (f + 1) fun i => ((roundL m (X i).val (e i) : Int) : Fq) := by
  have a : ((Xt m - Sig.sumTo f fun h => ((d m).2 h : Int) : Int) : FP) = X f := by
    have s : Sig.sumTo f (fun i => ((((d m).2 i : Nat) : Int) : FP)) = Sig.sumTo f X :=
      Sig.sumTo_congr fun i hi => by rw [hu i hi]; exact cast_val _
    rw [Ring.intCast_sub, hX, Sig.intCast_sumTo, s, Sig.sumTo_succ]
    grind
  have b : (Xt m - Sig.sumTo f fun h => ((d m).2 h : Int)) % 16291530649 = ((X f).val : Nat) := by rw [← valP_cast, a]
  rw [← Sig.intCast_sumTo]
  apply castQ_eq
  unfold lifted
  rw [b, he f (by omega), Sig.sumTo_succ, Int.emod_emod, Int.add_comm,
    Sig.sumTo_congr (g := fun i => roundL m (X i).val (e i)) fun i hi => by rw [hu i hi, he i (by omega)]]

theorem setL_secB {R : Par} (ω : Om) (w : Ix → FP) (t : RunSt) (cs : List Common) (a : Sec) :
    secB R (setL ω w) t cs a = secB R ω t cs a := by
  funext φ; unfold secB; rw [(setL_kn ω w t cs a).1, (setL_kn ω w t cs a).2]

end E2E.PP

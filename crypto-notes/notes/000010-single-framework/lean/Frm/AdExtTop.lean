import Frm.AdExtAlg
import Frm.AdPlainOil
namespace Frm.Ad.Ext
open Skel Comp Lean.Grind Arith Frm.Key Frm.Ad.Eng
section
variable {K F I Pt Pb In Sl X O HX HY Ky Out : Type} [Field K] [Field F] [DecidableEq F] [FinT I] [Mod K X] [Mod K O] (B : Basis K F I)
  (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {pt inv : Pt → F}
/-- **Sharing over an extension F of K.** For a program with maps that are linear over K, Shamir openings with points in F on an ordinary
dealer keep the EUF-CMA bound of a scheme reduction on the standard source, under up to d adaptive corruptions. -/
theorem ext_cma (hΓ : Maps Γ (Lin K)) {xs bs : List (Over B X)} (h : Setup F pt inv xs bs) {co : List (Over B O → F)}
    (hc : Coords F co fun _ => True) (d m : Nat) (x0 : X) (uY : List HY) {gen pub D mk n} (G : Alg Ky Pb In Out HX HY) {τ ε}
    (h' : Realizes ε (ideal Γ (pol ok []) x0 uY (Std.stdSrc gen pub D mk n)) τ (G.res (pol ok []) Γ.once uY))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    let E := B.lift X O
    forgeA ok Γ.once vf (onShares (E.prg Γ) ok pt inv xs d m (fun _ => True) (E.ι x0) uY (E.src (stdEarly gen pub D mk n))
        fun s g => E.ι (stdVal s g)) T ≤
      cma G vf uY (Ev.toCma (((E.sim _ _).comp τ).absorb (reduce (E.prg Γ) ok pt inv xs bs co d m (fun _ => True) (E.ι x0) _ _ T))) + ε := by
  intro E
  have r := (lift_realizes E Γ (pol ok []) x0 uY _ (lin_extends B hΓ)).trans (ideal_of_le (stdEarly_le gen pub D mk n) h')
  rw [Rat.zero_add] at r
  exact Rat.le_trans (plain_still (E.prg Γ) ok d m _ h hc uY (E.fixed (stdEarly_fixed gen pub D mk n)) vf T)
    (Ev.realizes_cma _ _ vf G uY r _)
end

variable {K F I Key Pk Sa Vn U V J Pt In : Type} [Field K] [Field F] [DecidableEq F] [FinT I] [Mod K U] [Mod K V] [FinT Vn] [FinT U]
  [FinT J] [Mod K Sa] [Mod K Key] (B : Basis K F I) {pt inv : Pt → F}
/-- **Signing with an oil space (UOV, MAYO) with shares over an extension field**, for more parties than K has elements. -/
theorem oil_ext {S : Oil K Key Pk Sa Vn U V J} (hS : S.Ok) {col} (hI : S.Inv col) {xs bs : List (Over B (MX Sa (J → V) V Key))}
    (h : Setup F pt inv xs bs) {co : List (Over B (Sa × V) → F)} (hc : Coords F co fun _ => True) (d m n : Nat) (ok : List Pt → Prop)
    {uY : List (J → K)} (hY : uY ≠ []) (A) :
    let E := B.lift (MX Sa (J → V) V Key) (Sa × V)
    let Γ := E.prg ((S.mayo col).prog K (Pt := Pt) (In := In))
    forgeA ok true S.vf (onShares Γ ok pt inv xs d m (fun _ => True) (E.ι (Mod.toZero K).zero) uY
        (E.src (stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n)) fun s g => E.ι (stdVal s g)) A ≤
      cma (S.alg Pt In) S.vf uY (Ev.toCma (((E.sim _ _).comp (Std.simStd ((S.mayo col).prog K) (pol ok []) Sum.inr some n (Mayo.sim K))).absorb
        (reduce Γ ok pt inv xs bs co d m (fun _ => True) (E.ι (Mod.toZero K).zero) _ _ A))) :=
  Rat.le_trans (ext_cma B _ ok ((S.mayo col).prog_lin K (Oil.mayo_ok hS col)) h hc d m _ uY _ (Oil.oil_realizes hS hI _ n hY) S.vf A)
    (le_of_eq' (Rat.add_zero _))
end Frm.Ad.Ext

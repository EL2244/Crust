import Frm.AdPlainSch
import Frm.UovOil
namespace Frm.Ad.Eng
open Lean.Grind Arith Frm.Key
variable {K Key Pk Sa Vn U V J Pt In : Type} [Field K] [DecidableEq K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa]
  [Mod K Key] {pt inv : Pt → K}
/-- **Signing with an oil space (UOV, MAYO) on an ordinary dealer, under up to d adaptive corruptions**: forgery is bounded by EUF-CMA of
the signer. -/
theorem oil_plain {S : Oil K Key Pk Sa Vn U V J} (hS : S.Ok) {col} (hI : S.Inv col) {xs bs : List (MX Sa (J → V) V Key)}
    (h : Setup K pt inv xs bs) (d m n : Nat) {co : List (Sa × V → K)} (hc : Coords K co fun _ => True) (ok : List Pt → Prop)
    {uY : List (J → K)} (hY : uY ≠ []) (A) :
    forgeA ok true S.vf (onShares ((S.mayo col).prog K (In := In)) ok pt inv xs d m (fun _ => True) (Mod.toZero K).zero uY
        (stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n) stdVal) A ≤
      cma (S.alg Pt In) S.vf uY (Ev.toCma ((Std.simStd ((S.mayo col).prog K) (pol ok []) Sum.inr some n (Mayo.sim K)).absorb
        (reduce ((S.mayo col).prog K) ok pt inv xs bs co d m (fun _ => True) (Mod.toZero K).zero _ _ A))) :=
  Rat.add_zero (cma ..) ▸ plain_cma _ ok d m _ h hc uY _ (Oil.oil_realizes hS hI _ n hY) S.vf A
end Frm.Ad.Eng

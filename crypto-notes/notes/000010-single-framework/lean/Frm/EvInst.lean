import Frm.EvLin
import Frm.LssAlg
namespace Frm.Ev
open Skel Comp Classical Frm.Std Lean.Grind
open Frm.Mod (smul)
variable {Pt Nm In Pr K G Gt HX HY : Type} [CommRing K] [Mod K G]

theorem smul_lin (h : G) (a b r : K) : smul (a + r * b) h = smul a h + smul r (smul b h) :=
  (Mod.add_smul a (r * b) h).trans (congrArg (smul a h + ·) (Mod.mul_smul r b h))

/-- BLS and the PRF of Naor, Pinkas and Reingold: the key is x · g in G and the
output is x · H(m) in G₁. -/
def bls {G₁ : Type} [Mod K G₁] (gen : Dist K) (g : G) (enc : G → In → HX) : Lev K G In G₁ G₁ HX G₁ where
  gen := gen
  pub x := smul x g
  pre p m := .ask (enc p m) fun h => .ret (some fun x => smul x h)
  out _ _ v := v
  back _ _ v := v
  back_out _ _ _ := rfl
/-- The verifier of BLS for a pairing e. -/
noncomputable def blsVf (g : G) (enc : G → In → HX) (e : G → G → Gt) (p : G) (m : In) : Option G → Prog HX G Bool
  | some σ => .ask (enc p m) fun h => .ret (decide (e σ g = e h p))
  | none => .ret false

theorem sub_sub (c v : G) : c + smul (-1 : K) (c + smul (-1 : K) v) = v := by
  rw [Mod.smul_add, ← Mod.mul_smul, show (-1 : K) * -1 = 1 by grind, Mod.one_smul, ← Mod.add_assoc (K := K), Lss.add_neg,
    Mod.zero_add (K := K)]
/-- ElGamal decryption of (c₁, c₂) with a public test of validity, which may call H (as in TDH2): the output is c₂ − x · c₁.
An oblivious PRF is the case with no test and the opened value as output. -/
def elgamal (gen : Dist K) (g : G) (valid : G → G × G × Pr → HP HX HY Bool) : Lev K G (G × G × Pr) G G HX HY where
  gen := gen
  pub x := smul x g
  pre p c := hbind (valid p c) fun b => .ret (if b then some fun x => smul x c.1 else none)
  out _ c v := c.2.1 + smul (-1 : K) v
  back _ c y := c.2.1 + smul (-1 : K) y
  back_out _ c v := sub_sub c.2.1 v
/-- **The ideal execution is the decryption oracle on approved ciphertexts.** -/
theorem elgamal_realizes (gen : Dist K) (g : G) (valid : G → G × G × Pr → HP HX HY Bool) (once : Bool) (P : Pol Pt)
    (mk : List Pt → G) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal ((elgamal gen g valid).prg (Nm := Nm) once 0) P 0 uY (stdSrc gen (elgamal gen g valid).pub (fun _ => .pure 0) mk 0))
      (simStd ((elgamal gen g valid).prg once 0) P mk (fun _ => none) 0 (elgamal gen g valid).sim)
      ((elgamal gen g valid).alg.res P once uY) := (elgamal gen g valid).realizes once 0 P 0 _ mk hY
theorem elgamal_correct (g μ : G) (x r : K) : μ + smul r (smul x g) + smul (-1 : K) (smul x (smul r g)) = μ := by
  rw [← Mod.mul_smul x r, show x * r = r * x by grind, Mod.mul_smul, Mod.add_assoc (K := K), Lss.add_neg, Lss.madd_zero (K := K)]

end Frm.Ev

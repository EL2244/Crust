import Frm.EvJoin
namespace Frm
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)

/-- The probability that the output of the algorithm on m under key k passes the verifier, from the table τ of the oracle. -/
noncomputable def Alg.pass {X Pb In Out HX HY : Type} (F : Alg X Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool)
    (uY : List HY) (k : X) (m : In) (τ : Table HX HY) : Rat :=
  (((F.eval k m).bind (vf (F.pub k) m)).run (lazy uY) τ).Pr (·.1)

/-- A non-degenerate bilinear map between K-modules, written additively. -/
structure Pairing (K G₁ G₂ Gt : Type) [CommRing K] [Mod K G₁] [Mod K G₂] [Mod K Gt] where
  e : G₁ → G₂ → Gt
  left : ∀ a a' (r : K) b, e (a + smul r a') b = e a b + smul r (e a' b)
  right : ∀ a b b' (r : K), e a (b + smul r b') = e a b + smul r (e a b')
  nondeg : ∀ a b, e a b = 0 → a = 0 ∨ b = 0

namespace Pairing
variable {K G₁ G₂ Gt : Type} [CommRing K] [Mod K G₁] [Mod K G₂] [Mod K Gt] (E : Pairing K G₁ G₂ Gt)
theorem zero_left (b : G₂) : E.e 0 b = 0 := by
  have := E.left 0 0 1 b
  simp only [Mod.one_smul, Mod.zero_add (K := K)] at this
  exact Lss.add_cancel (K := K) (this.symm.trans (Mod.zero_add (K := K) _).symm)
theorem zero_right (a : G₁) : E.e a 0 = 0 := by
  have := E.right a 0 0 1
  simp only [Mod.one_smul, Mod.zero_add (K := K)] at this
  exact Lss.add_cancel (K := K) (this.symm.trans (Mod.zero_add (K := K) _).symm)
theorem move (a : G₁) (b : G₂) (r : K) : E.e a (smul r b) = E.e (smul r a) b := by
  have h := E.left 0 a r b
  have h' := E.right a 0 b r
  rw [Mod.zero_add (K := K), E.zero_left] at h
  rw [Mod.zero_add (K := K), E.zero_right] at h'
  rw [h, h']
theorem inj {b : G₂} (hb : b ≠ 0) {a a' : G₁} (h : E.e a b = E.e a' b) : a = a' := by
  have z : a + smul (-1 : K) a' = 0 := (E.nondeg _ b (by rw [E.left, h, Lss.add_neg])).resolve_right hb
  exact Lss.add_cancel (K := K) (z.trans (Lss.add_neg a').symm)
end Pairing

namespace Ev
open Frm.Std
variable {Pt Nm In Pr K G G₁ G₂ Gt HX HY A C : Type} [CommRing K] [Mod K G] [Mod K G₁] [Mod K G₂] [Mod K Gt]

theorem E_again {uY : List HY} (τ : Table HX HY) (x : HX) (F : HY → HY × Table HX HY → Rat) :
    (lazy uY τ x).E (fun r => (lazy uY r.2 x).E (F r.1)) = (lazy uY τ x).E fun r => F r.1 r :=
  E_congr_supp fun r hr => E_lazy_some (Run.lazy_ext hr).1 _

variable (E : Pairing K G₁ G₂ Gt) (gen : Dist K) (g₂ : G₂) (enc : G₂ → In → HX)
/-- The verifier of BLS: e(σ, g₂) = e(H(m), pk). -/
noncomputable def blsVf₂ (p : G₂) (m : In) : Option G₁ → Prog HX G₁ Bool
  | some σ => .ask (enc p m) fun h => .ret (decide (E.e σ g₂ = E.e h p))
  | none => .ret false
/-- **The signer's output passes the verifier.** -/
theorem bls_correct {uY : List G₁} (hY : uY ≠ []) (x : K) (m : In) (τ) :
    (bls gen g₂ enc).alg.pass (blsVf₂ E g₂ enc) uY x m τ = 1 := by
  simp only [Alg.pass, Pr, Lev.alg, bls, HP.prog, Prog.map, Prog.bind, Option.map, blsVf₂, E_ask, E_ret]
  rw [E_again τ _ fun h r => ind (decide (E.e (smul x h) g₂ = E.e r.1 (smul x g₂)))]
  exact (E_congr _ fun r => by rw [E.move]; simp).trans (lazy_mass hY τ _)
/-- **BLS on any MPC layer**: a forgery is a forgery against BLS, up to the error of the layer. -/
theorem bls_engine (once : Bool) (P : Pol Pt) (mk : List Pt → G₂) {uY : List G₁} (hY : uY ≠ []) (B : BoxPar Pt K G₁)
    (hc : B.cor = P.cor) (hB : B.Reads) {δ : Rat} {R : Res (BH Pt (Lab (Nm × List Pt) In) K G₁) (BB G₂ G₁) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (stdSrc gen (bls (G₁ := G₁) gen g₂ enc).pub (fun _ => .pure 0) mk 0))) (T) :
    forge P once (blsVf₂ E g₂ enc) (scheme ((bls gen g₂ enc).prg once 0) P uY R) T ≤
      cma (bls gen g₂ enc).alg (blsVf₂ E g₂ enc) uY (toCma (((((σ.left HX G₁).right _ _).comp
        (simRun ((bls gen g₂ enc).prg once 0) P B _ _)).comp
          (simStd ((bls gen g₂ enc).prg once 0) P mk (fun _ => none) 0 (bls gen g₂ enc).sim)).absorb T)) + δ := by
  have := engine_cma (F := (bls gen g₂ enc).alg) P B hc hB 0 hY Rat.le_refl ((bls gen g₂ enc).shape once 0)
    ((bls gen g₂ enc).outSim once 0 _ mk uY) hR (blsVf₂ E g₂ enc) T
  rwa [Rat.mul_zero, Rat.add_zero] at this

/-- ElGamal encryption of μ under pk with the coin r. -/
def encrypt (g pk μ : G) (r : K) : G × G := (smul r g, μ + smul r pk)
/-- **The algorithm decrypts**: on an encryption of μ it runs the test of validity and answers μ if the test passes. -/
theorem elgamal_decrypts (g : G) (valid : G → G × G × Pr → HP HX HY Bool) (x r : K) (μ : G) (π : Pr) :
    let c := encrypt g (smul x g) μ r
    (elgamal gen g valid).alg.eval x (c.1, c.2, π) =
      (valid (smul x g) (c.1, c.2, π)).prog.map fun b => if b then some μ else none := by
  simp only [Lev.alg, elgamal, prog_hbind, encrypt]
  generalize valid _ _ = p
  induction p with
  | ret b => cases b <;> simp [HP.prog, Prog.bind, Prog.map, elgamal_correct]
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)

end Ev
end Frm

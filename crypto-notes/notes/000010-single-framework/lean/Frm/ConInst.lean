import Frm.ConSplit
import Frm.ConDrop
import Frm.SigDef
namespace Frm.Con
open Skel Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)

variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- **Two nonces and a binding factor.** A slot holds (d, e) and reveals their images. The one reply B lists the images claimed
for all members of W. bind gives the input of H for the factor ρ_j (one for each member in FROST, one for all in MuSig2 and
later variants of FROST), and the message is d + ρ_i e + c λ_i x_i. There is no echo. -/
noncomputable def twoNonce (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) (lam : List Pt → Pt → K) :
    LPrg Pt In (X × X) (Y × Y) (Pt → Y × Y) X X Y HX HY where
  law := (Dist.unif S.uX).bind fun d => (Dist.unif S.uX).map fun e => (d, e)
  img n := (S.φ n.1, S.φ n.2)
  echo _ := false
  step y i W m n x rs := match rs with
    | [B] => if B i = (S.φ n.1, S.φ n.2) then
        let rec sum : List Pt → Y → K → HP HX HY (Option X)
          | [], R, ρ => .ask (S.enc y R m) fun h => .ret (some (n.1 + smul ρ n.2 + smul (S.chal h * lam W i) x))
          | j :: l, R, ρ => .ask (bind y W m B j) fun h =>
              sum l (R + ((B j).1 + smul (S.chal h) (B j).2)) (if j = i then S.chal h else ρ)
        sum W 0 0
      else .ret none
    | _ => .ret none
/-- **The single-key game on which two-nonce signing rests**: one key x, sessions that reveal two images and answer one list of
images with d + ρ e + c λ x. -/
noncomputable def twoNonceGame (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) (lam : List Pt → Pt → K) (μ : Pt → K)
    (P : Pol Pt) (uY : List HY) := execC (twoNonce S bind lam) P (linSplit S.gen S.φ μ) uY

end Frm.Con

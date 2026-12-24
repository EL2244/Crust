import Frm.PubSeed
import Frm.KeyStd
import Frm.KeyRelSeed
namespace Frm.Key
open Skel Skel.Prog Comp Lean.Grind Frm.Sig Frm.Pub
variable {K X Y In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] {δ pr : Rat} (S : Sigma K X Y In HX HY)

def Code.inr : Code K X (Y × X) := ⟨fun x => (0, x), (·.2), fun _ _ r => Prod.ext (zero_lin r) rfl, fun _ => rfl⟩
/-- **Resharing, input-free openings and a seed together**: the bound of published_seeded. -/
theorem reshare_seeded (F : S.Fit pr) (n : Nat) (P : Pol Pt) {M : Dist X} (hM : Flip K M) (p : Sig.Pub Pt Y) (nw : Pt → Bool)
    (Q : List Pt → Prop) (hQ : ∀ W, Q W → ∃ j ∈ W, P.cor j = false) {uY : List HY} (hY : uY ≠ []) {R} {σ : Simu A C _ _}
    (h : Realizes δ R σ ((box (linBox K P.cor Q)).on ((masked M p).on (Pub.hidden S n)))) (T) {q a : Nat}
    (bH : Budget tH T q) (bA : Budget tA T a) :
    forge P true S.vf (scheme (seeded S) P uY (withNonces S (linBox K P.cor Q) (withResh (Code.inr (K := K)) P.cor nw Q R))) T ≤
      ko S uY (toKo S P uY n (((((simNonces S n (linBox K P.cor Q) ((((σ.left _ _).right _ _).comp (simResh (Code.inr (K := K)) M P.cor nw Q _ _)).comp
        ((simStdMoved _ nw).right _ _))).left HX HY).right _ _).comp (simRun (seeded S) P (linBox K P.cor Q) _ _)).absorb T)) +
        (a * (q + 1 + a) : Nat) * pr + δ :=
  published_seeded S n P (linBox K P.cor Q) rfl (lin_reads _ _) rfl hY F (reshare_std Code.inr hM p P.cor nw Q hQ h) T bH bA
/-- **Input-free openings, a seed and derived keys together**, for the ordinary verifier under the derived key. -/
theorem published_tweaked {Tw : Type} {τ : Tw → X} (F : S.Fit pr) (hτ : ∀ w w', S.φ (τ w) = S.φ (τ w') → w = w')
    (hy : ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y') (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
    (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0) {R} {σ : Simu A C _ _}
    (h : Realizes δ R σ ((box B).on (Pub.hidden (S.tweaked τ) n))) (T) {q a : Nat} (bH : Budget tH T q) (bA : Budget tA T a) :
    forge P true (S.vfD τ) (scheme (seeded (S.tweaked τ)) P uY (withNonces (S.tweaked τ) B R)) T ≤
      koBy (S.tweaked τ) (S.vfD (Pt := Pt) τ) uY (toKo (S.tweaked τ) P uY n
        (((((simNonces (S.tweaked τ) n B σ).left HX HY).right _ _).comp (simRun (seeded (S.tweaked τ)) P B _ _)).absorb T)) +
        (a * (q + 1 + a) : Nat) * pr + δ :=
  tweaked_engine F hτ hy P n hY B hc hB h0 (nonces_of (S.tweaked τ) n B hB h0 F.ne h) T bH bA

end Frm.Key

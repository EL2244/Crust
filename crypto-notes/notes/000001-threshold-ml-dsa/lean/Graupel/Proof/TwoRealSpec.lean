import Graupel.Proof.RealSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Instance
import Shared.Circuit.Base1Graupel
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Two.Actual
open Classical Finset Function Common Mldsa.LawG.VG Graupel.Proof.Actual
open Graupel (chance)
open Graupel.Proof.Sign (Premises Positive Output Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up (Keys)
open Graupel (Within)
open Graupel.Proof.Two.Up (Setup start)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up.Held (added)
open Graupel (RQ)

def Premised : Prop := ∀ C K (Z : Band K) dS L, Ready C Z dS L → Premises C (engine Z dS) L

def Fits : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) t n bad, t ≤ n → n ≤ 128 → #bad < t → (setup H t n bad).Fits
def keys (E : Engine) : PMF (Keys E) := lazy (Top.dist E) (start E) fun _ => none
def Sizes : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) t n bad (R : Rosters (setup H t n bad)), R.zero = zeroRow →
  chance (keys (engine Z dS)) (fun κ => ¬ R.Short κ κ.table) ≤ .ofReal (2 ^ (-1248 : ℝ))
def Switched : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) t n bad (κ : Keys (engine Z dS)), let S := setup H t n bad
  (∀ i, |κ.x' i| ≤ 1) → (∀ r, ∑ i, (engine Z dS).locks (Up.Held.error κ κ.table) r i ^ 2 ≤ 42200 ^ 2) →
  ∀ k ct, Within (S.coef (S.phase κ (S.switch κ.table k ct) - S.inRows (κ.k.D k) * S.phase κ ct)) 0 (2 ^ (-110.09 : ℝ))

section
variable {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {H : Host (engine Z dS)} {t n : ℕ} {bad : Finset Party}
structure Promises (H : Host (engine Z dS)) (κ : Keys (engine Z dS)) : Prop where
  cert : ∀ α k, H.passes (H.eval κ.table α) → let r := scaledNonce (nonce ((engine Z dS).generate (seedOf κ.x) α) k)
    Within (readNonce k fun g => let c := H.xs (H.eval κ.table α) g; c.1 + c.2 * ringElement κ.x') (Fin.append r.1 r.2 · / q)
      (2 ^ (-121.5 : ℝ))
  const : ∀ α k c, H.passes (H.eval κ.table α) → GoodChallenge c →
    let v := rejectionTest ((engine Z dS).generate (seedOf κ.x) α) k c κ.k.s κ.k.γ
    let l := H.ctL κ.table (H.eval κ.table α) k c; let b := H.ctB κ.table (H.eval κ.table α) k
    HoldsConstant (l.1 + l.2 * ringElement κ.x') (v.1.val / P4) (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-118.55 : ℝ)) ∧
    ∀ g, HoldsConstant ((b g).1 + (b g).2 * ringElement κ.x') ((if v.2 g then 0 else 1) / P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ))
def Host.at (H : Host (engine Z dS)) (j : Party) : Host (engine Z dS) := { H with ctL := H.ownL j, ctB := H.ownB j }
def Products (H : Host (engine Z dS)) (κ : Keys (engine Z dS)) : Prop := let S := setup H 0 0 ∅
  ∀ α k c l' j m, H.passes (H.eval κ.table α) → GoodChallenge c → let b := H.eval κ.table α
    let ct := if m = 4 then H.ownB j κ.table b k (rangeOf l') else S.ctD (H.ownL j κ.table b k c) l'
    Within (S.coef (S.phase κ (H.mul j κ.table m ct) - S.phase κ (S.switch κ.table m ct))) 0 (2 ^ (-107 : ℝ))
def KeptAll (R : Rosters (setup H t n bad)) (e : ℝ) : Prop := 0 ≤ e ∧ chance (keys (engine Z dS)) (fun κ => ¬ ∀ d,
  d = 0 ∨ R.spare d → R.Short κ (added κ.table d) →
    (∀ j, Promises (H.at j) { κ with table := added κ.table d }) ∧ Products H { κ with table := added κ.table d }) ≤ .ofReal e
end
def Junked : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) t n bad, let S := setup H t n bad
  (∀ J, S.Junk (junk J)) ∧ ∀ κ ct r cap B, 0 ≤ B → (∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) →
    HoldsConstant (S.phase κ ct) r cap B → S.Const κ ct r cap (B / 16)
def Caps : Prop := 2 ^ (-120.5 : ℝ) + 7 * 2 ^ (-104.3 : ℝ) + 2 ^ (-142 : ℝ) + 1 / realQ ≤ 2 ^ (-101.49 : ℝ) - 1 / realQ ∧
  (24 * 2 ^ (-123 : ℝ) : ℝ) ≤ 2 ^ (-118.4 : ℝ)
def Narrowed : Prop := ∀ K (Z : Band K) dS (H : Host (engine Z dS)) t n bad e (R : Rosters (setup H t n bad)),
  (∀ d, R.spare d → d.2.1 = 0) → KeptAll R e → R.Rare (e + 2 ^ (-194 : ℝ))

def Handed : Prop := ∀ C K (Z : Band K) dS L (H : Host (engine Z dS)) t n bad (R : Rosters (setup H t n bad)) e a,
  Ready C Z dS L → (∀ r, R.t r ≤ R.n r ∧ R.n r ≤ R.most ∧ #(R.bad r) < R.t r) → R.most ≤ 128 → 1 < a → a ≤ 4096 →
  (∀ d, R.spare d → d.2.1 = 0) → KeptAll R e → Up.Held.Ranges C R (e + 2 ^ (-194 : ℝ)) a

end Graupel.Proof.Two.Actual

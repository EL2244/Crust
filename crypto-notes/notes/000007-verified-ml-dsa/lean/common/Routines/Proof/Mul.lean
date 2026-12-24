import Routines.Proof.Ntt
/-! Lemmas for the contracts of the products. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
/-- One more row of 256 places is filled. -/
theorem fill_row {a a0 b : Vec} {G : Nat → Nat → Nat} {i : Nat} (h : Fill a a0 (fun n => G (n / 256) (n % 256)) (256 * i))
    (hs : 256 * i + 256 ≤ a.size) (hb : Is b (256 * 1) fun n => G i (n % 256)) :
    Fill (splice a (256 * i) b) a0 (fun n => G (n / 256) (n % 256)) (256 * (i + 1)) :=
  h.row hb.1 hs fun j hj => by
    rw [hb.2 j hj, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j % 256 by omega]
theorem coefs_row {a : Vec} {k i : Nat} {p : Nat → Rq} (h : Coefs a k p) (hi : i < k) :
    Coefs (slice a (256 * i) 256) 1 fun _ => p i := (h.slice (m := 1) (by omega)).congr fun j hj => by rw [show j = 0 by omega]; rfl
theorem hats_at {a : Vec} {k : Nat} {p : Nat → Rq} (h : Hats a k p) {i j : Nat} (hi : i < k) (hj : j < 256) :
    rd a (256 * i + j) = Pm.hat (p i) j := by
  rw [h.2 _ (by omega)]
  simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]

end MlDsa.Code

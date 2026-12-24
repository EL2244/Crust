import Model.Sign.SBase
namespace Sig.Pack
open Lean.Grind Sig

/-- ⌊(90112 w + q)/2q⌋, before the reduction modulo 45056. -/
def rd' (w : Int) : Int := (90112 * w + 𝐪) / (2 * 𝐪)

/-- For w ∈ [0, q) put rd(w) = ⌊(90112 w + q)/2q⌋ mod 45056. -/
def rd (w : Int) : Int := rd' w % 45056

theorem rd_range (w : Int) : 0 ≤ rd w ∧ rd w < 45056 := by unfold rd; omega

theorem rd'_close (w : Int) : -4190208 ≤ 45056 * w - 𝐪 * rd' w ∧ 45056 * w - 𝐪 * rd' w ≤ 4190208 := by
  unfold rd'; omega

/-- Pick step 3.1: w_1 = ⌊((p_k + 512) mod 45056)/1024⌋. -/
def high (p : Int) : Int := ((p + 512) % 45056) / 1024

theorem high_range (p : Int) : 0 ≤ high p ∧ high p < 44 := by unfold high; omega

theorem pick_distance (n : Nat) (a : Nat → Int) (p w : Int)
    (hp : p % 45056 = sumTo n (fun i => rd (a i)) % 45056) (hw : w % 𝐪 = sumTo n a % 𝐪) :
    ∃ D0 : Int, D0 % 𝐪 = (w - high p * 190464) % 𝐪 ∧
      1024 * high p - 512 * 𝐪 - n * 4190208 ≤ 45056 * D0 ∧
      45056 * D0 ≤ 1024 * high p + 511 * 𝐪 + n * 4190208 := by
  have h1 : sumTo n (fun i => rd (a i)) % 45056 = sumTo n (fun i => rd' (a i)) % 45056 :=
    sumTo_emod (fun i _ => by unfold rd; omega)
  have h2 := sumTo_abs_le (n := n) (f := fun i => 45056 * a i - 𝐪 * rd' (a i)) (b := 4190208)
    (fun i _ => rd'_close (a i))
  rw [sumTo_sub, sumTo_mul_left, sumTo_mul_left] at h2
  generalize sumTo n (fun i => rd (a i)) = S at *
  generalize sumTo n (fun i => rd' (a i)) = S' at *
  generalize sumTo n a = A at *
  refine ⟨A - 𝐪 * ((S' + 512) / 45056) - high p * 190464, by omega, ?_⟩
  have h3 : high p = ((S' + 512) % 45056) / 1024 := by unfold high; omega
  rw [h3]
  omega

/-- Pick step 2: the term max(0, |a mod± 1024| − 331)². -/
def scoreTerm (a : Int) : Int := (max 0 (((cmod a 1024).natAbs : Int) - 331)) ^ 2

end Sig.Pack

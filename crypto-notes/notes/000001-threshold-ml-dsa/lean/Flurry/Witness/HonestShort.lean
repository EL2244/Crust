import Flurry.Witness.HonestKey
import Flurry.Proof.StrongRead
import ShortLived.Proof.Rounding
import ShortLived.Proof.Ledger
import Common.Tools.Verify
/-! # Short pieces and nonces give a signature -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Strong

theorem size_turned {n : ℕ} (g : ZMod 512) {v : Vec n ℤ} {b : ℕ} (h : size v ≤ b) : size (centred (rot g (modq v))) ≤ b := by
  rw [← Common.modq_rot]; exact (size_centred_modq _).trans ((size_rot g v).trans_le h)
theorem size_shift (g : ZMod 512) : size (centred (rot g (Pi.single 0 1 : Vec 5 Fq))) ≤ 1 := by
  have e : (Pi.single 0 1 : Vec 5 Fq) = modq (Pi.single 0 1) := funext fun i => by
    by_cases h : i = 0 <;> simp [modq, h]
  rw [e]
  exact size_turned g (size_le_iff.2 fun i => by by_cases h : i = 0 <;> simp [h])
theorem joined_two (s0 s1 : Share) (u0 u1 : Fin 3 → Share) (r0 r1 : ZMod 512) :
    let F (i : Fin 3) := rot r0 (padded 2 0 s0 u0 i) + rot r1 (padded 2 1 s1 u1 i) + (rot r0 (u0 i) + rot r1 (u1 i))
    weight {0, 1} (0 : Fin 3) • F 0 + weight {0, 1} (1 : Fin 3) • F 1 = rot r0 s0 + rot r1 s1 := by
  have k (i s u) := ((sum01 _).symm.trans ((rebuilds 3 2 i s u (by decide) two_pos (by decide)).1 {0, 1} (two (by decide)))).symm
  intro F
  conv_rhs => rw [k 0 s0 u0, k 1 s1 u1]
  simp only [F, Common.rot_add, rot_smul, smul_add]
  abel
theorem round_two (g0 g1 : ZMod 512) (w0 w1 : Vec 6 Fq) :
    size (centred (dec (rot g0 (enc 11 w0) + rot g1 (enc 11 w1)) - (rot g0 w0 + rot g1 w1))) ≤ 4092 := by
  have k (b : ℕ) : 2 ^ (b + 1) * size (centred (dec (rot g0 (enc b w0) + rot g1 (enc b w1)) - (rot g0 w0 + rot g1 w1))) ≤
      2 * q + 2 ^ b := by
    have := ShortLived.dec_sum_enc b [rot g0 w0, rot g1 w1]
    rwa [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero, add_zero, ShortLived.enc_rot, ShortLived.enc_rot] at this
  have n (s : ℕ) (h : 2 ^ (11 + 1) * s ≤ 2 * q + 2 ^ 11) : s ≤ 4092 := by simp only [q] at h; omega
  exact n _ (k 11)
theorem passes_short {H : Bytes → Out} {rho : Rho} {A : Mat} {x0 x1 y0 y1 : Pair} {r0 r1 g0 g1 κ : ZMod 512} {msg c' : Bytes}
    {t W : Vec 6 Fq} {z : Share} (hx0 : size x0.1 ≤ 1000 ∧ size x0.2 ≤ 150) (hx1 : size x1.1 ≤ 1000 ∧ size x1.2 ≤ 150)
    (hy0 : size y0.1 ≤ 200000 ∧ size y0.2 ≤ 20000) (hy1 : size y1.1 ≤ 200000 ∧ size y1.2 ≤ 20000)
    (ht : t = rot r0 (image A x0) + rot r1 (image A x1)) (hW : W = dec (rot g0 (enc 11 (image A y0)) + rot g1 (enc 11 (image A y1))))
    (hc : c' = take 48 (H (muBy H ⟨rho, A, high t⟩ msg ++ w1Encode (highBits (W + rot κ (ShortLived.column A))))))
    (hz : z = rot g0 (modq y0.1) + rot g1 (modq y1.1) + scale (sampleInBall (H c')) (rot r0 (modq x0.1) + rot r1 (modq x1.1)) +
      rot κ (Pi.single 0 1)) :
    let u := A.app z - scale (sampleInBall (H c')) (scaleUp (high t))
    okBy H ⟨rho, A, high t⟩ msg ⟨c', z, makeHint (W + rot κ (ShortLived.column A) - u) u⟩ := by
  intro u
  have two' {n : ℕ} (g g' : ZMod 512) {v v' : Vec n ℤ} {b : ℕ} (h : size v ≤ b) (h' : size v' ≤ b) :
      size (centred (rot g (modq v) + rot g' (modq v'))) ≤ b + b := (size_add _ _).trans (add_le_add (size_turned g h) (size_turned g' h'))
  have three {n : ℕ} (a b c : Vec n Fq) : size (centred (a + b + c)) ≤ size (centred a) + size (centred b) + size (centred c) :=
    (size_add _ _).trans (Nat.add_le_add_right (size_add _ _) _)
  have sz : size (centred z) < 524288 - 196 := by
    have a := two' g0 g1 hy0.1 hy1.1
    have b := size_scale_challenge (H c') (two' r0 r1 hx0.1 hx1.1)
    have c := size_shift κ
    have d := three (rot g0 (modq y0.1) + rot g1 (modq y1.1)) (scale (sampleInBall (H c')) (rot r0 (modq x0.1) + rot r1 (modq x1.1)))
      (rot κ (Pi.single 0 1))
    rw [← hz] at d; omega
  have gap : W + rot κ (ShortLived.column A) - u = W - (rot g0 (image A y0) + rot g1 (image A y1)) +
      (rot g0 (modq y0.2) + rot g1 (modq y1.2)) +
      scale (sampleInBall (H c')) (rot r0 (modq x0.2) + rot r1 (modq x1.2) - modq (low t)) := by
    have e3 : A.app (Pi.single 0 1) = ShortLived.column A := app_one A
    have e4 : A.app (rot r0 (modq x0.1) + rot r1 (modq x1.1)) = t - (rot r0 (modq x0.2) + rot r1 (modq x1.2)) := by
      rw [ht]; simp only [app_add, app_rot, Common.image, Common.rot_add]; abel
    simp only [u]
    rw [hz, app_add, app_add, app_scale, e4, app_rot, e3, ← sub_scaleUp_high]
    simp only [app_add, app_rot, Common.image, Common.rot_add, Common.scale_sub]
    abel
  have round : size (centred (W - (rot g0 (image A y0) + rot g1 (image A y1)))) ≤ 4092 := hW ▸ round_two g0 g1 _ _
  have sg : size (centred (W + rot κ (ShortLived.column A) - u)) < 261888 := by
    have a := two' g0 g1 hy0.2 hy1.2
    have b := two' r0 r1 hx0.2 hx1.2
    have c := (size_centred_modq _).trans (size_low_le t)
    have d := size_sub (rot r0 (modq x0.2) + rot r1 (modq x1.2)) (modq (low t))
    have e := size_scale_challenge (H c') (η := 4396) (s := rot r0 (modq x0.2) + rot r1 (modq x1.2) - modq (low t)) (by omega)
    have f := three (W - (rot g0 (image A y0) + rot g1 (image A y1))) (rot g0 (modq y0.2) + rot g1 (modq y1.2))
      (scale (sampleInBall (H c')) (rot r0 (modq x0.2) + rot r1 (modq x1.2) - modq (low t)))
    rw [← gap] at f; omega
  have ew : w1At ⟨rho, A, high t⟩ ⟨c', z, makeHint (W + rot κ (ShortLived.column A) - u) u⟩ (H c') =
      highBits (W + rot κ (ShortLived.column A)) := w1At_of_close (k := ⟨rho, A, high t⟩) (o := H c') sg
  exact ⟨sz, by dsimp only; rw [ew]; exact hc⟩
end Flurry.Wit

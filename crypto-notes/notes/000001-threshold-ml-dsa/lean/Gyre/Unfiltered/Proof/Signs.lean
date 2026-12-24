import Gyre.Unfiltered.Proof.RingLin
import Gyre.Unfiltered.Proof.SignsHint
import Gyre.Unfiltered.Proof.SignsRuns
open Common

noncomputable section
namespace Gyre.Unfiltered.Signs
open Classical Finset

theorem getD_ofFn {n : ℕ} (v : Fin n → Fq) (i : ℕ) : (List.ofFn v).getD i 0 = nth v i := by
  unfold nth
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem norm_of_int {n : ℕ} {v : Fin n → Fq} {B : ℕ} (h : ∀ i, ∃ m : ℤ, -(B : ℤ) ≤ m ∧ m ≤ B ∧ v i = m) :
    infNorm v ≤ B := infNorm_le.2 fun i => let ⟨_, h0, h1, e⟩ := h i; size_le e (by omega)

theorem low_norm (t : Vec 6 Fq) : infNorm (t - fun i => (high (t i) * 2 ^ 13 : Fq)) ≤ 4096 := by
  refine norm_of_int fun i => ?_
  have h0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hh : (high (t i) : ℤ) * 8192 = (t i).val - modpm (t i).val 8192 := by (rewrite [high_fun]; beta_reduce; unfold modpm); split_ifs <;> omega
  refine ⟨modpm (t i).val 8192, by unfold modpm; split_ifs <;> omega, by unfold modpm; split_ifs <;> omega, ?_⟩
  have h2 := congrArg (Int.cast : ℤ → Fq) hh
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [Pi.sub_apply]
  linear_combination -h2

theorem w1_back (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) :
    (((nth (pack 308 5 16 (digits d w + 1 - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) : ZMod 16) + 1 - (d k).val
      = w k := by
  rw [add_sub_cancel_right, pack_digit (v := digits d w) (a := fun k => (w k + (d k).val - 1).val)
    (fun _ => rfl) (fun _ => ZMod.val_lt _) (by norm_num) (by norm_num) (by norm_num), ZMod.natCast_zmod_val]
  ring

theorem lam_back {lam : Vec 5 Fq} (h : ∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ lam i = m) (i : Fin (5 * 256)) :
    (((nth (pack 320 4 32 (lam + const 16)) (i / 4)).val / 32 ^ (i % 4 : ℕ) % 32 : ℕ) : Fq) - 16 = lam i := by
  choose m h0 h1 hm using h
  have e : ∀ i, (lam + const 16 : Vec 5 Fq) i = ((m i + 16).toNat : Fq) := fun i => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := h0 i; omega)]
    simp [const, hm]
  rw [pack_digit (a := fun i => (m i + 16).toNat) e (fun i => by have := h1 i; omega) (by norm_num) (by norm_num)
    (by norm_num), ← e]
  simp [const]

variable {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {r : Ready Fq} {lam' : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {o : Out}

def zOf (psi lam : Vec 5 Fq) : Vec 5 Fq := fun i => ((psi i).val / 8 : ℕ) - 523776 - lam i

theorem z_short {d : Vec 6 Fq} {psi lam : Vec 5 Fq} {psi' : Vec 6 Fq} (ok : accepts d psi psi')
    (hl : ∀ i, ∃ m : ℤ, -16 ≤ m ∧ m ≤ 15 ∧ lam i = m) : infNorm (zOf psi lam) ≤ 523596 := by
  refine norm_of_int fun i => ?_
  obtain ⟨m, h0, h1, hm⟩ := hl i
  obtain ⟨lo, hi⟩ := ok.1 i
  unfold q at hi
  refine ⟨((psi i).val / 8 : ℕ) - 523776 - m, by omega, by omega, ?_⟩
  rw [zOf, hm, Int.cast_sub, Int.cast_sub, Int.cast_natCast]; rfl

theorem z_eq {xi cs lam : Vec 5 Fq} {d psi' : Vec 6 Fq} (hc : infNorm cs ≤ 196) (ok : accepts d (xi + 8 • cs) psi') :
    zOf (xi + 8 • cs) lam = yOf xi + cs - lam := by
  funext i
  obtain ⟨s, h0, h1, hs⟩ := short_int hc i
  have := floor_shift (xi := xi i) (psi := (xi + 8 • cs) i) (s := s) (by simp [hs]) h0 h1 (ok.1 i).1 (ok.1 i).2
  rw [zOf, this]
  simp only [yOf, Pi.add_apply, Pi.sub_apply, hs]
  ring

theorem near_w1 (happ : AppScale) (hs : ScaleShort) (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4)
    (hl' : ∀ k, ∃ m : ℤ, -64 ≤ m ∧ m ≤ 63 ∧ lam' k = m) (hx : r.x = xOf A r.xi (A.app r.lam - lam') u)
    (ok : accepts r.d (r.xi + 8 • scale (sampleInBall o) s1) (r.x - 16 • scale (sampleInBall o) (t - A.app s1)))
    (k : Fin (6 * 256)) : ∃ e : ℤ, -470652 ≤ e ∧ e ≤ 470652 ∧
      (A.app (zOf (r.xi + 8 • scale (sampleInBall o) s1) r.lam) -
        scale (sampleInBall o) fun i => (high (t i) * 2 ^ 13 : Fq)) k = 523776 * ((w1Of r.d r.x u k).val : Fq) + e := by
  obtain ⟨s, s0, s1', hs2⟩ := short_int (hs 6 o _ 4 k2) k
  obtain ⟨g, g0, g1, hg⟩ := short_int (hs 6 o _ 4096 (low_norm t)) k
  obtain ⟨l, l0, l1, hl⟩ := hl' k
  rw [z_eq (hs 5 o s1 4 k1) ok, app_sub, app_add, happ]
  obtain ⟨lo, hi⟩ := ok.2 k
  generalize sampleInBall o = c at *
  have hlift := lift_shift (x := r.x k) (s := s) (by simp [← hs2]) s0 s1' lo hi
  obtain ⟨m, m0, m1, hm⟩ := near_high (u := u k)
    (W := A.app (yOf r.xi) k - A.app r.lam k + lam' k + 253696 - s) (by
      rw [hx, ← hs2]; simp [xOf, const]; ring) lo hi
  have hw : w1Of r.d r.x u k = u k - (lift (r.d k) ((r.x - 16 • scale c (t - A.app s1)) k) : ℤ) := by
    rw [w1Of, hlift, Int.cast_add, Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 from rfl, zero_mul, add_zero]
  refine ⟨m - 253696 - l + g, by omega, by omega, ?_⟩
  rw [hw]
  rw [scale_sub, Pi.sub_apply] at hs2 hg
  simp only [Pi.add_apply, Pi.sub_apply] at hm ⊢
  push_cast
  linear_combination hm - hs2 + hg - hl

end Gyre.Unfiltered.Signs

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Signs

theorem signs : PrepareLaw → KeyLaw → AppScale → ScaleShort → Signs := by
  intro hp hk happ hs H rho A m s1 t r opened prepared e psi psi' lam mu hkey hprep hfin
  obtain ⟨k1, k2⟩ := key_short hk hkey
  obtain ⟨lam', u, hl, hl', hx, he⟩ := prepared_drawn hp hprep
  have hw : (fun k : Fin (6 * 256) => (((nth (pack 308 5 16 (r.e - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) :
      ZMod 16) + 1 - (r.d k).val) = w1Of r.d r.x u := by
    funext k; rw [he]; exact w1_back _ _ k
  have fin := finish_opens hfin
  simp only [hw] at fin
  obtain ⟨he', hpsi, hlam, ok⟩ := fin
  set o := H (take 48 (H (mu ++ w1Encode (w1Of r.d r.x u)))) with ho
  set z := zOf (r.xi + 8 • scale (sampleInBall o) s1) r.lam with hz
  have sig : signature H A t r.d m mu e psi lam = ⟨m, take 48 (H (mu ++ w1Encode (w1Of r.d r.x u))), z, fun k =>
      useHint false ((A.app z - scale (sampleInBall o) fun i => (high (t i) * 2 ^ 13 : Fq)) k) ≠ w1Of r.d r.x u k⟩ := by
    have hz' : (fun i : Fin (5 * 256) => (((psi.getD i 0).val / 8 : ℕ) : Fq) - 523776 -
        (((lam.getD (i / 4) 0).val / 32 ^ (i % 4 : ℕ) % 32 : ℕ) - 16)) = z := by
      funext i; rw [hpsi, hlam, getD_ofFn, getD_ofFn, lam_back hl, nth, dif_pos i.2]; rfl
    unfold signature
    simp only [he', getD_ofFn, hz', ← ho, congrFun hw]
  have back : (fun k => useHint (decide (useHint false ((A.app z - scale (sampleInBall o)
      fun i => (high (t i) * 2 ^ 13 : Fq)) k) ≠ w1Of r.d r.x u k)) ((A.app z - scale (sampleInBall o)
      fun i => (high (t i) * 2 ^ 13 : Fq)) k)) = w1Of r.d r.x u := by
    funext k
    obtain ⟨g, g0, g1, hg⟩ := near_w1 happ hs (norm_of_int k1) (norm_of_int k2) hl' hx ok k
    exact useHint_back hg (by omega) (by omega) decide_eq_true_iff
  have short : infNorm z < 524288 - 196 := (z_short ok hl).trans_lt (by norm_num)
  rw [sig]
  simp only [verify, recompute, pure_def, ret_bind, ← ho, back, short, true_and]
  exact congrArg Coin.Prog.ret (decide_eq_true rfl)

end Gyre.Unfiltered

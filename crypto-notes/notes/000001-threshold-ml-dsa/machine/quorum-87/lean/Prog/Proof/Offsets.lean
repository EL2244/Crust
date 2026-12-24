import Prog.Proof.Mul
import Prog.Code.Pick
/-! The tables of Pick. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem ext_lt (p : Rq) (m : Nat) : ext p m < 16384 := by
  have := Sig.Pack.rd_range (coef (Sig.NP.mono (512 - (m : Int)) * p) 0)
  unfold ext; omega
theorem ext_eq (p : Rq) (m : Nat) : ext p m = (Sig.Pack.rd ((p.f ((m : Int) - 512)).val : Nat)).toNat := by
  rw [ext, coef, Sig.NP.coeff, Sig.NP.mono_mul_f, show ((0 : Nat) : Int) - (512 - m) = m - 512 by omega]
theorem ext_low (p : Rq) {j : Nat} : ext p j = (Sig.Pack.rd (coef p j)).toNat := by
  rw [ext_eq, ← Sig.NP.per p, show (j : Int) - 512 + 512 = j by omega]; rfl
theorem ext_high (p : Rq) {j : Nat} : ext p (512 + j) = (Sig.Pack.rd (coef p j)).toNat := by
  rw [ext_eq, show ((512 + j : Nat) : Int) - 512 = j by omega]; rfl
theorem ext_mid (p : Rq) {j : Nat} :
    ext p (256 + j) = (Sig.Pack.rd ((0 + 8380417 - (coef p j).toNat) % 8380417 : Nat)).toNat := by
  rw [ext_eq, show ((256 + j : Nat) : Int) - 512 = j - 256 by omega, Sig.NP.anti', Sig.ZP.val_neg, Nat.zero_add]; rfl
theorem extend.spec (e ah : Vec) (p : Nat → Rq) (he : e.size = 768) (h : Hats ah 1 p) :
    extend.Does O [] [e, ah] fun _ out => Is (out 0) 768 (ext (p 0)) := by
  have sa : ah.size = 256 := h.size
  vc_start
  vc
  have ba : Bnd a 8380417 := h_intt.bnd
  vc_for ∀ n, n < 768 → n % 256 < j → rd e n = ext (p 0) n
  · intro n _ hn; omega
  · have ea : rd a j = (coef (p 0) j).toNat := by
      rw [h_intt.2 j (by omega)]; simp only [Nat.div_eq_of_lt hi_j, Nat.mod_eq_of_lt hi_j]
    have eb : ((rd a j : Nat) : Int) = coef (p 0) j := by have := Sig.Assemble.coef_range (p 0) j; omega
    vc
    intro n hn hr
    rw [rd_wr, rd_wr, rd_wr]
    simp only [size_wr, sz_e]
    by_cases c2 : n = 512 + j
    · rw [if_pos (by omega), c2, ext_high, h_rd14_0.1, eb]
    · rw [if_neg (by omega)]
      by_cases c1 : n = 256 + j
      · rw [if_pos (by omega), c1, ext_mid, h_rd14.1, h_subq, ea]
      · rw [if_neg (by omega)]
        by_cases c0 : n = j
        · rw [if_pos (by omega), c0, ext_low, h_rd14_0.1, eb]
        · rw [if_neg (by omega)]; exact inv n hn (by omega)
  · vc
    exact ⟨sz_e, fun n hn => inv n hn (by omega)⟩
theorem offsets.spec (e A : Vec) (M : Mat) (he : e.size = 12288) (hA : IsA A M) :
    offsets.Does O [] [e, A] fun _ out => IsE (out 0) M := by
  have sA : A.size = 14336 := Hats.size hA
  vc_start
  vc_for ∀ n, n < 12288 → n % 6144 < 768 * r → rd e n = ext (M (n / 768 % 8) (n / 6144)) (n % 768)
  · intro n _ hn; omega
  · have h0 : Hats (slice A (1792 * r) 256) 1 fun _ => M r 0 := by
      have := Hats.slice (o := 7 * r) (m := 1) hA (by omega)
      rw [show 256 * (7 * r) = 1792 * r by omega] at this
      exact this.congr fun i hi => by rw [show (7 * r + i) / 7 = r by omega, show (7 * r + i) % 7 = 0 by omega]
    have h1 : Hats (slice A (1792 * r + 256) 256) 1 fun _ => M r 1 := by
      have := Hats.slice (o := 7 * r + 1) (m := 1) hA (by omega)
      rw [show 256 * (7 * r + 1) = 1792 * r + 256 by omega] at this
      exact this.congr fun i hi => by rw [show (7 * r + 1 + i) / 7 = r by omega, show (7 * r + 1 + i) % 7 = 1 by omega]
    vc
    intro n hn hr
    by_cases c1 : 6144 + 768 * r ≤ n ∧ n < 6144 + 768 * r + 768
    · rw [rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), h_extend.2 _ (by omega),
        show n / 768 % 8 = r by omega, show n / 6144 = 1 by omega, show n - (6144 + 768 * r) = n % 768 by omega]
    · rw [rd_splice_out (by omega)]
      by_cases c0 : 768 * r ≤ n ∧ n < 768 * r + 768
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_extend_0.2 _ (by omega),
          show n / 768 % 8 = r by omega, show n / 6144 = 0 by omega, show n - 768 * r = n % 768 by omega]
      · rw [rd_splice_out (by omega)]; exact inv n hn (by omega)
  · vc
    exact ⟨sz_e, fun n hn => inv n hn (by omega)⟩
theorem isE_bnd {e : Vec} {M : Mat} (h : IsE e M) : Bnd e 16384 := Is.bnd h (by decide) fun _ _ => ext_lt ..
theorem ext_shift (p : Rq) {k j : Nat} (hk : k ≤ 512) :
    Sig.Pack.rd (coef (Sig.NP.X ^ k * p) j) = ext p (512 - k + j) := by
  have := Sig.Pack.rd_range (coef (Sig.NP.X ^ k * p) j)
  rw [ext_eq, show ((512 - k + j : Nat) : Int) - 512 = j - k by omega, ← Sig.NP.mono_mul_f, ← Sig.NP.X_pow]
  show _ = ((Sig.Pack.rd (coef (Sig.NP.X ^ k * p) j)).toNat : Int)
  omega
/-- The rounded columns at the offset k, as Pick adds them. -/
theorem isE_pk {e : Vec} {M : Mat} (h : IsE e M) (wt : Nat → Nat → Int) {k i j : Nat} (hk : k < 8192) (hi : i < 8) (hj : j < 256) :
    Sig.Assemble.pk M wt k i j = (wt i j + rd e (512 + 768 * i - k % 512 + j) + rd e (6656 + 768 * i - k / 512 + j)) % 16384 := by
  rw [Sig.Assemble.pk, ext_shift _ (by omega), ext_shift _ (by omega), h.2 _ (by omega), h.2 _ (by omega)]
  simp only []
  rw [show (512 + 768 * i - k % 512 + j) / 768 % 8 = i by omega, show (512 + 768 * i - k % 512 + j) / 6144 = 0 by omega,
    show (512 + 768 * i - k % 512 + j) % 768 = 512 - k % 512 + j by omega,
    show (6656 + 768 * i - k / 512 + j) / 768 % 8 = i by omega, show (6656 + 768 * i - k / 512 + j) / 6144 = 1 by omega,
    show (6656 + 768 * i - k / 512 + j) % 768 = 512 - k / 512 + j by omega]
  rfl
end Threshold.Code

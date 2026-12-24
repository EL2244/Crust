import Moulin.Model.Functions
/-! # Rounded values, the rows of the table of pick.rs and high bits, on plain numbers -/
open Common Moulin.Proof
namespace Refine.MoulinMajorityFull.Steer
open Finset Shared.Games

/-- x scaled from mod q to 14 bits and rounded: round(2^14 x / q) mod 2^14. The game's enc 14 takes it at each place. -/
def ph (x : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
theorem enc_apply (w : Vec 6 Fq) (i : Fin (6 * 256)) : enc' 14 w i = ph (w i) := rfl
theorem quotient_eq {w : ℕ} (h : w < q) : (w * 2 ^ 15 + q) * 550293143937 / 2 ^ 63 = (2 ^ 15 * w + q) / (2 * q) := by
  unfold q at *
  generalize hn : w * 2 ^ 15 + 8380417 = n
  rw [show 2 ^ 15 * w + 8380417 = n by omega]
  have hb : n < 2 ^ 39 := by omega
  have := Nat.div_add_mod n 16760834
  have := Nat.mod_lt n (show 0 < 16760834 by decide)
  have ha : n / 16760834 ≤ 16384 := by omega
  show _ = n / 16760834
  generalize n / 16760834 = a at *
  generalize n % 16760834 = b at *
  exact Nat.div_eq_of_lt_le (by omega) (by omega)
theorem phase_val (x : Fq) : (x.val * 2 ^ 15 + q) * 550293143937 / 2 ^ 63 % 2 ^ 16 % 2 ^ 14 = (ph x).val := by
  rw [quotient_eq x.val_lt, ph, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide)]

/-- The values -a, a and -a in a row, 256 each, so that a product with a power of X reads 256 values in a row. -/
def laid {S : Type} [Neg S] (a : Fin 256 → S) (n : ℕ) : S :=
  if n / 256 = 1 then a (.ofNat 256 n) else -a (.ofNat 256 n)
/-- The phase of each value of that row, as the table of pick.rs holds it. -/
def row (a : Fin 256 → Fq) (n : ℕ) : ZMod (2 ^ 14) := ph (laid a n)
theorem row_eq (a : Fin 256 → Fq) (n : ℕ) :
    row a n = if n / 256 = 1 then ph (a (.ofNat 256 n)) else ph (-a (.ofNat 256 n)) := by
  unfold row laid; split <;> rfl
def start (e : ℕ) : ℕ := if e < 256 then 256 - e else 768 - e
theorem start_le {e : ℕ} (h : e < 512) : start e ≤ 512 := by unfold start; split <;> omega

theorem rot_apply {n : ℕ} {S : Type} [CommRing S] (v : Vec n S) {e : ℕ} (he : e < 512) (m : Fin (n * 256)) :
    rot (e : ZMod 512) v m = laid (fun k => v (finProdFinEquiv (m.divNat, k))) (start e + m.modNat) := by
  have hm := m.modNat.isLt
  unfold rot scale ringMul laid
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt he]
  generalize m.modNat = k at *
  have sub (x : Fin 256) : (k - x).val = (256 - x.val + k.val) % 256 := by rw [Fin.sub_def]
  have hs : e < 256 ∧ start e = 256 - e ∨ 256 ≤ e ∧ start e = 768 - e := by unfold start; split <;> omega
  generalize start e = s at *
  rw [sum_eq_single (Fin.ofNat 256 (s + k)) ?_ (by simp)]
  · have hx : (Fin.ofNat 256 (s + k)).val = (s + k) % 256 := rfl
    generalize Fin.ofNat 256 (s + k) = x at *
    have := sub x
    simp only [Fin.le_def]
    split_ifs <;> first | omega | simp
  · intro x _ hx
    have hx' : x.val ≠ (s + k) % 256 := fun h => hx (Fin.ext h)
    have := sub x
    have := x.isLt
    have a : ¬ e = (k - x).val := by omega
    have b : ¬ e = (k - x).val + 256 := by omega
    simp [a, b]
theorem turned_eq (A : Mat) (j : Fin 5) {e : ℕ} (he : e < 512) (m : Fin (6 * 256)) :
    enc' 14 (rot (e : ZMod 512) (column A j)) m = row (A m.divNat j) (start e + m.modNat) := by
  rw [enc_apply, rot_apply _ he, row]
  congr 2; funext k
  have hp := finProdFinEquiv.symm_apply_apply (m.divNat, k)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hp
  rw [column, hp.1, hp.2]

theorem ph_neg (x : Fq) : ph (-x) = -ph x := by
  have lt := x.val_lt
  rw [eq_neg_iff_add_eq_zero, ph, ph, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ZMod.neg_val]
  unfold q at *
  split_ifs with h
  · rw [h]; decide
  · have pos : x.val ≠ 0 := fun e => h ((ZMod.val_eq_zero x).1 e)
    generalize x.val = v at *
    obtain ⟨b, hb⟩ : ∃ b, (2 ^ 15 * v + 8380417) / (2 * 8380417) = b := ⟨_, rfl⟩
    have lo : b * 16760834 + 1 ≤ 2 ^ 15 * v + 8380417 := by omega
    have hi : 2 ^ 15 * v + 8380417 < (b + 1) * 16760834 := by omega
    have le : b ≤ 16384 := by omega
    obtain ⟨a, ha⟩ : ∃ a, a + b = 16384 := ⟨16384 - b, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, v + u = 8380417 := ⟨8380417 - v, by omega⟩
    have lo' : a * 16760834 ≤ 2 ^ 15 * u + 8380417 := by
      have : (a + 1) * 16760834 ≤ 2 ^ 15 * u + 8380417 + 16760834 := by zify at *; nlinarith
      linarith
    have hi' : 2 ^ 15 * u + 8380417 < (a + 1) * 16760834 := by zify at *; nlinarith
    rw [hb, show 8380417 - v = u by omega, show 2 * 8380417 = 16760834 from rfl, Nat.div_eq_of_lt_le lo' hi', ha]
    decide

theorem cast_wrap (a : ℕ) : ((a % 2 ^ 16 : ℕ) : ZMod (2 ^ 14)) = a := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (by decide)]
theorem cast_add (a b : ℕ) : (((a + b) % 2 ^ 16 : ℕ) : ZMod (2 ^ 14)) = a + b := by rw [cast_wrap, Nat.cast_add]
theorem bucket_val (P : Digits) (i : Fin (6 * 256)) (p : ℕ) (h : (p : ZMod (2 ^ 14)) = P i) :
    (p + 512) % 2 ^ 16 % 2 ^ 14 / 1024 = (bucket P i).val := by
  have e : P i + 512 = ((p + 512 : ℕ) : ZMod (2 ^ 14)) := by rw [← h]; push_cast; rfl
  rw [bucket, e, ZMod.val_natCast, ZMod.val_natCast]; omega
end Refine.MoulinMajorityFull.Steer

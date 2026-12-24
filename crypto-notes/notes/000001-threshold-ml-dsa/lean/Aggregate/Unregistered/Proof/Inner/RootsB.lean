import Aggregate.Inner.Proof.Verifier.RootsB
import Aggregate.Unregistered.Statement.Inner.LinkDefs

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.XLink (bitN blk blk_lt pick_step blk_add bitsOf_blk pick_blk sWd sBt sPi)
open Aggregate.Circuit.Unregistered (sigWord wordAt lane31)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

attribute [local irreducible] blk pick wordNat

def datS (m lr0 m1 : ℕ) (a b : Tab K) (s seg low i l : ℕ) : Prop :=
  if s % 4 = 0 then low < 2 ^ (m + 2) ∧
    planeBit β (m + 6) lr0 a (16 * low + l / 4) (i / 64 + 16 * seg) (64 * (l % 4) + i % 64)
  else if s % 4 = 1 then low < 2 ^ m ∧
    c2Bit β (m + 6) m1 b ⟨s / 4 % 2, Nat.mod_lt _ two_pos⟩ (64 * low + l) (i % 64) (i / 64 + 16 * seg)
  else s / 4 % 2 = 0 ∧
    laneBit β (m + 6) lr0 a (8 * low + l / 8) (l % 8) (i / 64 + 16 * seg + 256 * (s % 2)) (i % 64)

def datP (m lr0 m1 : ℕ) (a b : Tab K) (j i l : ℕ) : Prop :=
  datS β m lr0 m1 a b (j / 2 ^ (m + 3) / 16) (j / 2 ^ (m + 3) % 16) (j % 2 ^ (m + 3)) i l

def sW (m k : ℕ) : ℕ := if k < m + 3 then 23 + k else 16 + (k - (m + 3))
def sPl (k : ℕ) : ℕ := if k < 4 then 12 + k else 19 + k
def sRow (m k : ℕ) : ℕ :=
  if k < 1 then 22 else if k < 1 + m then 22 + k else if k < 7 + m then k - (1 + m) else sPi (k - (7 + m))
def sLp (k : ℕ) : ℕ := if k < 3 then 13 + k else 20 + k
def sLw (k : ℕ) : ℕ := if k < 4 then 6 + k else if k < 7 then 12 + k else if k < 10 then 3 + k else 9 + k

theorem pick_row (y : ℕ) : pick 10 (fun k => k) y = blk 0 10 y :=
  (pick_congr (fun _ _ => by omega) y).trans (pick_blk 0 10 y)

theorem datP_pick (m lr0 m1 : ℕ) (a b : Tab K) (y i l : ℕ) :
    datP β m lr0 m1 a b (pick (m + 10) (sW m) y) i l ↔
      datS β m lr0 m1 a b (blk 20 3 y) (blk 16 4 y) (blk 23 (m + 3) y) i l := by
  have hj : pick (m + 10) (sW m) y = blk 23 (m + 3) y + 2 ^ (m + 3) * blk 16 7 y :=
    pick_blk 16 7 y ▸ pick_step (m + 3) 7 23 _ y rfl (fun k hk => if_pos hk) fun k _ => by
      simp only [sW]; split_ifs <;> omega
  have c11 := blk_lt 23 (m + 3) y
  have b5 : blk 16 7 y = _ := blk_add 16 4 3 y
  have c7 := blk_lt 16 4 y
  norm_num only at b5 c7
  rw [datP, hj, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt c11, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c11, show blk 16 7 y / 16 = blk 20 3 y by omega,
    show blk 16 7 y % 16 = blk 16 4 y by omega]

theorem blk_low (c a d y : ℕ) : blk c (a + d) y < 2 ^ a ↔ blk (c + a) d y = 0 := by
  rw [blk_add]
  have := blk_lt c a y
  constructor
  · intro h
    by_contra h0
    have := Nat.mul_le_mul_left (2 ^ a) (Nat.one_le_iff_ne_zero.2 h0)
    omega
  · intro h; rw [h]; omega

theorem cube_blockL (m lr0 : ℕ) (a : Tab K) (y : ℕ) :
    (if planeBit β (m + 6) lr0 a (16 * blk 23 (m + 2) y + blk 10 6 y / 4) (blk 0 10 y / 64 + 16 * blk 16 4 y)
        (64 * (blk 10 6 y % 4) + blk 0 10 y % 64) then (1 : E) else 0) =
      bitN β (slot (m + 6) lr0 a (pick (m + 6) sPl y) (sigWord (7168 + pick 10 sWd y))) (pick 6 sBt y) := by
  have hs : pick (m + 6) sPl y = blk 12 4 y + 2 ^ 4 * blk 23 (m + 2) y :=
    pick_blk 23 (m + 2) y ▸ pick_step 4 (m + 2) 12 _ y (by omega) (fun k hk => if_pos hk) fun k _ => by
      simp only [sPl]; split_ifs <;> omega
  have hw : pick 10 sWd y = blk 4 2 y + 2 ^ 2 * (blk 10 2 y + 2 ^ 2 * (blk 8 2 y + 2 ^ 2 * blk 16 4 y)) := by
    rw [pick_step (n := 10) 2 8 4 (σ := sWd) (fun k => sWd (2 + k)) y rfl (fun k hk => if_pos hk)
        fun _ _ => rfl,
      pick_step (n := 8) 2 6 10 (σ := fun k => sWd (2 + k)) (fun k => sWd (4 + k)) y rfl
        (fun k _ => by simp only [sWd]; split_ifs <;> omega) fun k _ => by rw [← add_assoc],
      pick_step (n := 6) 2 4 8 (σ := fun k => sWd (4 + k)) (fun k => 16 + k) y rfl
        (fun k _ => by simp only [sWd]; split_ifs <;> omega)
        fun k _ => by simp only [sWd]; split_ifs <;> omega, pick_blk]
  have ht : pick 6 sBt y = blk 6 2 y + 2 ^ 2 * blk 0 4 y :=
    pick_blk 0 4 y ▸ pick_step 2 4 6 _ y rfl (fun k hk => if_pos hk) fun k _ => by
      simp only [sBt]; split_ifs <;> omega
  have b1 : blk 0 10 y = _ := blk_add 0 6 4 y
  have b2 : blk 0 6 y = _ := blk_add 0 4 2 y
  have b3 : blk 6 4 y = _ := blk_add 6 2 2 y
  have b4 : blk 10 6 y = _ := blk_add 10 2 4 y
  have c1 := blk_lt 0 4 y
  have c2 := blk_lt 4 2 y
  have c3 := blk_lt 6 2 y
  have c4 := blk_lt 8 2 y
  have c5 := blk_lt 10 2 y
  have c6 := blk_lt 12 4 y
  norm_num only at b1 b2 b3 b4 c1 c2 c3 c4 c5 c6
  refine if_congr ?_ rfl rfl
  unfold planeBit
  rw [hs, hw, ht,
    show 16 * blk 23 (m + 2) y + blk 10 6 y / 4 = blk 12 4 y + 2 ^ 4 * blk 23 (m + 2) y by omega,
    show 7168 + 16 * ((blk 0 10 y / 64 + 16 * blk 16 4 y) / 4) + (64 * (blk 10 6 y % 4) + blk 0 10 y % 64) / 16 =
      7168 + (blk 4 2 y + 2 ^ 2 * (blk 10 2 y + 2 ^ 2 * (blk 8 2 y + 2 ^ 2 * blk 16 4 y))) by omega,
    show 4 * ((64 * (blk 10 6 y % 4) + blk 0 10 y % 64) % 16) +
      (blk 0 10 y / 64 + 16 * blk 16 4 y) % 4 = blk 6 2 y + 2 ^ 2 * blk 0 4 y by omega]

theorem cube_c2 (m kp : ℕ) (hkp : kp ≤ 8) (b : Tab K) (y : ℕ) (π : Fin 2) (hπ : (π : ℕ) = blk 22 1 y) :
    (if c2Bit β (m + 6) (m + 6 + kp) b π (64 * blk 23 m y + blk 10 6 y) (blk 0 10 y % 64)
        (blk 0 10 y / 64 + 16 * blk 16 4 y) then (1 : E) else 0) =
      bitN β (b (pick (8 - kp) (fun k => sPi (kp + k)) y) (pick (m + 7 + kp) (sRow m) y)) (blk 10 6 y) := by
  have hp1 : pick 8 sPi y = blk 6 4 y + 2 ^ 4 * blk 16 4 y :=
    pick_blk 16 4 y ▸ pick_step 4 4 6 _ y rfl (fun k hk => if_pos hk) fun k _ => by
      simp only [sPi]; split_ifs <;> omega
  have hp2 : pick 8 sPi y = 2 ^ kp * pick (8 - kp) (fun k => sPi (kp + k)) y + pick kp sPi y := by
    rw [← pick_add, show kp + (8 - kp) = 8 by omega]
  have hr : pick (m + 7 + kp) (sRow m) y =
      blk 22 1 y + 2 ^ 1 * (blk 23 m y + 2 ^ m * (blk 0 6 y + 2 ^ 6 * pick kp sPi y)) := by
    rw [pick_step (n := m + 7 + kp) 1 (m + (6 + kp)) 22 (σ := sRow m) (fun k => sRow m (1 + k)) y (by omega)
        (fun k _ => by simp only [sRow]; split_ifs <;> omega) fun _ _ => rfl,
      pick_step m (6 + kp) 23 (σ := fun k => sRow m (1 + k)) (fun k => sRow m (1 + (m + k))) y rfl
        (fun k _ => by simp only [sRow]; split_ifs <;> omega) fun _ _ => rfl,
      pick_step 6 kp 0 (σ := fun k => sRow m (1 + (m + k))) sPi y rfl
        (fun k _ => by simp only [sRow]; split_ifs <;> omega)
        fun k _ => by
          simp only [sRow]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega]
  have b1 : blk 0 10 y = _ := blk_add 0 6 4 y
  have c1 := blk_lt 0 6 y
  have c2 := blk_lt 10 6 y
  have c3 := pick_lt kp sPi y
  norm_num only at b1 c1 c2
  have e1 : 2 ^ (m + 6) / 64 = 2 ^ m := by rw [pow_add]; exact Nat.mul_div_cancel _ (by norm_num)
  refine if_congr ?_ rfl rfl
  simp only [c2Bit]
  rw [hr, e1, Nat.add_sub_cancel_left, show blk 0 10 y / 64 + 16 * blk 16 4 y = pick 8 sPi y by omega, hp2,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt c3, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt c3,
    show (64 * blk 23 m y + blk 10 6 y) / 64 = blk 23 m y by omega,
    show (64 * blk 23 m y + blk 10 6 y) % 64 = blk 10 6 y by omega,
    show blk 0 10 y % 64 = blk 0 6 y by omega, hπ,
    show 2 * ((pick kp sPi y * 64 + blk 0 6 y) * 2 ^ m + blk 23 m y) + blk 22 1 y =
      blk 22 1 y + 2 ^ 1 * (blk 23 m y + 2 ^ m * (blk 0 6 y + 2 ^ 6 * pick kp sPi y)) by ring]

theorem cube_lane (m lr0 : ℕ) (a : Tab K) (y : ℕ) :
    (if laneBit β (m + 6) lr0 a (8 * blk 23 (m + 3) y + blk 10 6 y / 8) (blk 10 6 y % 8)
        (blk 0 10 y / 64 + 16 * blk 16 4 y + 256 * blk 20 1 y) (blk 0 10 y % 64) then (1 : E) else 0) =
      bitN β (slot (m + 6) lr0 a (pick (m + 6) sLp y) (126976 + pick 12 sLw y)) (pick 6 (fun k => k) y) := by
  have hs : pick (m + 6) sLp y = blk 13 3 y + 2 ^ 3 * blk 23 (m + 3) y :=
    pick_blk 23 (m + 3) y ▸ pick_step 3 (m + 3) 13 _ y (by omega) (fun k hk => if_pos hk) fun k _ => by
      simp only [sLp]; split_ifs <;> omega
  have hw : pick 12 sLw y = blk 6 4 y + 2 ^ 4 * (blk 16 3 y + 2 ^ 3 * (blk 10 3 y + 2 ^ 3 * blk 19 2 y)) := by
    rw [pick_step (n := 12) 4 8 6 (σ := sLw) (fun k => sLw (4 + k)) y rfl (fun k hk => if_pos hk)
        fun _ _ => rfl,
      pick_step (n := 8) 3 5 16 (σ := fun k => sLw (4 + k)) (fun k => sLw (7 + k)) y rfl
        (fun k _ => by simp only [sLw]; split_ifs <;> omega) fun k _ => by rw [← add_assoc],
      pick_step (n := 5) 3 2 10 (σ := fun k => sLw (7 + k)) (fun k => 19 + k) y rfl
        (fun k _ => by simp only [sLw]; split_ifs <;> omega)
        fun k _ => by simp only [sLw]; split_ifs <;> omega, pick_blk]
  have ht : pick 6 (fun k => k) y = blk 0 6 y := (pick_congr (fun _ _ => by omega) y).trans (pick_blk 0 6 y)
  have b1 : blk 0 10 y = _ := blk_add 0 6 4 y
  have b2 : blk 10 6 y = _ := blk_add 10 3 3 y
  have b3 : blk 16 4 y = _ := blk_add 16 3 1 y
  have b4 : blk 19 2 y = _ := blk_add 19 1 1 y
  have c1 := blk_lt 0 6 y
  have c2 := blk_lt 6 4 y
  have c3 := blk_lt 10 3 y
  have c4 := blk_lt 16 3 y
  norm_num only at b1 b2 b3 b4 c1 c2 c3 c4
  refine if_congr ?_ rfl rfl
  unfold laneBit wordAt lane31
  rw [hs, hw, ht,
    show 8 * blk 23 (m + 3) y + blk 10 6 y / 8 = blk 13 3 y + 2 ^ 3 * blk 23 (m + 3) y by omega,
    show 30 * 4096 + (4096 + 128 * (blk 10 6 y % 8 + 8 * ((blk 0 10 y / 64 + 16 * blk 16 4 y + 256 * blk 20 1 y) / 128)) +
        (blk 0 10 y / 64 + 16 * blk 16 4 y + 256 * blk 20 1 y) % 128) =
      126976 + (blk 6 4 y + 2 ^ 4 * (blk 16 3 y + 2 ^ 3 * (blk 10 3 y + 2 ^ 3 * blk 19 2 y))) by omega,
    show blk 0 10 y % 64 = blk 0 6 y by omega]

theorem split_cube [CharP E 2] (m lr0 kp : ℕ) (hkp : kp ≤ 8) (a b : Tab K) (y : ℕ) :
    (if datP β m lr0 (m + 6 + kp) a b (pick (m + 10) (sW m) y) (pick 10 (fun k => k) y)
        (pick 6 (fun k => 10 + k) y) then (1 : E) else 0) =
      (1 + bitsOf y 21) * ((1 + bitsOf y 20) * ((1 + bitsOf y (23 + (m + 2))) *
        bitN β (slot (m + 6) lr0 a (pick (m + 6) sPl y) (sigWord (7168 + pick 10 sWd y))) (pick 6 sBt y))) +
      (1 + bitsOf y 21) * (bitsOf y 20 * ((1 + bitsOf y (23 + m)) * ((1 + bitsOf y (23 + (m + 1))) *
        ((1 + bitsOf y (23 + (m + 2))) *
          bitN β (b (pick (8 - kp) (fun k => sPi (kp + k)) y) (pick (m + 7 + kp) (sRow m) y))
            (pick 6 (fun k => 10 + k) y))))) +
      bitsOf y 21 * ((1 + bitsOf y 22) *
        bitN β (slot (m + 6) lr0 a (pick (m + 6) sLp y) (126976 + pick 12 sLw y)) (pick 6 (fun k => k) y)) := by
  have b5 : blk 20 3 y = _ := blk_add 20 1 2 y
  have b6 : blk 21 2 y = _ := blk_add 21 1 1 y
  have b7 : blk (23 + m) 3 y = _ := blk_add (23 + m) 1 2 y
  have b8 : blk (23 + m + 1) 2 y = _ := blk_add (23 + m + 1) 1 1 y
  have c8 := blk_lt 20 1 y
  have c9 := blk_lt 21 1 y
  have c10 := blk_lt 22 1 y
  have l2 : blk 23 (m + 3) y < 2 ^ (m + 2) ↔ _ := blk_low 23 (m + 2) 1 y
  have l0 := blk_low 23 m 3 y
  have a2 : blk 23 (m + 3) y = _ := blk_add 23 (m + 2) 1 y
  have a0 := blk_add 23 m 3 y
  have t : (1 : E) + 1 = 0 := Front.one_add_one
  norm_num only at b5 b6 b7 b8 c8 c9 c10
  have hπ : blk 20 3 y / 4 % 2 = blk 22 1 y := by omega
  have hX := cube_blockL (E := E) β m lr0 a y
  have hY := cube_c2 (E := E) β m kp hkp b y ⟨blk 20 3 y / 4 % 2, Nat.mod_lt _ two_pos⟩ hπ
  have hZ := cube_lane (E := E) β m lr0 a y
  have D := datP_pick β m lr0 (m + 6 + kp) a b y (blk 0 10 y) (blk 10 6 y)
  rw [pick_blk 10 6 y, pick_row]
  generalize (bitN β (slot (m + 6) lr0 a (pick (m + 6) sPl y) _) _ : E) = X at hX ⊢
  generalize (bitN β (slot (m + 6) lr0 a (pick (m + 6) sLp y) _) _ : E) = Z at hZ ⊢
  generalize (bitN β (b _ _) _ : E) = Y at hY ⊢
  simp only [bitsOf_blk, show 23 + (m + 1) = 23 + m + 1 from rfl]
  unfold datS at D
  by_cases h21 : blk 21 1 y = 0
  · by_cases h20 : blk 20 1 y = 0
    · rw [if_pos (show blk 20 3 y % 4 = 0 by omega), l2] at D
      by_cases h : blk (23 + (m + 2)) 1 y = 0
      · rw [h, mul_zero, add_zero] at a2
        rw [a2] at D
        rw [if_congr (D.trans (and_iff_right h)) rfl rfl, hX]
        simp [h21, h20, h]
      · rw [if_neg fun q => h (D.1 q).1]
        simp [h21, h20, h, t]
    · rw [if_neg (show ¬ blk 20 3 y % 4 = 0 by omega), if_pos (show blk 20 3 y % 4 = 1 by omega), l0] at D
      by_cases h : blk (23 + m) 3 y = 0
      · rw [h, mul_zero, add_zero] at a0
        have h1 : blk (23 + m) 1 y = 0 := by omega
        have h2 : blk (23 + m + 1) 1 y = 0 := by omega
        have h3 : blk (23 + (m + 2)) 1 y = 0 := by show blk (23 + m + 1 + 1) 1 y = 0; omega
        rw [a0] at D
        rw [if_congr (D.trans (and_iff_right h)) rfl rfl, hY]
        simp [h21, h20, h1, h2, h3, t]
      · have h4 : blk (23 + m) 1 y ≠ 0 ∨ blk (23 + m + 1) 1 y ≠ 0 ∨ blk (23 + (m + 2)) 1 y ≠ 0 := by
          show _ ∨ _ ∨ blk (23 + m + 1 + 1) 1 y ≠ 0; omega
        rw [if_neg fun q => h (D.1 q).1]
        rcases h4 with h4 | h4 | h4 <;> simp [h21, h20, h4, t]
  · rw [if_neg (show ¬ blk 20 3 y % 4 = 0 by omega), if_neg (show ¬ blk 20 3 y % 4 = 1 by omega),
      show blk 20 3 y % 2 = blk 20 1 y by omega, hπ] at D
    by_cases h22 : blk 22 1 y = 0
    · rw [if_congr (D.trans (and_iff_right h22)) rfl rfl, hZ]
      simp [h21, h22, t]
    · rw [if_neg fun q => h22 (D.1 q).1]
      simp [h21, h22, t]

end Aggregate.Iop.Inner.Any.XLink

import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Inner.Statement.LinkMaps

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def bitN (w : K) (z : ℕ) : E := if (wordNat β w).testBit z then 1 else 0

theorem sum_ofBits : ∀ (n : ℕ) (f : Fin n → Bool),
    ∑ z : Fin n, 2 ^ (z : ℕ) * (f z).toNat = Nat.ofBits f
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ, Nat.ofBits_succ, ← sum_ofBits n, mul_sum, add_comm]
    simp only [Fin.val_succ, pow_succ, Function.comp, Fin.val_zero, pow_zero, one_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem bitE_eq (w : K) (b : Fin 64) : (bitE β w b : E) = bitN β w b := by
  have h : ∀ x : ZMod 2, x.val = (decide (x = 1)).toNat := by decide
  have e : wordNat β w = Nat.ofBits fun z : Fin 64 => decide (bit β w z = 1) := by
    rw [← sum_ofBits, wordNat]
    exact sum_congr rfl fun z _ => by rw [h]
  unfold bitE bitN
  rw [e, Nat.testBit_ofBits_lt _ _ b.2]
  simp

def ext3 (a b c : ℕ) (F : ℕ → ℕ → ℕ → E) (A B C : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b), ∑ l ∈ range (2 ^ c),
    eqv a A i * eqv b B j * eqv c C l * F i j l

theorem ext3_nest (a b c : ℕ) (F : ℕ → ℕ → ℕ → E) (A B C : ℕ → E) : ext3 a b c F A B C =
    ∑ i ∈ range (2 ^ a), eqv a A i * ∑ j ∈ range (2 ^ b), eqv b B j *
      ∑ l ∈ range (2 ^ c), eqv c C l * F i j l := by
  simp only [ext3, mul_sum, mul_assoc]

theorem ext3_congr {a b c : ℕ} (F : ℕ → ℕ → ℕ → E) {A B C A' B' C' : ℕ → E}
    (hA : ∀ k < a, A k = A' k) (hB : ∀ k < b, B k = B' k) (hC : ∀ k < c, C k = C' k) :
    ext3 a b c F A B C = ext3 a b c F A' B' C' := by
  simp only [ext3, eqv_congr hA, eqv_congr hB, eqv_congr hC]

theorem aff_ext3 {a b c : ℕ} (F : ℕ → ℕ → ℕ → E) (σ τ ρ : ℕ → ℕ) (s : Set ℕ)
    (h1 : ∀ k < a, σ k ∈ s) (h2 : ∀ k < b, τ k ∈ s) (h3 : ∀ k < c, ρ k ∈ s)
    (i1 : ∀ k < a, ∀ k' < a, σ k = σ k' → k = k') (i2 : ∀ k < b, ∀ k' < b, τ k = τ k' → k = k')
    (i3 : ∀ k < c, ∀ k' < c, ρ k = ρ k' → k = k') (d12 : ∀ k < a, ∀ k' < b, σ k ≠ τ k')
    (d13 : ∀ k < a, ∀ k' < c, σ k ≠ ρ k') (d23 : ∀ k < b, ∀ k' < c, τ k ≠ ρ k') :
    AffOn s fun L => ext3 a b c F (fun k => L (σ k)) (fun k => L (τ k)) (fun k => L (ρ k)) := by
  refine AffOn.sum _ fun i _ => AffOn.sum _ fun j _ => AffOn.sum _ fun l _ => AffOn.mul_const ?_ _
  have e1 := affOn_comp (AffOn.eqv (E := E) a i) σ {x | ∃ k < a, σ k = x} (fun k hk => ⟨k, hk, rfl⟩) i1
  have e2 := affOn_comp (AffOn.eqv (E := E) b j) τ {x | ∃ k < b, τ k = x} (fun k hk => ⟨k, hk, rfl⟩) i2
  have e3 := affOn_comp (AffOn.eqv (E := E) c l) ρ {x | ∃ k < c, ρ k = x} (fun k hk => ⟨k, hk, rfl⟩) i3
  refine aff_mul (e1.mul e2 (Set.disjoint_left.2 ?_)) e3 ?_ ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩ ⟨k', hk', e⟩; exact d12 k hk k' hk' e.symm
  · rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) ⟨k', hk', e⟩
    · exact d13 k hk k' hk' e.symm
    · exact d23 k hk k' hk' e.symm
  · rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact h1 k hk
    · exact h2 k hk
  · rintro _ ⟨k, hk, rfl⟩; exact h3 k hk

theorem ext3_pick [CharP E 2] (a b c : ℕ) (F : ℕ → ℕ → ℕ → E) (σ τ ρ : ℕ → ℕ) (y : ℕ) :
    ext3 a b c F (fun k => bitsOf y (σ k)) (fun k => bitsOf y (τ k)) (fun k => bitsOf y (ρ k)) =
      F (pick a σ y) (pick b τ y) (pick c ρ y) := by
  rw [ext3_nest, sum_eqv_pick a σ y fun _ _ => rfl, sum_eqv_pick b τ y fun _ _ => rfl,
    sum_eqv_pick c ρ y fun _ _ => rfl]

def blk (c n y : ℕ) : ℕ := pick n (fun k => c + k) y

theorem blk_lt (c n y : ℕ) : blk c n y < 2 ^ n := pick_lt _ _ _

theorem pick_step {n : ℕ} (a b c : ℕ) {σ : ℕ → ℕ} (τ : ℕ → ℕ) (y : ℕ) (h : n = a + b)
    (hc : ∀ k < a, σ k = c + k) (hτ : ∀ k < b, σ (a + k) = τ k) :
    pick n σ y = blk c a y + 2 ^ a * pick b τ y := by
  rw [h, pick_add, pick_congr hc, pick_congr hτ, add_comm, blk]

theorem blk_add (c a b y : ℕ) : blk c (a + b) y = blk c a y + 2 ^ a * blk (c + a) b y :=
  pick_step a b c _ y rfl (fun _ _ => rfl) fun _ _ => by omega

theorem bitsOf_blk (c y : ℕ) : (bitsOf y c : E) = if blk c 1 y = 0 then 0 else 1 := by
  have h : (blk c 1 y).testBit 0 = y.testBit c := testBit_pick one_pos _ y
  have h2 : blk c 1 y < 2 := blk_lt c 1 y
  unfold bitsOf
  rw [← h]
  rcases (show blk c 1 y = 0 ∨ blk c 1 y = 1 by omega) with e | e <;> simp [e]

theorem pick_blk (c n y : ℕ) : pick n (fun k => c + k) y = blk c n y := rfl

attribute [local irreducible] blk pick wordNat

theorem div_mod_mul {x M D lo : ℕ} (h : lo < M) :
    (x * M + lo) / (M * D) = x / D ∧ (x * M + lo) % (M * D) = lo + M * (x % D) := by
  have e : (x * M + lo) / M = x := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
  have e' : (x * M + lo) % M = lo := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  exact ⟨by rw [← Nat.div_div_eq_div_mul, e], by rw [Nat.mod_mul, e, e']⟩

def datP (m lr0 m1 : ℕ) (a b : Tab K) (j i l : ℕ) : Prop :=
  if j / 2 ^ (m + 2) / 16 % 2 = 0 then
    planeBit β (m + 6) lr0 a (16 * (j % 2 ^ (m + 2)) + l / 4) (i / 64 + 16 * (j / 2 ^ (m + 2) % 16))
      (64 * (l % 4) + i % 64)
  else j % 2 ^ (m + 2) < 2 ^ m ∧
    c2Bit β (m + 6) m1 b ⟨j / 2 ^ (m + 2) / 16 / 2 % 2, Nat.mod_lt _ two_pos⟩
      (64 * (j % 2 ^ (m + 2)) + l) (i % 64) (i / 64 + 16 * (j / 2 ^ (m + 2) % 16))

def sW (m k : ℕ) : ℕ := if k < m + 2 then 22 + k else 16 + (k - (m + 2))
def sPl (k : ℕ) : ℕ := if k < 4 then 12 + k else 18 + k
def sWd (k : ℕ) : ℕ := if k < 2 then 4 + k else if k < 4 then 8 + k else if k < 6 then 4 + k else 10 + k
def sBt (k : ℕ) : ℕ := if k < 2 then 6 + k else k - 2
def sPi (k : ℕ) : ℕ := if k < 4 then 6 + k else 12 + k
def sRow (m k : ℕ) : ℕ := if k < 1 then 21 else if k < 1 + m then 21 + k else k - (1 + m)

theorem split_cube [CharP E 2] (m lr0 kp : ℕ) (hkp : kp ≤ 4) (a b : Tab K) (y : ℕ) :
    (if datP β m lr0 (m + 6 + kp) a b (pick (m + 8) (sW m) y) (pick 10 (fun k => k) y)
        (pick 6 (fun k => 10 + k) y) then (1 : E) else 0) =
      (1 + bitsOf y 20) * bitN β (slot (m + 6) lr0 a (pick (m + 6) sPl y) (7168 + pick 10 sWd y))
        (pick 6 sBt y) +
      bitsOf y 20 * (1 + bitsOf y (22 + m)) * (1 + bitsOf y (22 + m + 1)) *
        bitN β (b (pick (8 - kp) (fun k => sPi (kp + k)) y) (pick (m + 7 + kp) (sRow m) y))
          (pick 6 (fun k => 10 + k) y) := by
  have hi : pick 10 (fun k => k) y = blk 0 10 y :=
    (pick_congr (fun _ _ => by omega) y).trans (pick_blk 0 10 y)
  have hj : pick (m + 8) (sW m) y = blk 22 (m + 2) y + 2 ^ (m + 2) * blk 16 6 y :=
    pick_blk 16 6 y ▸ pick_step (m + 2) 6 22 _ y rfl (fun k hk => if_pos hk) fun k _ => by
      simp only [sW]; split_ifs <;> omega
  have hs : pick (m + 6) sPl y = blk 12 4 y + 2 ^ 4 * blk 22 (m + 2) y :=
    pick_blk 22 (m + 2) y ▸ pick_step 4 (m + 2) 12 _ y (by omega) (fun k hk => if_pos hk) fun k _ => by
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
  have hp1 : pick 8 sPi y = blk 6 4 y + 2 ^ 4 * blk 16 4 y :=
    pick_blk 16 4 y ▸ pick_step 4 4 6 _ y rfl (fun k hk => if_pos hk) fun k _ => by
      simp only [sPi]; split_ifs <;> omega
  have hp2 : pick 8 sPi y = blk 6 kp y + 2 ^ kp * pick (8 - kp) (fun k => sPi (kp + k)) y :=
    pick_step kp (8 - kp) 6 _ y (by omega) (fun k hk => if_pos (by omega)) fun _ _ => rfl
  have hr : pick (m + 7 + kp) (sRow m) y = blk 21 1 y + 2 ^ 1 * (blk 22 m y + 2 ^ m * blk 0 (6 + kp) y) := by
    rw [pick_step (n := m + 7 + kp) 1 (m + (6 + kp)) 21 (σ := sRow m) (fun k => sRow m (1 + k)) y (by omega)
        (fun k _ => by simp only [sRow]; split_ifs <;> omega) fun _ _ => rfl,
      pick_step m (6 + kp) 22 (σ := fun k => sRow m (1 + k)) (fun k => 0 + k) y rfl
        (fun k _ => by simp only [sRow]; split_ifs <;> omega)
        fun k _ => by simp only [sRow]; split_ifs <;> omega, pick_blk]
  have hl := pick_blk 10 6 y
  have b1 : blk 0 10 y = _ := blk_add 0 6 4 y
  have b2 : blk 0 6 y = _ := blk_add 0 4 2 y
  have b3 : blk 6 4 y = _ := blk_add 6 2 2 y
  have b4 : blk 10 6 y = _ := blk_add 10 2 4 y
  have b5 : blk 16 6 y = _ := blk_add 16 4 2 y
  have b6 : blk 20 2 y = _ := blk_add 20 1 1 y
  have b7 := blk_add 22 m 2 y
  have b8 : blk (22 + m) 2 y = _ := blk_add (22 + m) 1 1 y
  have b9 := blk_add 0 6 kp y
  have c1 := blk_lt 0 4 y
  have c2 := blk_lt 4 2 y
  have c3 := blk_lt 6 2 y
  have c4 := blk_lt 8 2 y
  have c5 := blk_lt 10 2 y
  have c6 := blk_lt 12 4 y
  have c7 := blk_lt 16 4 y
  have c8 := blk_lt 20 1 y
  have c9 := blk_lt 21 1 y
  have c10 := blk_lt 22 m y
  have c11 := blk_lt 22 (m + 2) y
  have c12 := blk_lt 6 kp y
  norm_num only at b1 b2 b3 b4 b5 b6 b8 b9 c1 c2 c3 c4 c5 c6 c7 c8 c9
  have jd : pick (m + 8) (sW m) y / 2 ^ (m + 2) = blk 16 6 y := by
    rw [hj, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt c11, zero_add]
  have jm : pick (m + 8) (sW m) y % 2 ^ (m + 2) = blk 22 (m + 2) y := by
    rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c11]
  simp only [datP, jd, jm, hi, hl, bitsOf_blk]
  by_cases h20 : blk 20 1 y = 0
  · simp only [show blk 16 6 y / 16 % 2 = 0 by omega, h20, if_true, planeBit, bitN]
    rw [hs, hw, ht,
      show 16 * blk 22 (m + 2) y + blk 10 6 y / 4 = blk 12 4 y + 2 ^ 4 * blk 22 (m + 2) y by omega,
      show 7168 + 16 * ((blk 0 10 y / 64 + 16 * (blk 16 6 y % 16)) / 4) +
          (64 * (blk 10 6 y % 4) + blk 0 10 y % 64) / 16 =
        7168 + (blk 4 2 y + 2 ^ 2 * (blk 10 2 y + 2 ^ 2 * (blk 8 2 y + 2 ^ 2 * blk 16 4 y))) by omega,
      show 4 * ((64 * (blk 10 6 y % 4) + blk 0 10 y % 64) % 16) +
          (blk 0 10 y / 64 + 16 * (blk 16 6 y % 16)) % 4 = blk 6 2 y + 2 ^ 2 * blk 0 4 y by omega]
    ring
  · simp only [show ¬ blk 16 6 y / 16 % 2 = 0 by omega, h20, if_false]
    rw [Front.one_add_one, zero_mul, zero_add, one_mul]
    by_cases htop : blk (22 + m) 2 y = 0
    · have e0 : blk 22 (m + 2) y = blk 22 m y := by rw [b7, htop, mul_zero, add_zero]
      rw [if_pos (show blk (22 + m) 1 y = 0 by omega), if_pos (show blk (22 + m + 1) 1 y = 0 by omega),
        add_zero, one_mul, one_mul, e0, bitN, hr]
      simp only [c10, true_and, c2Bit]
      have e1 : 2 ^ (m + 6) / 64 = 2 ^ m := by rw [pow_add]; exact Nat.mul_div_cancel _ (by norm_num)
      have e2 : 2 ^ (m + 6 + kp) = 2 ^ m * 2 ^ (6 + kp) := by rw [add_assoc, pow_add]
      have c13 : blk 10 6 y < 64 := blk_lt 10 6 y
      rw [e1, e2, show (64 * blk 22 m y + blk 10 6 y) / 64 = blk 22 m y by omega,
        show (64 * blk 22 m y + blk 10 6 y) % 64 = blk 10 6 y by omega,
        (div_mod_mul c10).1, (div_mod_mul c10).2, show m + 6 + 4 - (m + 6 + kp) = 4 - kp by omega]
      generalize pick (8 - kp) (fun k => sPi (kp + k)) y = col at hp2
      have f1 : (blk 0 10 y / 64 + 16 * (blk 16 6 y % 16)) / 16 * 2 ^ (4 - kp) +
          ((blk 0 10 y / 64 + 16 * (blk 16 6 y % 16)) % 16 * 64 + blk 0 10 y % 64) / 2 ^ (6 + kp) = col := by
        generalize blk 6 kp y = z at hp2 c12
        interval_cases kp <;> norm_num only at hp2 c12 ⊢ <;> omega
      have f2 : ((blk 0 10 y / 64 + 16 * (blk 16 6 y % 16)) % 16 * 64 + blk 0 10 y % 64) % 2 ^ (6 + kp) =
          blk 0 (6 + kp) y := by
        rw [b9]
        generalize blk 6 kp y = z at hp2 c12
        interval_cases kp <;> norm_num only at hp2 c12 ⊢ <;> omega
      rw [f1, f2, show blk 16 6 y / 16 / 2 % 2 = blk 21 1 y by omega, add_comm (2 * _), pow_one]
    · have : ¬ blk 22 (m + 2) y < 2 ^ m := by
        rw [b7]
        have := Nat.mul_le_mul_left (2 ^ m) (Nat.one_le_iff_ne_zero.2 htop)
        omega
      rw [if_neg fun h => this h.1]
      by_cases h1 : blk (22 + m) 1 y = 0
      · rw [if_neg (show ¬ blk (22 + m + 1) 1 y = 0 by omega), Front.one_add_one, mul_zero, zero_mul]
      · rw [if_neg h1, Front.one_add_one, zero_mul, zero_mul]

end Aggregate.Iop.Inner.XLink

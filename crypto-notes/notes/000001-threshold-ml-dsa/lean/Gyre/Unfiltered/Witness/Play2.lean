import Gyre.Unfiltered.Witness.Play1
open Common

noncomputable section
namespace Gyre.Unfiltered.Witness
open Classical Finset

variable {h : Bytes → Out} {n : ℕ}

theorem app_zero (A : Mat) : A.app (0 : Vec 5 Fq) = 0 := by funext c; simp [Mat.app, ringMul]
theorem zero_app (v : Vec 5 Fq) : Mat.app 0 v = 0 := by funext c; simp [Mat.app, ringMul]

theorem keygen_ok (A : Mat) : Ok h (· = (0, 0)) (keygen (S := Fq) A) 3 := by
  unfold keygen
  refine .fresh (fun _ => 1) fun a ha => .product fun a2 h2 => .multiply fun cube hc => ?_
  have h2' : a2 = a := by funext i; simp [h2, ha]
  have hc' : cube = a := by funext i; simp [hc, h2, ha]
  obtain ⟨place, hp, _⟩ := passing_all (m := 5632) (p := fun i => cube i ≠ 0) (fun i => by simp [hc', ha])
    (by norm_num)
  rw [hp]
  refine .reveal fun t ht => .pure ?_
  have trit : ∀ j, (1898495 : Fq)⁻¹ • ((nth cube j ^ 1862315)⁻¹ • nth a j - (nth cube j ^ 1862315)⁻¹ ^ 2 • nth a2 j)
      = 0 := fun j => by
    rw [hc', h2', ha, nth]
    split_ifs
    · rw [one_pow, inv_one, one_pow, sub_self, smul_zero]
    · rw [smul_zero, smul_zero, sub_self, smul_zero]
  have zero : ∀ n, (fun _ : Fin n => (0 : Fq)) = 0 := fun _ => rfl
  simp only [trit, smul_zero, add_zero, zero, app_zero] at ht ⊢
  rw [ht]

theorem root_one : root 1 * root 1 = 1 :=
  (epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = 1) ⟨1, by rw [ZMod.val_one]; norm_num, one_mul 1⟩).2

theorem not_square : ¬ IsSquare ((297 : Fq) * 941795) := by
  have h : legendreSym q (297 * 941795) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]; norm_num
  have := (legendreSym.eq_neg_one_iff q).1 h
  rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat] at this

def bit (i : ℕ) : Fq := if i < 65090 ∧ i % 23 = 22 then 1 else 0

theorem accepts_path : accepts (fun _ => 4058112 - 4194304) (fun _ => 4194304) fun _ => 4058112 :=
  ⟨fun _ => by beta_reduce; decide +kernel, fun _ => by beta_reduce; decide +kernel⟩

theorem prepare_ok : Ok h (fun r => accepts r.d r.xi r.x) (prepare (S := Fq) 0) 16 := by
  unfold prepare
  refine (?_ : (∀ {m n : ℕ} {p : Fin n → Prop}, (∀ i, p i) → m ≤ n →
    ∃ place, passing m p = some place ∧ ∀ i < n, place i = i) → _) passing_all
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
  intro pass all
  refine .fresh (fun i => (2 * bit i - 1) * root 1) fun a ha => .multiply fun square hs => ?_
  have hs1 : square = fun _ => 1 := by
    funext i
    rw [hs, ha, sub_zero, Pi.mul_apply, bit]
    split_ifs <;> linear_combination root_one
  obtain ⟨place, hp, hplace⟩ := all (m := 88386) (p := fun i => square i ≠ 0) (fun i => by simp [hs1])
    (by norm_num)
  rw [hp]
  dsimp -zeta only
  extract_lets b num ones lam lam' ub u
  have r0 : root 1 ≠ 0 := fun e => by simpa [e] using root_one
  have two : (2 : Fq) ≠ 0 := by decide +kernel
  have hb : ∀ i < 88389, b i = bit i := fun i hi => by
    simp only [b, hplace i hi, nth, hi, dif_pos, hs1, ha, smul_eq_mul]
    field_simp
    ring
  have zero : ∀ i, i < 88389 → ¬ (i < 65090 ∧ i % 23 = 22) → b i = 0 := fun i hi hn => by rw [hb i hi, bit, if_neg hn]
  have top : ∀ s < 2830, b (23 * s + 22) = 1 := fun s hs => by rw [hb _ (by omega), bit, if_pos (by omega)]
  have ones1 : ∀ s < 2830, ones (23 * s + 13) 10 = 1 := fun s hs => by
    refine (sum_eq_single 9 (fun j hj hn => zero _ ?_ ?_) (by simp)).trans (top s hs) <;>
      (have := mem_range.1 hj; omega)
  have ones0 : ∀ s < 2830, ones (23 * s) 13 = 0 := fun s hs =>
    sum_eq_zero fun j hj => by have := mem_range.1 hj; exact zero _ (by omega) (by omega)
  have num1 : ∀ s < 2830, num (23 * s) 23 = 4194304 := fun s hs => by
    refine (sum_eq_single 22 (fun j hj hn => ?_) (by simp)).trans (by rw [top s hs]; norm_num)
    have := mem_range.1 hj
    rw [zero _ (by omega) (by omega), smul_zero]
  have num0 : ∀ i len, 65090 ≤ i → i + len ≤ 88389 → num i len = 0 := fun i len h1 h2 =>
    sum_eq_zero fun j hj => by have := mem_range.1 hj; rw [zero _ (by omega) (by omega), smul_zero]
  clear_value ones num b
  refine .fresh (fun _ => 1) fun g hg => .product fun f hf => .multiply fun test ht => ?_
  have hf1 : ∀ i : Fin 5660, f i = if i.val % 2 = 0 then 297 else 941795 := fun i => by
    have hi := i.isLt
    have g1 : nth g (i.val / 2) = 1 := by rw [nth, dif_pos (by omega), hg]
    rw [hf, Pi.mul_apply, g1, ones1 _ (by omega), ones0 _ (by omega)]
    split_ifs <;> (simp [const]; norm_num)
  have ht1 : ∀ s, test s = 297 * 941795 := fun s => by
    have hs := s.isLt
    rw [ht, sub_zero, Pi.mul_apply, nth, nth, dif_pos (by omega), dif_pos (by omega), hf1, hf1,
      if_pos (by simp), if_neg (by simp)]
  obtain ⟨slot, hq, hslot⟩ := all (m := 2816) (p := fun s => ¬ IsSquare (test s))
    (fun s => by rw [ht1]; exact not_square) (by norm_num)
  rw [hq]
  dsimp -zeta only
  extract_lets y b' r x
  have hx : x = fun _ => 4058112 := by
    funext c
    have := c.isLt
    simp only [x, lam', u, zero_app, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
    rw [num0 _ _ (by omega) (by omega), num0 _ _ (by omega) (by omega)]
    simp [const]; norm_num
  have hr : r 23 = fun _ => 4194304 := by
    funext c
    have := c.isLt
    simp only [r]
    rw [hslot _ (by omega), num1 _ (by omega)]
  have hxi : (fun c : Fin (5 * 256) => num (23 * slot c) 23) = fun _ => 4194304 := by
    funext c
    have := c.isLt
    rw [hslot _ (by omega), num1 _ (by omega)]
  refine .differ fun _ => .differ fun _ => .differ fun _ => .differ fun _ => .product fun _ _ => .product fun _ _ =>
    .reveal fun d hd => .product fun _ _ => .product fun _ _ => .borrow fun _ => .borrow fun _ => .borrow fun _ =>
    .borrow fun _ => .pure ?_
  show accepts d _ x
  rw [hd, hxi, hx, hr]
  exact accepts_path

end Gyre.Unfiltered.Witness

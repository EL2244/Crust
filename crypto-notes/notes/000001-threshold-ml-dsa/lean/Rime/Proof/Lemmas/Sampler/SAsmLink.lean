import Rime.Proof.Lemmas.Sampler.Facts
import Rime.Proof.Lemmas.Sampler.SLad

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def nu (num den k : ℕ) : ℝ := (((weights num den).getD k 0 : ℤ) : ℝ) / 2 ^ 104

noncomputable def wc (num den : ℕ) (g : ℤ) : ℝ := if g = 0 then nu num den 0 else nu num den g.natAbs / 2

theorem kz_nonneg (m : List ℕ) (z : ℤ) : 0 ≤ Kz m z := by unfold Kz; positivity

theorem kz_sum_set (m : List ℕ) (Wn : Finset ℤ) (c : ℤ) :
    ∑ y ∈ Wn, Kz m (y - c) = ex m 0 m.length fun u => if u - half m + c ∈ Wn then (1 : ℝ) else 0 := by
  have h1 : ∀ y, Kz m (y - c) = ex m 0 m.length fun u => if u - half m = y - c then (1 : ℝ) else 0 :=
    fun y => ladEx m (y - c)
  simp only [h1]
  rw [← ex_sum]
  congr 1
  funext u
  have e : ∀ y : ℤ, (u - half m = y - c) ↔ (u - half m + c = y) := fun y => by
    constructor <;> intro h <;> linarith
  simp only [e]
  rw [Finset.sum_ite_eq]

theorem kz_out (m : List ℕ) (hm : 2 ∣ m.getD 0 0) (z : ℤ) (hz : half m < |z|) : Kz m z = 0 := by
  rw [ladEx]
  have h2 := two_half m hm
  rw [ex_congr m 0 m.length _ (fun _ => (0 : ℝ)) (fun u h0 h1 => ?_), ex_const]
  rw [if_neg]
  intro he
  have : |z| ≤ half m := abs_le.2 ⟨by omega, by omega⟩
  exact absurd hz (not_lt.2 this)

theorem kz_win (m : List ℕ) (hm : 2 ∣ m.getD 0 0) (Wn : Finset ℤ) (c : ℤ)
    (hW : Finset.Icc (c - half m) (c + half m) ⊆ Wn) : ∑ y ∈ Wn, Kz m (y - c) = 1 := by
  rw [kz_sum_set, ex_congr m 0 m.length _ (fun _ => (1 : ℝ)) (fun u h0 h1 => ?_), ex_const]
  have h2 := two_half m hm
  rw [if_pos (hW (Finset.mem_Icc.2 ⟨by omega, by omega⟩))]

theorem kz_win_le (m : List ℕ) (Wn : Finset ℤ) (c : ℤ) : ∑ y ∈ Wn, Kz m (y - c) ≤ 1 := by
  rw [kz_sum_set]
  have h := ex_mono m 0 m.length (fun u => if u - half m + c ∈ Wn then (1 : ℝ) else 0) (fun _ => 1)
    (fun u _ _ => by split_ifs <;> norm_num)
  rwa [ex_const] at h

theorem po_cells (m : List ℕ) (hm : 2 ∣ m.getD 0 0) (V : ℝ) (y : ℤ) (G : ℕ)
    (hG : |y| + half m ≤ 2 ^ m.length * (G : ℤ)) :
    Po m V y = ∑ g ∈ Finset.Icc (-(G : ℤ)) G,
      TT m * Fr m (4 * V) (TT m * g) * Kz m (y - 2 ^ m.length * g) := by
  have h1 : ∀ g : ℤ, TT m * Fr m (4 * V) (TT m * g) * Kz m (y - 2 ^ m.length * g) =
      ex m 0 m.length fun u => TT m * Fr m (4 * V) (TT m * g) *
        (if u - half m = y - 2 ^ m.length * g then (1 : ℝ) else 0) := by
    intro g
    rw [ladEx, ← smul_eq_mul, ← ex_smul]
    simp only [smul_eq_mul]
  simp only [h1]
  rw [← ex_sum]
  unfold Po
  refine ex_congr m 0 m.length _ _ (fun u h0 hu => ?_)
  have h2 := two_half m hm
  have hD : (0 : ℤ) < 2 ^ m.length := by positivity
  by_cases hd : (2 : ℤ) ^ m.length ∣ u - (y + half m)
  · rw [if_pos hd]
    obtain ⟨c, hc⟩ := hd
    have hcG : -(G : ℤ) ≤ -c ∧ -c ≤ G := by
      have hab : |2 ^ m.length * c| ≤ 2 ^ m.length * (G : ℤ) := by
        rw [← hc]
        have : |u - (y + half m)| ≤ |y| + half m := by
          rw [abs_le]; constructor <;> cases abs_cases y <;> omega
        linarith
      rw [abs_mul, abs_of_pos hD] at hab
      have := le_of_mul_le_mul_left hab hD
      constructor <;> cases abs_cases c <;> omega
    rw [Finset.sum_eq_single (-c)]
    · rw [if_pos (by linarith)]
      have hx : (2 * (y : ℝ) - (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) = TT m * ((-c : ℤ) : ℝ) := by
        have h2' : (2 : ℝ) * (half m : ℝ) = (mu m 0 m.length : ℝ) := by exact_mod_cast h2
        have hc' : (u : ℝ) - ((y : ℝ) + (half m : ℝ)) = (2 : ℝ) ^ m.length * (c : ℝ) := by exact_mod_cast hc
        unfold TT
        push_cast
        rw [pow_succ]
        linarith
      rw [hx, mul_one]
    · intro g _ hg
      rw [if_neg, mul_zero]
      intro he
      apply hg
      have : (2 : ℤ) ^ m.length * g = 2 ^ m.length * (-c) := by linarith
      exact mul_left_cancel₀ hD.ne' this
    · intro hn
      exact absurd (Finset.mem_Icc.2 hcG) hn
  · rw [if_neg hd]
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    rw [if_neg, mul_zero]
    intro he
    exact hd ⟨-g, by linarith⟩

theorem sum_Icc_sym (N : ℕ) (f : ℤ → ℝ) :
    ∑ g ∈ Finset.Icc (-(N : ℤ)) N, f g = f 0 + ∑ k ∈ Finset.range N, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    ring

theorem pv_cells (num den : ℕ) (hden : 0 < den) (h : WeightsOK (weights num den)) (y : ℤ) :
    PV (blk num den) y = ∑ g ∈ Finset.Icc (-255 : ℤ) 255,
      wc num den g * Kz (ladder num den) (y - 2 ^ (ladder num den).length * g) := by
  have hL := (exact_facts num den hden h).2.2.1 y
  have hm : (blk num den).m = ladder num den := rfl
  rw [hm] at hL
  set m := ladder num den with hmdef
  set n := weights num den with hndef
  have hR : (valCount (blk num den) y : ℝ) = ∑ k ∈ Finset.range 256, ((n.getD k 0 : ℤ) : ℝ) *
      ((ladCount m (y - 2 ^ m.length * (k : ℤ)) : ℝ) + (ladCount m (y + 2 ^ m.length * (k : ℤ)) : ℝ)) := by
    exact_mod_cast hL
  unfold PV
  rw [hm, hR, show (-255 : ℤ) = -((255 : ℕ) : ℤ) by rfl, show (255 : ℤ) = ((255 : ℕ) : ℤ) by rfl,
    sum_Icc_sym, Finset.sum_div, Finset.sum_range_succ']
  have hw0 : wc num den 0 = nu num den 0 := by simp [wc]
  have hwp : ∀ k : ℕ, wc num den ((k : ℤ) + 1) = nu num den (k + 1) / 2 := by
    intro k; unfold wc; rw [if_neg (by omega)]; congr 2
  have hwn : ∀ k : ℕ, wc num den (-((k : ℤ) + 1)) = nu num den (k + 1) / 2 := by
    intro k; unfold wc; rw [if_neg (by omega)]; congr 2
  simp only [hw0, hwp, hwn]
  rw [add_comm]
  congr 1
  · unfold nu Kz
    simp only [CharP.cast_eq_zero, mul_zero, sub_zero, add_zero]
    rw [pow_add]; field_simp; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold nu Kz
    have e1 : y - 2 ^ m.length * ((k : ℤ) + 1) = y - 2 ^ m.length * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : y - 2 ^ m.length * (-((k : ℤ) + 1)) = y + 2 ^ m.length * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, pow_add]; field_simp; ring

theorem getD_map_zero (f : ℤ → ℤ) (hf : f 0 = 0) (l : List ℤ) (k : ℕ) : (l.map f).getD k 0 = f (l.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hf]

theorem asm_fdiv_eq {a b : ℤ} (hb : 0 < b) : Int.fdiv a b = a / b := by
  rw [Int.fdiv_eq_ediv]; simp [hb.le]

theorem asm_fdiv_le {a b : ℤ} (hb : 0 < b) : ((Int.fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [asm_fdiv_eq hb, le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem asm_lt_fdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b - 1 < ((Int.fdiv a b : ℤ) : ℝ) := by
  rw [asm_fdiv_eq hb, sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem fdiv_bounds (a S : ℤ) (hS : 0 < S) :
    (a : ℝ) * 2 ^ 104 / S - 1 < ((Int.fdiv (a * 2 ^ 104) S : ℤ) : ℝ) ∧
      ((Int.fdiv (a * 2 ^ 104) S : ℤ) : ℝ) ≤ (a : ℝ) * 2 ^ 104 / S := by
  have h1 := asm_fdiv_le (a := a * 2 ^ 104) hS
  have h2 := asm_lt_fdiv (a := a * 2 ^ 104) hS
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h1 h2
  exact ⟨h2, h1⟩

theorem sum_fdiv_bounds (S : ℤ) (hS : 0 < S) (f : ℤ → ℤ) (hf : ∀ x, f x = Int.fdiv (x * 2 ^ 104) S) :
    ∀ l : List ℤ, ((l.sum : ℤ) : ℝ) * 2 ^ 104 / S - l.length ≤ (((l.map f).sum : ℤ) : ℝ) ∧
      (((l.map f).sum : ℤ) : ℝ) ≤ ((l.sum : ℤ) : ℝ) * 2 ^ 104 / S
  | [] => by simp
  | x :: l => by
    have ih := sum_fdiv_bounds S hS f hf l
    have hx := fdiv_bounds x S hS
    rw [← hf x] at hx
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add, Nat.cast_one]
    have e : ((x : ℝ) + ((l.sum : ℤ) : ℝ)) * 2 ^ 104 / S = (x : ℝ) * 2 ^ 104 / S + ((l.sum : ℤ) : ℝ) * 2 ^ 104 / S := by
      ring
    rw [e]
    constructor <;> linarith [ih.1, ih.2, hx.1, hx.2]

theorem weights_cells (num den : ℕ)
    (hS : (0 : ℝ) < (((pList num den (ladder num den)).sum : ℤ) : ℝ))
    (hlen : (pList num den (ladder num den)).length = 256) :
    (∀ k, 1 ≤ k → k < 256 →
      (((pList num den (ladder num den)).getD k 0 : ℤ) : ℝ) / (((pList num den (ladder num den)).sum : ℤ) : ℝ)
          - 1 / 2 ^ 104 < nu num den k ∧
        nu num den k ≤ (((pList num den (ladder num den)).getD k 0 : ℤ) : ℝ) /
          (((pList num den (ladder num den)).sum : ℤ) : ℝ)) ∧
    (((pList num den (ladder num den)).getD 0 0 : ℤ) : ℝ) / (((pList num den (ladder num den)).sum : ℤ) : ℝ)
        ≤ nu num den 0 ∧
      nu num den 0 ≤ (((pList num den (ladder num den)).getD 0 0 : ℤ) : ℝ) /
          (((pList num den (ladder num den)).sum : ℤ) : ℝ) + 255 / 2 ^ 104 := by
  obtain ⟨p0, rest, hp⟩ : ∃ p0 rest, pList num den (ladder num den) = p0 :: rest := by
    cases hc : pList num den (ladder num den) with
    | nil => rw [hc] at hlen; simp at hlen
    | cons a r => exact ⟨a, r, rfl⟩
  rw [hp] at hS hlen ⊢
  have hrl : rest.length = 255 := by simpa using hlen
  have hSz : (0 : ℤ) < (p0 :: rest).sum := by exact_mod_cast hS
  set S : ℤ := (p0 :: rest).sum with hSdef
  set f : ℤ → ℤ := fun x => Int.fdiv (x * 2 ^ 104) S with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hW : weights num den = (2 ^ 104 - (rest.map f).sum) :: rest.map f := by
    simp only [weights, weightsOf, hp, List.drop_one, List.tail_cons]
    rfl
  have hsum : (S : ℝ) = (p0 : ℝ) + ((rest.sum : ℤ) : ℝ) := by
    rw [hSdef, List.sum_cons, Int.cast_add]
  have hSr : (0 : ℝ) < (S : ℝ) := hS
  refine ⟨fun k hk1 hk2 => ?_, ?_, ?_⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hnu : nu num den (k' + 1) = ((f (rest.getD k' 0) : ℤ) : ℝ) / 2 ^ 104 := by
      unfold nu; rw [hW, List.getD_cons_succ, getD_map_zero f hf0]
    rw [hnu, List.getD_cons_succ]
    have hb := fdiv_bounds (rest.getD k' 0) S hSz
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      have : (((rest.getD k' 0 : ℤ) : ℝ) / (S : ℝ) - 1 / 2 ^ 104) * 2 ^ 104 =
          ((rest.getD k' 0 : ℤ) : ℝ) * 2 ^ 104 / (S : ℝ) - 1 := by field_simp
      rw [this]
      exact hb.1
    · rw [div_le_iff₀ (by positivity)]
      have : ((rest.getD k' 0 : ℤ) : ℝ) / (S : ℝ) * 2 ^ 104 =
          ((rest.getD k' 0 : ℤ) : ℝ) * 2 ^ 104 / (S : ℝ) := by ring
      rw [this]
      exact hb.2
  all_goals
    have hnu : nu num den 0 = (2 ^ 104 - (((rest.map f).sum : ℤ) : ℝ)) / 2 ^ 104 := by
      unfold nu; rw [hW, List.getD_cons_zero, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [hnu, List.getD_cons_zero]
    have hb := sum_fdiv_bounds S hSz f (fun x => rfl) rest
    rw [hrl] at hb
    have e1 : (p0 : ℝ) / (S : ℝ) = 1 - ((rest.sum : ℤ) : ℝ) / (S : ℝ) := by
      rw [eq_sub_iff_add_eq, ← add_div, ← hsum, div_self hSr.ne']
    rw [e1]
    have e2 : (1 - ((rest.sum : ℤ) : ℝ) / (S : ℝ)) * 2 ^ 104 =
        2 ^ 104 - ((rest.sum : ℤ) : ℝ) * 2 ^ 104 / (S : ℝ) := by field_simp
  · rw [le_div_iff₀ (by positivity), e2]; linarith [hb.2]
  · rw [div_le_iff₀ (by positivity), add_mul, e2]
    have e3 : (255 : ℝ) / 2 ^ 104 * 2 ^ 104 = 255 := by field_simp
    rw [e3]
    have : ((255 : ℕ) : ℝ) = 255 := by norm_num
    rw [this] at hb
    linarith [hb.1]

end Rime.Lemmas.Sampler.S.Asm

import Rejected.Entropy
import Rejected.NumericCheck
/-! Boxes for one value of w1: the real attempt and the simulated attempt against uniform vectors. -/
open Finset Real
namespace Rejected.Lat
noncomputable section
open Classical Fips

def box (lo hi : ℤ) : Finset (Vec 5) := Fintype.piFinset fun _ => ival q lo hi
def hi6 (w : Vec 6) : Vec 6 := fun j => highBits 261888 (w j)
def fZ (B : ℤ) (z : Vec 5) : Idx 5 → Bool := fun i => decide (B ≤ size (z i))
def fR (r : Vec 6) : Idx 6 → Bool := fun j => decide (261692 ≤ |lowBits 261888 (r j)|)
def D (A : Mat 6 5) : ℝ := Delta (2 * 261888 / 3) (2 * 524288 / 3) (flat A)

theorem hγ : (261888 : ℕ) = (q - 1) / 88 ∨ (261888 : ℕ) = (q - 1) / 32 := Or.inr (by rw [q_val])
theorem mem_box {lo hi : ℤ} {y : Vec 5} : y ∈ box lo hi ↔ ∀ i, y i ∈ ival q lo hi := Fintype.mem_piFinset
theorem eq_decide {b : Bool} {p : Prop} [Decidable p] : b = decide p ↔ (b = true ↔ p) := by cases b <;> simp
theorem decide_eq {b : Bool} {p : Prop} [Decidable p] : decide p = b ↔ (b = true ↔ p) := eq_comm.trans eq_decide

def sh (s : Finset Zq) (v : Zq) : Finset Zq := s.image fun x => x - v
theorem mem_sh {s : Finset Zq} {v x : Zq} : x ∈ sh s v ↔ x + v ∈ s := by
  unfold sh; rw [mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, sub_add_cancel]; exact ha, fun h => ⟨x + v, h, add_sub_cancel_right x v⟩⟩
theorem card_sh (s : Finset Zq) (v : Zq) : (sh s v).card = s.card := card_image_of_injOn fun _ _ _ _ e => sub_left_inj.1 e
theorem ival_sh {s : Finset Zq} (h : IsIval s) (v : Zq) : IsIval (sh s v) := by
  obtain ⟨lo, hi, rfl⟩ := h
  refine ⟨lo - v.valMinAbs, hi - v.valMinAbs, ?_⟩
  ext x
  rw [mem_sh, Cells.mem_ival, Cells.mem_ival]
  constructor
  · rintro ⟨t, a, b, e⟩
    exact ⟨t - v.valMinAbs, by omega, by omega, by rw [Int.cast_sub, ZMod.coe_valMinAbs, ← e, add_sub_cancel_right]⟩
  · rintro ⟨t, a, b, rfl⟩
    exact ⟨t + v.valMinAbs, by omega, by omega, by rw [Int.cast_add, ZMod.coe_valMinAbs]⟩

theorem card_S : ((ival q (-524287) 524288).card : ℝ) = 1048576 := by
  rw [card_ival (by rw [hq]; omega), show ((524288 : ℤ) + 1 - -524287).toNat = 1048576 by omega]; rfl
theorem card_I {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) : ((ival q (-(B - 1)) (B - 1)).card : ℤ) = 2 * B - 1 := by
  rw [card_ival (by rw [hq]; omega)]; omega
theorem cell_len (h : Zq) (hn : (cell 261888 h).Nonempty) : (3 : ℝ) * (2 * 261888 / 3) ≤ (cell 261888 h).card := by
  have : ((2 * 261888 : ℕ) : ℝ) ≤ (cell 261888 h).card := Nat.cast_le.2 ((Cells.cell_spec hγ h).2 hn)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at this; linarith
abbrev pR (h u : Zq) : Finset Zq := Cells.passR 261888 196 h u
theorem pR_sub (h u : Zq) : pR h u ⊆ cell 261888 h := filter_subset _ _
theorem size0 : size (0 : Zq) ≤ 196 := (size_le (x := 0) (y := 0) (by simp)).trans (by simp)
theorem pR_spec (h : Zq) {u : Zq} (hu : size u ≤ 196) : IsIval (pR h u) ∧ (pR h u).card = (pR h 0).card := by
  obtain ⟨m, hm⟩ := Cells.passR_spec hγ (β := 196) (by omega) (by omega) h
  exact ⟨(hm u hu).1, (hm u hu).2.trans (hm 0 size0).2.symm⟩
theorem ev_w (x u h : Zq) (b : Bool) : (highBits 261888 x = h ∧ decide (261692 ≤ |lowBits 261888 (x - u)|) = b) ↔
    x ∈ cell 261888 h ∧ (b = true ↔ x ∉ pR h u) := by
  rw [Cells.mem_cell, decide_eq]
  refine and_congr_right fun e => iff_congr Iff.rfl ?_
  unfold pR Cells.passR
  rw [mem_filter, Cells.mem_cell, and_iff_right e, not_lt, show ((261888 : ℕ) : ℤ) - 196 = 261692 by omega]

def pz (B : ℤ) (β : Idx 5 → Bool) : ℝ := ∏ i, (if β i then (1048576 : ℝ) - (2 * B - 1) else 2 * B - 1) / 1048576
def pw (w : Vec 6) (γ : Idx 6 → Bool) : ℝ :=
  ∏ j, (if γ j then ((cell 261888 (w j)).card : ℝ) - (pR (w j) 0).card else (pR (w j) 0).card) / q
abbrev pZ (B : ℤ) (u : Zq) : Finset Zq := Cells.passZ 524288 (524288 - B) u
theorem mem_pZ {B : ℤ} {u y : Zq} : y ∈ pZ B u ↔ size (y + u) < B := by
  rw [Cells.mem_passZ, sub_sub_cancel]
theorem pZ_sub {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) {u : Zq} (hu : size u ≤ 196) : pZ B u ⊆ ival q (-524287) 524288 :=
  Cells.passZ_sub (γ1 := 524288) (β := 524288 - B) (by omega)
theorem card_pZ {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (u : Zq) : ((pZ B u).card : ℝ) = 2 * B - 1 := by
  have := Cells.card_passZ (γ1 := 524288) (β := 524288 - B) u (by omega) (by omega) (by omega)
  rw [sub_sub_cancel] at this
  exact_mod_cast this
theorem ev_z (B : ℤ) (y a : Vec 5) (β : Idx 5 → Bool) : fZ B (y + a) = β ↔ ∀ i, (β i = true ↔ y i ∉ pZ B (a i)) := by
  rw [funext_iff]
  exact forall_congr' fun i => by unfold fZ; rw [decide_eq, mem_pZ, not_lt]; rfl

theorem flags {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (β : Idx 5 → Bool) :
    prob (box (-524287) 524288) (fun y => fZ B y = β) = pz B β := by
  have h := Boxes.prob_flags (fun _ : Idx 5 => ival q (-524287) 524288) (fun _ => pZ B 0) (fun _ => pZ_sub hB size0) β
  rw [card_S, card_pZ hB] at h
  refine Eq.trans (Cells.prob_congr (by ext y; simp only [mem_box, Fintype.mem_piFinset]) fun y _ => ?_) h
  have := ev_z B y 0 β
  rw [add_zero] at this
  rw [this]
  exact forall_congr' fun i => eq_decide.symm

theorem real_fixed (A : Mat 6 5) {a₁ : Vec 5} {a₂ : Vec 6} (v : Vec 6) (h₁ : ∀ i, size (a₁ i) ≤ 196) (h₂ : ∀ j, size (a₂ j) ≤ 196)
    {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (w : Vec 6) :
    ∑ β : Idx 5 → Bool, ∑ γ : Idx 6 → Bool, |prob (box (-524287) 524288) (fun y => fZ B (y + a₁) = β ∧
        hi6 (app (flat A) y + v) = w ∧ fR (app (flat A) y + v - a₂) = γ) - pz B β * pw w γ|
      ≤ D A * ∏ j, ((cell 261888 (w j)).card : ℝ) / q := by
  have main := boxes (a := 2 * 261888 / 3) (b := 2 * 524288 / 3) (by norm_num) (by norm_num)
    (fun _ : Idx 5 => ival q (-524287) 524288) (fun i => pZ B (a₁ i)) (fun _ => ⟨_, _, rfl⟩) (fun _ => ⟨_, _, rfl⟩)
    (fun i => pZ_sub hB (h₁ i)) (fun _ => by rw [card_S]; norm_num)
    (fun j : Idx 6 => sh (cell 261888 (w j)) (v j)) (fun j => sh (pR (w j) (a₂ j)) (v j))
    (fun j => ival_sh (Cells.cell_spec hγ _).1 _) (fun j => ival_sh (pR_spec _ (h₂ j)).1 _)
    (fun j x hx => mem_sh.2 (pR_sub _ _ (mem_sh.1 hx)))
    (fun j ⟨x, hx⟩ => by rw [card_sh]; exact cell_len _ ⟨_, mem_sh.1 hx⟩) (flat A)
  simp only [card_sh, card_S, card_pZ hB] at main
  refine le_of_eq_of_le ?_ main
  refine sum_congr (by ext; simp only [mem_univ]) fun β _ => sum_congr (by ext; simp only [mem_univ]) fun γ _ => ?_
  have e : pw w γ = ∏ j, (if γ j then ((cell 261888 (w j)).card : ℝ) - (pR (w j) (a₂ j)).card else (pR (w j) (a₂ j)).card) / q :=
    prod_congr rfl fun j _ => by rw [(pR_spec _ (h₂ j)).2]
  rw [e]
  refine congrArg (fun x => |x - _|) (Cells.prob_congr (by ext y; simp only [mem_box, Fintype.mem_piFinset]) fun y _ => ?_)
  rw [ev_z, funext_iff, funext_iff, ← forall_and]
  refine and_congr (forall_congr' fun i => eq_decide.symm) (forall_congr' fun j => ?_)
  rw [eq_decide, mem_sh, mem_sh]
  exact ev_w _ _ _ _

theorem sim_fixed (A : Mat 6 5) (u : Vec 6) {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (w : Vec 6) :
    ∑ γ : Idx 6 → Bool, |prob (box (-(B - 1)) (B - 1)) (fun z => hi6 (app (flat A) z + u) = w ∧ fR (app (flat A) z + u) = γ) - pw w γ|
      ≤ D A * ∏ j, ((cell 261888 (w j)).card : ℝ) / q := by
  have e : ∀ (C R : Finset Zq) (b : Bool), (fun x : Zq => (((if x ∈ Boxes.part C R b then (1 : ℝ) else 0 : ℝ)) : ℂ)) =
      Boxes.fam C R b := fun C R b => by
    funext x; unfold Boxes.fam Boxes.ind
    by_cases hx : x ∈ Boxes.part C R b
    · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
    · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
  have key := Pass.box1 (C := Bool) (a := 2 * 261888 / 3) (b := 2 * 524288 / 3) (by norm_num) (by norm_num)
    (fun _ : Idx 5 => ival q (-(B - 1)) (B - 1)) (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by
      have h : (((ival q (-(B - 1)) (B - 1)).card : ℤ) : ℝ) = ((2 * B - 1 : ℤ) : ℝ) := by rw [card_I hB]
      have h2 : ((261948 : ℤ) : ℝ) ≤ B := Int.cast_le.2 hB.1
      push_cast at h h2
      linarith)
    (fun (j : Idx 6) b x => if x ∈ Boxes.part (cell 261888 (w j)) (pR (w j) 0) b then (1 : ℝ) else 0)
    (fun j => ((cell 261888 (w j)).card : ℝ)) (fun j _ x => by split_ifs <;> norm_num)
    (fun j => by
      refine le_of_eq_of_le ?_ (Boxes.norm_fam_sum2 (pR_sub (w j) 0))
      refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
      rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> norm_num)])
    (fun j => by
      rw [sum_congr rfl fun b _ => congrArg tv (e _ _ b)]
      exact Boxes.tv_fam_le (Cells.cell_spec hγ _).1 (pR_spec _ size0).1 (pR_sub _ _) (by norm_num) (cell_len _))
    (flat A) (-u)
  refine le_of_eq_of_le (sum_congr rfl fun γ _ => ?_) key
  rw [Entropy.avg_ind _ (fun y j => app (flat A) y j - (-u) j) fun j => Boxes.part (cell 261888 (w j)) (pR (w j) 0) (γ j),
    Entropy.avg_ind univ (fun (U : Vec 6) j => U j) fun j => Boxes.part (cell 261888 (w j)) (pR (w j) 0) (γ j), Cells.prob_pi]
  have e2 : pw w γ = ∏ j, ((Boxes.part (cell 261888 (w j)) (pR (w j) 0) (γ j)).card : ℝ) / q :=
    prod_congr rfl fun j _ => by rw [Boxes.card_part (pR_sub _ _)]
  rw [e2]
  refine congrArg (fun x => |x - _|) (Cells.prob_congr rfl fun y _ => ?_)
  rw [funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Boxes.mem_part (pR_sub _ _), eq_decide, Pi.neg_apply, sub_neg_eq_add, ← ev_w, sub_zero]
  rfl
end
end Rejected.Lat

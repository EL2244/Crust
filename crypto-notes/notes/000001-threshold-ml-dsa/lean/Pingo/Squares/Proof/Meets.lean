import Pingo.Squares.Statement.Entries
import Pingo.Squares.Proof.Counts
import Pingo.Scores.Proof.Rounding

/-! # Honest entries meet the equations -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation

theorem shell_spec {ρ : ℤ} (h0 : 0 ≤ ρ) (h1 : ρ < 2 ^ 32) :
    Scores.shell ρ < 16 ∧ (Scores.start (Scores.shell ρ + 1) : ℤ) ≤ ρ ∧ ρ < Scores.start (Scores.shell ρ) := by
  have key : ∀ l < 16, (Scores.start (l + 1) : ℤ) ≤ ρ → ρ < Scores.start l → Scores.shell ρ = l := by
    intro l hl h2 h3
    have anti : ∀ a ≤ 16, ∀ b ≤ a, Scores.start a ≤ Scores.start b := by decide +kernel
    have : {l' ∈ Icc 1 15 | ρ < Scores.start l'} = Icc 1 l := by
      ext k
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        refine ⟨h4, not_lt.1 fun h7 => ?_⟩
        have := anti k (by omega) (l + 1) h7
        omega
      · rintro ⟨h4, h5⟩
        have := anti l (by omega) k h5
        omega
    rw [Scores.shell, this, Nat.card_Icc]; omega
  have ex : ∀ k ≤ 16, (Scores.start k : ℤ) ≤ ρ → ∃ l < 16, (Scores.start (l + 1) : ℤ) ≤ ρ ∧ ρ < Scores.start l := by
    intro k
    induction k with
    | zero => intro _ h; exact absurd h (by simpa [Scores.start] using h1)
    | succ k ih => intro hk h; exact (lt_or_ge ρ (Scores.start k)).elim (fun h' => ⟨k, by omega, h, h'⟩) (ih (by omega))
  obtain ⟨l, hl, h2, h3⟩ := ex 16 le_rfl (by simpa [Scores.start] using h0)
  rw [key l hl h2 h3]; exact ⟨hl, h2, h3⟩

theorem bt_le {r : Row} (h : dev r ≤ 0.17) : r.Bt ≤ 1028700 := by
  have hd := Scores.Proof.delta_mem
  have e : dev r = r.Bt * delta / 2 ^ 14 := by unfold dev varpi; field_simp
  rw [e] at h
  have : (r.Bt : ℝ) ≤ 1028700 := by
    by_contra h1
    nlinarith [not_le.1 h1, hd.1]
  exact_mod_cast this

namespace Secrets
variable {x : Secrets} {r : Row} {P : Public}

theorem rank_mem (x : Secrets) (P : Public) : 0 ≤ x.rank P ∧ x.rank P < 2 ^ 32 :=
  ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

theorem shell_mem (x : Secrets) (P : Public) :
    x.shell P < 16 ∧ (Scores.start (x.shell P + 1) : ℤ) ≤ x.rank P ∧ x.rank P < Scores.start (x.shell P) :=
  shell_spec (x.rank_mem P).1 (x.rank_mem P).2

theorem filled_e (l : Fin 16) : (x.filled r P).e l = if x.shell P = l then 1 else 0 := by
  refine Fin.cases ?_ (fun l => rfl) l
  show 1 - ∑ l : Fin 15, (if x.shell P = l + 1 then (1 : ℤ) else 0) = if x.shell P = 0 then 1 else 0
  have := (x.shell_mem P).1
  generalize x.shell P = k at *
  interval_cases k <;> decide

theorem sum_e (f : ℕ → ℤ) : ∑ l : Fin 16, (x.filled r P).e l * f l = f (x.shell P) := by
  simp only [filled_e]
  rw [sum_eq_single ⟨_, (x.shell_mem P).1⟩ (fun l _ h => by rw [if_neg fun e => h (Fin.ext e.symm), zero_mul]) (by simp)]
  simp

theorem filled_rank : (x.filled r P).rank P = x.rank P := by
  show x.u + P.shift - 2 ^ 32 * ((x.u + P.shift) / 2 ^ 32) = (x.u + P.shift) % ((2 ^ 32 : ℕ) : ℤ)
  push_cast; omega

theorem filled_beta (l : Fin 13) : (x.filled r P).beta l = x.sums l % 2 := by
  show x.sums l - 2 * (x.sums l / 2) = _
  omega

theorem carry_exact (h : P.sent = shown x.n x.mask) : 2 ^ 13 ∣ P.sent.val + x.mask - x.n := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (P.sent.val + x.mask - x.n) (2 ^ 13)).1 (by
    push_cast; rw [ZMod.natCast_zmod_val, h, shown]; ring)
  exact_mod_cast this

theorem filled_score (h : P.sent = shown x.n x.mask) : (x.filled r P).score P = x.n := by
  have := carry_exact h
  unfold Shared.score
  simp only [filled_beta]
  show P.sent.val + x.mask - 2 ^ 13 * ((P.sent.val + x.mask - x.n) / 2 ^ 13) = x.n
  omega

theorem key_sq : ∑ i, x.key r P i ^ 2 = ∑ k, x.kc P k ^ 2 + x.pad r P ^ 2 := by
  rw [Fin.sum_univ_castSucc]; simp only [key, Fin.snoc_castSucc, Fin.snoc_last]

theorem room_le : x.room r P ≤ r.Bt ^ 2 := sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

theorem pad_mem (h : x.Honest r P) : 0 ≤ x.pad r P ∧ x.pad r P ≤ r.Bt ∧ x.pad r P ^ 2 ≤ x.room r P ∧
    x.room r P - x.pad r P ^ 2 ≤ 2 * x.pad r P := by
  have h0 : 0 ≤ x.room r P := sub_nonneg.2 h.room
  have h1 := isqrt_sq_le h0
  refine ⟨isqrt_nonneg _, ?_, h1, sub_isqrt_le h0⟩
  exact abs_le_of_sq_le_sq' (h1.trans room_le) (Int.natCast_nonneg _) |>.2

theorem later_root1 : (fun j => x.later r P (.root1 j)) = scan (4 * x.slack + 1) 20 32 := funext fun _ => rfl
theorem later_root3 : (fun j => x.later r P (.root3 j)) =
    four (4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1) := funext fun _ => rfl
theorem later_root4 : (fun j => x.later r P (.root4 j)) =
    scan (4 * x.radius * (Scores.ends (x.shell P) - x.radius) + 1) 34 34 := funext fun _ => rfl
theorem later_root5 : (fun j => x.later r P (.root5 j)) = scan (4 * (x.room r P - x.pad r P ^ 2) + 1) 24 43 :=
  funext fun _ => rfl
theorem later_root6 : (fun j => x.later r P (.root6 j)) =
    scan (4 * (2 * x.pad r P - x.room r P + x.pad r P ^ 2) + 1) 24 43 := funext fun _ => rfl

theorem roots1 (h : x.Passes r P) : Roots (fun j => x.later r P (.root1 j)) (4 * x.slack + 1) :=
  later_root1 ▸ short_proof.1 _ (by have := h.1; omega) (by have := h.2.1; omega) (by omega)

theorem rank_number (x : Secrets) (P : Public) : 0 ≤ x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) ∧
    4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 ≤ 3 * 2 ^ 62 := by
  obtain ⟨h1, h2, h3⟩ := x.shell_mem P
  obtain ⟨h4, h5⟩ := x.rank_mem P
  refine ⟨mul_nonneg h4 (by omega), ?_⟩
  generalize x.rank P = ρ at *
  rcases Nat.eq_zero_or_pos (x.shell P) with h | h
  · rw [h] at h2 h3 ⊢
    norm_num [Scores.start] at h2 h3 ⊢
    nlinarith
  · have : ∀ l < 16, 0 < l → Scores.start l ≤ 3 * 2 ^ 30 := by decide +kernel
    have h6 : (Scores.start (x.shell P) : ℤ) ≤ 3 * 2 ^ 30 := by exact_mod_cast this _ h1 h
    generalize (Scores.start (x.shell P) : ℤ) = S at *
    nlinarith [sq_nonneg (S - 1 - 2 * ρ)]

theorem roots3 (x : Secrets) (r : Row) (P : Public) :
    Roots (fun j => x.later r P (.root3 j)) (4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1) ∧
    ((∑ j : Fin 3, x.later r P (.root3 j.succ) ^ 2 : ℤ) : ℝ) <
      4 * √((4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 : ℤ) : ℝ) + 4 := by
  obtain ⟨h1, h2⟩ := x.rank_number P
  simp only [congrFun later_root3]
  exact fourSquares_proof _ (by rw [mul_assoc]; omega) (by omega) (by rw [mul_assoc]; omega)

theorem roots4 (h : x.Honest r P) :
    Roots (fun j => x.later r P (.root4 j)) (4 * x.radius * (Scores.ends (x.shell P) - x.radius) + 1) :=
  later_root4 ▸ radii_proof.1 _ (x.shell_mem P).1 _ h.radius.1 h.radius.2

theorem roots5 (hr : dev r ≤ 0.17) (h : x.Honest r P) :
    Roots (fun j => x.later r P (.root5 j)) (4 * (x.room r P - x.pad r P ^ 2) + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := pad_mem h
  have := bt_le hr
  rw [later_root5]
  exact short_proof.2 _ (by omega) (by omega) (by omega)

theorem roots6 (hr : dev r ≤ 0.17) (h : x.Honest r P) :
    Roots (fun j => x.later r P (.root6 j)) (4 * (2 * x.pad r P - x.room r P + x.pad r P ^ 2) + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := pad_mem h
  have := bt_le hr
  rw [later_root6]
  exact short_proof.2 _ (by omega) (by omega) (by omega)

theorem gap_room (h : x.Passes r P) : 0 ≤ (r.theta : ℤ) ^ 2 - x.gap r P ^ 2 :=
  sub_nonneg.2 (sq_le_sq' (abs_le.1 h.2.2).1 (abs_le.1 h.2.2).2)
end Secrets

open Secrets in
theorem meets_proof : Meets := by
  intro r P x hr h hp
  refine ⟨fun ρ => ?_, filled_score h.sent⟩
  have hk : (x.filled r P).key P = x.key r P := rfl
  rcases ρ with _ | _ | _ | _ | _ | _ | _ | _ | l | l
  · exact (roots1 hp).1.symm
  · refine .trans ?_ (x.roots3 r P).1.1.symm
    rw [left, filled_rank, Shared.lastRank, sum_e fun l => Scores.start l - 1, mul_assoc]
  · refine .trans ?_ (roots4 h).1.symm
    rw [left, Shared.lastRadius, sum_e fun l => Scores.ends l, mul_assoc]; rfl
  · refine .trans ?_ (roots5 hr h).1.symm
    rw [left, hk, key_sq, room]; ring
  · refine .trans ?_ (roots6 hr h).1.symm
    rw [left, hk, key_sq, room, show (x.filled r P).later .pad = x.pad r P from rfl]; ring
  · rfl
  · rw [left, right, filled_score h.sent]; rfl
  · exact (restSmall_proof _ (gap_room hp)).1
  · rw [left, right, filled_e]; split_ifs <;> rfl
  · rw [left, right, filled_beta]
    rcases Int.emod_two_eq_zero_or_one (x.sums l) with e | e <;> rw [e] <;> rfl

end Pingo.Squares

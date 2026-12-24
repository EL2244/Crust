import Cost.Proof.Control.Data
import Cost.Proof.Table
import Moulin.Counted.LiftTail
import MoulinMajority.Counted.Witness.Library
import MoulinMajority.Witness.OnBytes.Kit
open Cost Cost.Grid Moulin MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority MeasureTheory
open Cost.Data (code)
open Moulin.Sampler (spread weights)
open MoulinMajority.ByteMove.Wit (plainKem)
variable {G : Setup}

theorem le_spread {ws : List ℕ} {k : ℕ} (h : k ∈ ws) : 13.2 * k ≤ spread 13.2 ws := by
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem (f := fun k : ℕ => (k : ℝ) ^ 2) h)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  positivity
theorem two_le_chain {i k : ℕ} (h : Moulin.P ≤ k) : 2 ≤ Chain.width (i, k) := by
  have k0 : k ≠ 0 := by rintro rfl; simp at h
  have up := le_spread (ws := weights i k) (k := k) (by simp [weights, k0])
  have hk : (Moulin.P : ℝ) ≤ k := by exact_mod_cast h
  rw [Chain.width, le_div_iff₀ (by norm_num)]
  exact ((mul_le_mul_of_nonneg_left hk two_pos.le).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))).trans up
def squares (d : ℕ × ℕ) : ℕ := ((weights d.1 d.2).map (· ^ 2)).sum
theorem dev_sq (d : ℕ × ℕ) : dev d ^ 2 = 13.2 ^ 2 * squares d := by
  have e : ((weights d.1 d.2).map fun k : ℕ => (k : ℝ) ^ 2).sum = squares d := by
    simp only [squares, Nat.cast_list_sum, List.map_map]; congr 1; ext k; simp
  rw [dev, spread, e, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
theorem gaps : let d := [Class.c32.row.d1, Class.c32.row.d2, Class.c128.row.d1, Class.c128.row.d2].getD
    (∀ j < 4, 1 ≤ squares (d j 0)) ∧ ∀ f < 64, 1 ≤ f → ∀ j < 2, squares (d j 0) + 1 ≤ (f + 1) * squares (narrowChain f (d j 0)) := by
  decide +kernel
theorem two_le_width (i : Fin 135) : 2 ≤ width i := by
  have w : (2 : ℝ) ≤ sW := le_trans (by norm_num) (le_spread (ws := weights 13 0) (k := 1) (by decide))
  obtain ⟨i, hi⟩ := i
  unfold width; dsimp only; split_ifs with h0 h5 h9
  · exact w
  · have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact two_le_chain (by norm_num)
  · have g : (1 : ℝ) ≤ _ := Nat.one_le_cast.2 (gaps.1 (i - 5) (by omega))
    refine le_of_sq_le_sq (by rw [dev_sq]; nlinarith) ?_
    unfold dev spread; positivity
  · have g := (Nat.cast_le (α := ℝ)).2 (gaps.2 ((i - 7) / 2) (by omega) (by omega) ((i - 7) % 2) (by omega))
    push_cast at g
    refine Real.le_sqrt_of_sq_le ?_
    rw [dev_sq, dev_sq]; push_cast; nlinarith
def cut (s m : ℝ) : PMF ℤ := (gauss s m).map fun x : ℤ => if |(x : ℝ) - m| ≤ 64 * s then x else ⌊m⌋
theorem cut_near {s : ℝ} (hs : 2 ≤ s) (m : ℝ) : (∀ z ∈ (cut s m).support, |z - m| ≤ 64 * s) ∧
    ∀ S, (gauss s m).toOuterMeasure S ≤ (cut s m).toOuterMeasure S + (1 / 2 ^ 1000 : NNReal) := by
  refine ⟨fun x hx => ?_, fun S => ?_⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    split_ifs with h
    · exact h
    · have := Int.floor_le m; have := Int.lt_floor_add_one m
      rw [abs_le]; constructor <;> linarith
  · rw [cut, PMF.toOuterMeasure_map_apply]
    have sub : S ⊆ ((fun x : ℤ => if |(x : ℝ) - m| ≤ 64 * s then x else ⌊m⌋) ⁻¹' S) ∪ {x | 64 * s < |(x : ℝ) - m|} :=
      fun x hx => by
        by_cases h : |(x : ℝ) - m| ≤ 64 * s
        · left; simp only [Set.mem_preimage, if_pos h]; exact hx
        · right; exact lt_of_not_ge h
    refine ((gauss s m).toOuterMeasure.mono sub).trans ((measure_union_le (μ := (gauss s m).toOuterMeasure) _ _).trans (add_le_add le_rfl ?_))
    refine (tail_le' hs m).trans ((ENNReal.ofReal_le_ofReal (exp_small'.trans ?_)).trans ENNReal.ofReal_coe_nnreal.le)
    push_cast; exact le_rfl
def sampler (v : Val) : PMF ℤ := let p : Fin 135 × ℤ := _root_.Cost.decode v; cut (width p.1) (p.2 / Moulin.P)
theorem samples : Samples sampler (1 / 2 ^ 1000) := fun i u _ => by
  simp only [sampler, decode_faithful]
  exact cut_near (two_le_width i) _

theorem hyps_plain {k : Kit G} (ok : k.Ok) (e : k.K = plainKem) {M B : ℕ}
    (caps : G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + M + B < 2 ^ 256) (home : ∀ j, G.committee j < 2 ^ 256)
    (t : ∀ ρ, G.threshold ρ < 2 ^ 256) : Hyps k sampler ⟨M, B, 1 / 2 ^ 1000⟩ :=
  ⟨ok, le_rfl, samples, caps, home, t, fun s => by
    simp only [e, plainKem, List.length_append, List.length_ofFn, List.length_replicate]; omega⟩
abbrev trio (nb R B Rh N : ℕ) (C : Finset (Fin 3)) : Setup := ⟨3, nb, R, B, Rh, N, C, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
variable {nb R B Rh N m : ℕ} {C : Finset (Fin 3)}
theorem trio_on : (trio nb R B Rh N C).members 0 = univ := by ext j; simp [Setup.members]
abbrev trioKit (nb R B Rh N : ℕ) (C : Finset (Fin 3)) (m : ℕ) : Kit (trio nb R B Rh N C) := ⟨plainKem, id, m⟩
theorem trio_ok (h : #C ≤ 1) : (trioKit nb R B Rh N C m).Ok := by
  have card : #((trio nb R B Rh N C).members 0) = 3 := by rw [trio_on]; exact Finset.card_fin 3
  refine ⟨⟨fun j => ⟨Nat.succ_pos _, by have := j.2; dsimp only at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ hab => Nat.succ_lt_succ hab,
    (card_le_card inter_subset_right).trans (show #C ≤ (3 - 1) / 2 from h), ?_⟩⟩, fun j => ?_, fun _ => rfl, fun y c => by
      simp only [plainKem, List.length_append, List.length_ofFn, List.length_replicate]⟩
  · by_cases hρ : ρ = 0
    · subst hρ; exact .inr ⟨le_rfl, card.ge, by simp [Up.most]⟩
    · left; ext j; simp [Setup.members, Ne.symm hρ]
  · exact le_of_le_of_eq j.2 card.symm
theorem trio_hyps (h : #C ≤ 1) {M B' : ℕ} (caps : nb + R + B + Rh + N + m + M + B' < 2 ^ 255 + 2 ^ 100) :
    Hyps (trioKit nb R B Rh N C m) sampler ⟨M, B', 1 / 2 ^ 1000⟩ :=
  hyps_plain (trio_ok h) rfl (by dsimp only; omega) (fun _ => by norm_num) fun _ => by norm_num
end MoulinMajority.Counted.Witness

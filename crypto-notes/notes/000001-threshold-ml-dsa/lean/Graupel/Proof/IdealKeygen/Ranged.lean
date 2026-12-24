import Common.Tools.Given
import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Tamper.Ranged
open Common Graupel.Proof Graupel.Reshare Graupel.Reshare.Range
/-! # Graupel after the ideal key generation: the premise on the evaluator gives the bounds on phases -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Real Mldsa.LawG.VG Graupel.Proof.Actual
open Graupel.Proof.Two Graupel.Proof.Two.Actual
open Graupel.Tamper (Change Near Short above exact_low)
set_option maxRecDepth 100000
attribute [local irreducible] Short

theorem cut_near {s c γ} (h : γ ∈ (cutGamma s c).support) (k) : |(γ k : ℝ) - gammaCentre s k| ≤ 29 := by
  have m := Up.Sums.Wit.of_each h k
  set a := gammaCentre s k + c.1 k with ha
  have near : |(γ k : ℝ) - a| ≤ 28 := by
    refine given_passes (test := fun z : ℤ => |z - a| ≤ 28) (event_ne_zero_iff.2 ⟨round a, ?_, ?_⟩) m
    · exact (abs_sub_comm _ _).trans_le ((abs_sub_round a).trans (by norm_num))
    · rw [PMF.mem_support_iff, Gauss.gauss_apply two_ne_zero]
      exact (ENNReal.ofReal_pos.2 (div_pos (exp_pos _) (Gauss.theta_pos' two_ne_zero a))).ne'
  have := c.2 k
  rw [abs_le] at *
  constructor <;> linarith
/-- The drawn Γ, after its move, lies within 12,230 of the centre. -/
theorem moved_near {s c γ} (h : γ ∈ (cutGamma s c).support) (d : Near) :
    ∑ k, (((γ + d.1) k : ℤ) - gammaCentre s k) ^ 2 ≤ (12230 : ℝ) ^ 2 := by
  have near : ∑ k, (d.1 k : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2
  have one (k) : (((γ + d.1) k : ℤ) - gammaCentre s k) ^ 2 ≤ 37 * 29 ^ 2 + 37 / 36 * (d.1 k : ℝ) ^ 2 := by
    have := sq_le_sq' (abs_le.1 (cut_near h k)).1 (abs_le.1 (cut_near h k)).2
    rw [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg (36 * ((γ k : ℝ) - gammaCentre s k) - d.1 k)]
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith
/-- A draw gives new halves c0, a new Γ and new seed values, and keeps the other keys. -/
theorem of_draw {c : Choice} {κ κ' : Keys} (h : κ' ∈ (c.draw κ).support) : ∃ b Γ w, Γ ∈ (cutGamma κ.s c.centre).support ∧
    κ' = { κ with table := fill b κ.table, Γ, sk := (κ.sk.1, w) } := by
  obtain ⟨Γ, hΓ, h⟩ := (PMF.mem_support_bind_iff ..).1 h; obtain ⟨w, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; obtain ⟨b', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  exact ⟨_, Γ, w, hΓ, (PMF.mem_support_pure_iff ..).1 h⟩
theorem ranged : Ranged := fun E T N C ε pos right => by
  have base : Range.chance (keys engine) (fun κ => ∃ b Γ w,
      let κ' : Keys := { above κ with table := fill b (above κ).table, Γ, sk := (κ.x.1, w) }
      ∑ k, (Γ k - gammaCentre κ.k.s k) ^ 2 ≤ 12230 ^ 2 ∧ Short κ' ∧ ¬ E.Right κ') ≤ .ofReal ε := by
    rw [← keyGenLaw_below, Range.chance, PMF.toOuterMeasure_map_apply]
    exact right
  have none : Range.chance rowsOk.noise (fun _ => False) = 0 := by simp [Range.chance]
  refine (keys_le (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun _ => False) fun κ h ⟨c, κ', m, d, pass, bad⟩ => ?_).trans
    ((add_le_add base (add_le_add (lanes_long.trans (two_le (b := -194) (by norm_num))) none.le)).trans ?_)
  · obtain ⟨κ'', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨b, Γ, w, near, rfl⟩ := of_draw m'
    by_contra! no
    have pass := of_decide_eq_true pass
    have right := by_contra fun u => no.1 (b.1 + d.sk, b.2 + d.ok) (Γ + d.gamma.1) (w + d.seed) ⟨moved_near near d.gamma, pass, u⟩
    exact bad (exact_low (κ := ⟨(fill b (above κ).table).below, { κ.k with γ := Γ }, (κ.x.1, w), κ.x'⟩) h no.2.1 d pass right)
  · rw [add_zero, ← ENNReal.ofReal_add pos (by positivity)]
end Graupel.IdealKeygen

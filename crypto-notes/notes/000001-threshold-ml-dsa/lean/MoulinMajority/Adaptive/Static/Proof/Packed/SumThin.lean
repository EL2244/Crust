-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.SumThin`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SumAll
open Common Moulin Moulin.Sampler
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof
open Moulin.Sampler (weights w)
open Moulin.Proof.Chain.Dither (squares)
variable {G : Setup}

def ThinChain (d : ℕ × ℕ) : Prop := 1 ≤ d.1 ∧ d.1 ≤ 20 ∧ d.2 ≤ w (d.1 + 1) ∧ Moulin.P ^ 2 ≤ squares d
instance (d) : Decidable (ThinChain d) := by unfold ThinChain; infer_instance
def Thin (r : Row) : Prop := ThinChain r.d1 ∧ ThinChain r.d2
def narrowRow (f : ℕ) : Row := { Class.c32.row with d1 := narrowChain f Class.c32.row.d1, d2 := narrowChain f Class.c32.row.d2 }
theorem thin_narrowRow : ∀ f < 64, 1 ≤ f → Thin (narrowRow f) := by
  have : ∀ f < 64, 1 ≤ f → ThinChain (narrowChain f Class.c32.row.d1) ∧ ThinChain (narrowChain f Class.c32.row.d2) := by decide +kernel
  exact this
theorem thin_row (c : Proof.Class) : Thin c.row := by cases c <;> exact ⟨by decide +kernel, by decide +kernel⟩
theorem Task.narrow_eq {t : Task G} (hG : G.Ok) (ht : t.Ok) : t.roundingRow = narrowRow t.f := by
  obtain ⟨j, hj⟩ := ht.2.1
  have := ((hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))).2.2
  simp only [Task.roundingRow, Setup.roundingRow, this]; rfl
theorem Task.thin {t : Task G} (hG : G.Ok) (ht : t.Ok) : Thin t.roundingRow :=
  Task.narrow_eq hG ht ▸ thin_narrowRow _ (Round.f_range hG ht).2 (Round.f_range hG ht).1
theorem narrowed_le (f : ℕ) (d : ℕ × ℕ) : (narrowChain f d).1 ≤ 20 := by
  simp only [narrowChain]
  generalize hl : List.filter _ (List.range' 1 20) = l
  have all : ∀ x ∈ l, x ≤ 20 := fun x hx => by
    have := List.mem_range'_1.1 (List.mem_filter.1 (hl ▸ hx)).1; omega
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · simp
  · simpa using all x (by simp)
theorem Task.narrow_short (t : Task G) : t.roundingRow.d1.1 ≤ 20 ∧ t.roundingRow.d2.1 ≤ 20 := ⟨narrowed_le .., narrowed_le ..⟩
theorem ThinChain.short {d} (h : ThinChain d) : (weights d.1 d.2).length ≤ 21 := by
  have := h.2.1
  unfold weights; split_ifs <;> simp <;> omega
theorem ThinChain.width {d} (h : ThinChain d) : 0 < Chain.width d ∧ 10 ≤ Chain.width d ^ 2 := by
  have P : (0 : ℝ) < (Moulin.P : ℝ) ^ 2 := by norm_num
  have h' : (Moulin.P : ℝ) ^ 2 ≤ squares d := by exact_mod_cast h.2.2.2
  have sq : 10 ≤ Chain.width d ^ 2 := by rw [Chain.Dither.width_sq, le_div_iff₀ P]; generalize (Moulin.P : ℝ) ^ 2 = X at *; norm_num; linarith
  refine ⟨lt_of_le_of_ne (Chain.Dither.width_nonneg d) fun e => ?_, sq⟩
  rw [← e] at sq; norm_num at sq
open Moulin.Proof.Chain Moulin.Proof.Chain.Dither Shared.Gauss.Numbers in
theorem ThinChain.ga_le {d} (h : ThinChain d) (z : ℤ) :
    Sampler.wide d z ≤ .ofReal chain * (Moulin.P : ENNReal)⁻¹ * .ofReal (dens (Chain.width d) (z / Moulin.P)) := by
  have P : (0 : ℝ) < Moulin.P := by norm_num
  have s : 0 < spread 13.2 (weights d.1 d.2) := (div_pos_iff_of_pos_right P).1 h.width.1
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  refine (Engine.laws.2 d.1 d.2 h.1 h.2.2.1 z).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_right₀ (one _) h.short)
    (pow_le_pow_right₀ (one _) (by have := h.short; omega)) (by positivity) (by positivity))) ((gauss_le s z).trans_eq ?_)
  rw [dens_scale s P, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos P, ENNReal.ofReal_natCast, Chain.width]
open Moulin.Proof.Chain Moulin.Proof.Chain.Dither Shared.Gauss.Numbers in
theorem Thin.dither_le {r : Row} (h : Thin r) (x : Pair) (a : Both Fp) (d : Pair) :
    dither r d ≤ .ofReal (chain ^ 2816) * (unif (Both Fp) (residues r x a d) * Chain.Dither.normal (Chain.width r.d1)
      (Chain.width r.d2) (centre r (blank x a (residues r x a d))) (Chain.Dither.rounded r x a d)) := by
  rw [dither, pair_apply, each_apply, each_apply, unif_pair, Chain.Dither.normal, ENNReal.ofReal_pow chain_pos.le,
    show 2816 = 5 * 256 + 6 * 256 from rfl, ← regroup]
  have one {n : ℕ} {f g : Fin n → ENNReal} {c : ENNReal} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
    (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
  exact mul_le_mul' (one fun k => (h.1.ga_le _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
    (one fun k => (h.2.ga_le _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
end MoulinMajority.Adaptive

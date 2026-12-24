import Pingo.Engine.Witness.Fields
import Pingo.Engine.Proof.Honest
/-! # An honest run can be planned

In a setting where names parse and messages are read from strings, each layout and each choice of known streams has a plan
that fits. At the design's sizes the chance that an honest run fails is below one for each pool with at most nine levels. -/
noncomputable section
namespace Pingo.Engine.Witness
open Common Finset Function Classical Setting
open scoped ENNReal

theorem plan_fits {G : Setting} (h : Full G) (known : G.Table) (L : G.Lay) (ne : L.atts ≠ []) :
    ∃ p : G.Plan, p.Fits ∧ p.known = known ∧ p.L = L := by
  have z : keep L 0 (0 : G.Msg) = 0 := Proof.keep_zero L 0
  refine ⟨⟨known, L, fun _ => Classical.arbitrary _, fun ν => (h.names (L, ν) ne).choose, fun r m =>
    if k : keep L r m = m then (h.strings L r m k).choose else (h.strings L 0 0 z).choose⟩,
    ⟨fun ν => (h.names (L, ν) ne).choose_spec, fun r m k => ?_⟩, rfl, rfl⟩
  simp only [dif_pos k]
  exact (h.strings L r m k).choose_spec

/-- Some path of the honest run ends with all honest signers passed. -/
theorem some_pass {G : Setting} (ok : G.Ok) (good : G.circ.Good) (h : Fintype.card G.F = 2 ^ 256) (p : G.Plan) (fits : p.Fits)
    (few : levels (count p.L) ≤ 9) (hid : G.Table) :
    ∃ r ∈ (lawWith G.real.answer p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none)).support,
      p.Passed (hid.mix p.known) r.1 := by
  by_contra n
  have one := le_mean (lawWith G.real.answer p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none)) (c := 1)
    (g := fun r => ind (¬ p.Passed (hid.mix p.known) r.1)) fun r hr => (ind_pos fun k => n ⟨r, hr, k⟩).ge
  have := one.trans (Proof.passes G ok good p fits hid)
  rw [h, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul] at this
  have : 2 ^ 256 ≤ 15 * levels (count p.L) := by exact_mod_cast this
  have : 2 ^ 8 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

end Pingo.Engine.Witness

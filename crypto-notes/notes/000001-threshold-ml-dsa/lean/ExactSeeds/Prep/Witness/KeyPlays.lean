import ExactSeeds.Prep.Witness.KeyNine
import ExactSeeds.Prep.Proof.KeyHonest
/-! # An honest run among nine holders gives a key, on the engine and on the ideal step -/
noncomputable section
namespace ExactSeeds.Prep.Key.Nine
open Classical Finset Common Key.Design
open SeedEngine (Setting parts residues)
open SeedEngine.Setting (Call Counts real)
open SeedEngine.Proof.Honest
open scoped ENNReal

/-- The calls of an honest run in a class that holds no private reply. -/
theorem run_calls {G : Setting} [G.Chosen] {X : G.Profile} {p : G.Plan} (hP : p.prog.Shape X) {c : G.Call → Bool}
    (hc : ∀ i n x y, c (.aside i n x y) = false) : (p.run X).Calls c (2 + Fintype.card ((s : G.S) × G.Las s) + Fintype.card G.H * 4 +
      (p.prog.last + 1) * ((Fintype.card G.H + 1) * (2 + Fintype.card G.H * parts G.deep))) := by
  refine .bind_le (a := 1) (.call_one _) (fun _ => .bind (inTurn_calls (m := 1) fun l => ?_) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (.call_one _) fun _ =>
    .bind (ask_calls (m := 1) _ fun _ => .call_one _) fun _ => .bind (sends_calls hP (fun _ => .call_one _) _) fun _ =>
    .bind (b := Fintype.card G.H * (Fintype.card G.Place * 0) + (Fintype.card G.H * 1 + Fintype.card G.H * 1))
      (rounds_calls hP ..) fun y => ?_) ?_
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_one _]
  · rcases y with ⟨a, _ | z⟩
    · trivial
    · exact .map (.bind (ask_calls _ fun _ => inTurn_calls fun _ => .ite (.call_zero (hc ..) _) trivial) fun _ =>
        .bind (ask_calls _ fun _ => .call_one _) fun _ => ask_calls _ fun _ => .call_one _)
  · nlinarith [Nat.zero_le (Fintype.card G.H * parts G.deep)]

variable {D : Design} {π : D.Picker} {X : D.setting.Profile} {y : D.Order} {p : D.setting.Plan} (h : Among D π X y p)
  (few : D.times.depth + D.base.top + 1 < 2 ^ 19)
include h few
theorem Among.node : p.prog.nodeChance ≤ 1 / 2 ^ 220 := by
  have each (c) : (((program y).blocks c).length : ℝ≥0∞) * (15 / residues (D.setting.ring c).Λ) ≤ 2 ^ 19 * (15 / 2 ^ 252) := by
    have a : ((program y).blocks c).length ≤ 2 ^ 19 := (h.levels c).trans_le (by omega)
    have b : 2 ^ 252 ≤ residues (D.setting.ring c).Λ :=
      le_trans (by norm_num) (SeedEngine.Proof.least_paired h.paired h.rings c (h.used ▸ mem_univ _))
    gcongr
    exacts [mod_cast a, mod_cast b]
  rw [h.plan]
  refine (sum_le_card_nsmul _ _ _ fun c _ => each c).trans ?_
  rw [card_univ, h.three, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, ENNReal.div_le_iff (by simp) (by simp),
    show (2 : ℝ≥0∞) ^ 252 = 2 ^ 220 * 2 ^ 32 by rw [← pow_add], one_div, ← mul_assoc (_)⁻¹,
    ENNReal.inv_mul_cancel (by simp) (by simp)]
  norm_num
theorem Among.near (nine : Fintype.card D.base.H = 9) (deep : D.base.deep = 19) :
    statDist ((real X).law (p.run X)) ((π.world X).law (p.run X)) < 1 / 2 ^ 120 := by
  have shape : p.prog.Shape X := (h.serves.each _ _ (h.fits.parse p.salt fun _ _ => rfl)).2.2.1
  have calls {c} (hc : ∀ i n x y, c (.aside i n x y) = false) : (p.run X).Calls c (2 ^ 40) := (run_calls shape hc).mono (by
    have a : Fintype.card ((s : D.setting.S) × D.setting.Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
    have b : p.prog.last + 1 ≤ 2 ^ 19 := h.plan ▸ h.last.trans_lt few
    rw [a, show Fintype.card D.setting.H = 9 from nine, show D.setting.deep = 19 from deep]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _).trans (by decide))
  refine Proof.keyAtSize D π X h.ok h.serves _ h.paired h.rings _ _ ⟨2 ^ 40, 2 ^ 40, 2 ^ 40, 2 ^ 40, 1⟩
    ⟨calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, run_names⟩
    ⟨?_, by decide, by decide, by decide, h.width.trans_le (by decide)⟩
  change _ + (2 + (Fintype.card D.base.H + 1) * parts D.base.deep) * _ ≤ _
  rw [nine, deep]
  decide
/-- At the counts of the design, the honest run gives no key with chance at most `2^-68` in both worlds. -/
theorem Among.plays (nine : Fintype.card D.base.H = 9) (deep : D.base.deep = 19) (c : D.c = 6308) (g : D.g = 630) :
    misses X p (real X) ≤ 1 / 2 ^ 68 ∧ misses X p (π.world X) ≤ 1 / 2 ^ 68 := by
  have a := ((Proof.keyPasses D π X h.ok h.serves p h.fits).2 c g).trans (add_le_add_left (h.node few) _)
  have d := (h.near few nine deep).le
  rw [statDist_comm] at d
  have b := ((Coupled.of_statDist d).mean_le' (F := fun r => ind (¬ D.Keyed p r.2.2)) fun _ => ind_le_one _).trans
    (add_le_add_left ((one_mul _).trans_le a) _)
  have e : (1 : ℝ≥0∞) / 2 ^ 220 + 1 / 2 ^ 69 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 68 := by
    have r (n : ℕ) : (1 : ℝ≥0∞) / 2 ^ n = .ofReal (1 / 2 ^ n) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [r, r, r, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨a.trans (le_self_add.trans e), b.trans e⟩
omit h few
/-- **An honest run can be played.** -/
theorem _root_.ExactSeeds.Prep.Witness.keyPlays : Plays := fun expandA => by
  obtain ⟨D, π, X, y, p, h, a, c, g, nine, f, bad, -, deep, few⟩ := tabled expandA (c := 6308) (g := 630) le_rfl le_rfl
  refine ⟨D, π, X, p, h.ok, h.serves, a, nine, f, bad, h.paired, h.rings, h.fits, ?_, h.plays few nine deep c g⟩
  rw [show ({j | p.Honest j} : Finset _) = D.base.corruptᶜ from Finset.ext fun j => by simp [h.honest], card_compl, nine, bad]
end ExactSeeds.Prep.Key.Nine

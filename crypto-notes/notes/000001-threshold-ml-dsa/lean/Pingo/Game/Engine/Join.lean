import Pingo.Game.Engine.Real
import Pingo.Game.Engine.Ideal
import Pingo.Game.Engine.Rare
import Pingo.Game.Engine.Counts
import Pingo.Engine.Main
import Pingo.Statement.Whole
import Pingo.Lasting.Proof.Lines
import Common.Tools.StatDist
/-! The engine can stand in for the functionality. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

theorem setting_ok (hr : Lasting.OnLine Γ.row) (hC : #C ≤ Γ.row.f) (hκ : κ.Fit) : (κ.setting C).Ok := by
  obtain ⟨a, b, -, -, c, -⟩ := hr.small
  exact ⟨one_le_two.trans a, b, c, hC, hκ.2.1, hκ.2.2, fun _ _ _ _ _ _ _ e => Prod.mk.inj (Option.some.inj e)⟩

/-- The join of the two links through Theorem C, for a run `play` and the chances `x` and `y` on both sides. -/
theorem engine_of {play : Play κ C} {x y : ℝ} {N : Budget} (hr : Lasting.OnLine Γ.row) (hC : #C ≤ Γ.row.f) (hκ : κ.Fit)
    (hashes : ∀ x T S, Law.Calls Call.hashes (play x T S) (N.q + N.m)) (draws : ∀ x T S, Law.Calls Call.draws (play x T S) N.n)
    (left : ENNReal.ofReal x ≤ mean ((κ.setting C).real.law (front C play)) fun r => ind (r.1 ∨ r.2.bad)) (pos : 0 ≤ y)
    (right : (mean (((κ.setting C).ideal Γ.circuit.law).law (front C play)) fun r => ind (r.1 ∧ ¬ r.2.bad)) ≤ ENNReal.ofReal y) :
    x ≤ y + N.engine κ C := by
  let G := κ.setting C
  have close := Pingo.Engine.realizes G _ _ (setting_ok hr hC hκ) hr.chain.1 hr.chain.2.1 (by rw [hr.chain.2.2])
  rw [hr.chain.2.2] at close
  replace close := close _ (prune (front C play)) _ _
    (prune_calls (front_calls (fun _ => rfl) hashes)) (prune_calls (front_calls (fun _ => rfl) draws))
  rw [prune_law, prune_law, show Coin.coinLaw Γ.row.nE Γ.row.far = Γ.circuit.law from Eq.symm (by apply Pingo.Engine.Proof.Wires.coin_law)] at close
  have near := (abs_le.1 (abs_mean_sub_le (G.real.law (front C play)) ((G.ideal Γ.circuit.law).law (front C play))
    (φ := fun r => ind (r.1 ∧ ¬ r.2.bad)) fun _ => ind_le_one _)).2
  have top : ∀ {β : Type} (p : PMF β) (E : β → Prop), mean p (fun r => ind (E r)) ≠ ⊤ := fun p E =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
  have ideal : (mean ((G.ideal Γ.circuit.law).law (front C play)) fun r => ind (r.1 ∧ ¬ r.2.bad)).toReal ≤ y :=
    ENNReal.toReal_le_of_le_ofReal pos right
  have bad : (mean (G.real.law (front C play)) fun r => ind r.2.bad).toReal ≤ N.n ^ 2 / 2 ^ 256 + (N.q + N.m) ^ 2 / 2 ^ 512 := by
    have : mean (G.real.law (front C play)) (fun r => ind r.2.bad) ≤ _ := rare _ (Q := N.q + N.m) (N := N.n)
      (fun _ _ _ _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => hashes _ _ _⟩)
      (fun _ _ _ _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => draws _ _ _⟩)
    have c1 : Fintype.card G.Nonce = 2 ^ 256 := by
      rw [show Fintype.card G.Nonce = 256 ^ 32 by simp only [G, Fintype.card_fun, Fintype.card_fin]]; norm_num
    have c2 : Fintype.card G.Dg = 2 ^ 512 := by
      rw [show Fintype.card G.Dg = 256 ^ 64 by simp only [G, Fintype.card_fun, Fintype.card_fin], show 256 = 2 ^ 8 from rfl, ← pow_mul]
    rw [c1, c2] at this
    refine (ENNReal.toReal_mono (by finiteness) this).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.toReal_ofNat]
    rw [Nat.cast_add]
  have real : x ≤ (mean (G.real.law (front C play)) fun r => ind (r.1 ∧ ¬ r.2.bad)).toReal +
      (mean (G.real.law (front C play)) fun r => ind r.2.bad).toReal := by
    rw [← ENNReal.toReal_add (top _ _) (top _ _), ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨top _ _, top _ _⟩)]
    exact left.trans ((mean_mono _ fun _ _ => ind_mono (by tauto)).trans (mean_ind_or_le _ _ _))
  unfold Budget.engine
  push_cast at close ⊢
  linarith
theorem withEngine : WithEngine := fun _ _ _ A _ hr hC hκ hN =>
  engine_of hr hC hκ (played_hashes hN) (played_draws hN) (toReal A) (Env.pr_nonneg _ _) (fromIdeal A)

theorem wholeToKeyOnly_of (u : ToKeyOnly) : WholeToKeyOnly :=
  fun Γ κ C h some deal pass R Z t α α' A N L hp hκ hR hN h2 h12 h2' h28 hL hZ ht hl htl x hx =>
    (withEngine Γ κ C A N hp.row hp.few hκ hN).trans (add_le_add (u Γ C h some deal pass R Z t α α' _ _ L hp hR
      (relayCounts Γ κ C A N hN) h2 h12 h2' h28 hL hZ ht hl htl x hx) le_rfl)

theorem wholeStock_of (u : UnforgeableStock) : WholeStock :=
  fun ρ h tw K C x some R Z t α α' N L row few fit meet apart rate κ A hκ hN h2 h12 h2' h28 hL hZ ht hl htl =>
    (withEngine _ κ C A N row few hκ hN).trans (add_le_add (u ρ h tw K C x some R Z t α α' _ L row few fit meet apart rate _
      (relayCounts _ κ C A N hN) h2 h12 h2' h28 hL hZ ht hl htl) le_rfl)

theorem engineAtCaps : EngineAtCaps := fun Γ κ C N hκ hq hn => by
  have hq' : (N.q + N.m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have hn' : (N.n : ℝ) ≤ 17 * 2 ^ 62 := by exact_mod_cast hn
  refine (engineFigure Γ κ C N hκ (hn.trans (by norm_num))).trans ?_
  calc _ ≤ (2 ^ 128 : ℝ) / 2 ^ 252 + 2 * (2 ^ 128) ^ 2 / 2 ^ 512 + (17 * 2 ^ 62) ^ 2 / 2 ^ 256 := by gcongr
    _ ≤ _ := by rw [show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 from pow_add 2 256 256]; norm_num

theorem wholeInNumbers_of (u : KeyOnlyInNumbers) : WholeInNumbers := by
  intro Γ κ C h some deal pass R Z t A N x hx hp hκ hR hN hl ht y y0 hy
  have T : ∀ r ∈ Coin.rows, r.T ≤ 17 := by decide +kernel
  have k := u Γ C h some deal pass R Z t _ _ x hx hp hR (relayCounts Γ κ C A N hN) hl ht y y0 hy
  have w := withEngine Γ κ C A N hp.row hp.few hκ hN
  have e := fun hq hn => engineAtCaps Γ κ C N hκ hq hn
  have T' := T _ hp.row
  refine ⟨fun c => ?_, fun c => ?_⟩
  · linarith [k.1 c, e c.q (c.n.trans (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans T')))]
  · linarith [k.2 c, e c.q (c.n.trans (Nat.mul_le_mul_right _ T'))]
end Pingo.Game.Engine

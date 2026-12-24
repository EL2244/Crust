import MoulinHelped.Model.Tight
import MoulinHelped.Proof.Blame.Join
import MoulinHelped.Proof.Findings.Union
import MoulinHelped.Proof.Further
import MoulinHelped.Proof.Selection.All
open Common.Hop
noncomputable section
namespace MoulinHelped.Tight
set_option exponentiation.threshold 400
section
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss.Tool
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
theorem kw2 (engine : EarlyOpeningsForPrograms) (ends : Ends) (above : KeyAbove) : KeyConsistent := fun G A ok => by
  have e : (game (G := G) inconsistent).chance A = (lazy Ora.law ((game inconsistent).play A) (fun _ => none) true).toReal := by
    have := chance_on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => inconsistent a z.2) A
    rw [← play_on] at this
    exact this
  set D : ℝ≥0∞ := (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) with hD
  have bound : lazy Ora.law ((game inconsistent).play A) (fun _ => none) true ≤ D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) := by
    by_cases z : G.maxKeys = 0
    · have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
      have := lazy_le Ora.law ((game inconsistent).play A) (pure false) (pure false) 0 D fun g =>
        (fixed_broken_le engine ends above G A ok g (.inl z)).trans (by rw [zero_mul, zero_add]; exact le_add_self)
      rw [if_pos z, add_zero]
      refine this.trans (le_of_eq ?_)
      rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
      simp
    · rw [if_neg z]
      exact Up.rarely _ D fun g good => fixed_broken_le engine ends above G A ok g (.inr good)
  have fin : D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) ≠ ⊤ := by
    split_ifs <;> simp [hD, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have real := ENNReal.toReal_mono fin bound
  rw [← e] at real
  refine real.trans ?_
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  by_cases z : G.maxKeys = 0
  · simp only [z, if_true, add_zero, hD, Nat.cast_zero, zero_mul] at real ⊢
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, add_zero,
      zero_div]
    nlinarith
  · have one : (1 : ℝ) ≤ G.maxKeys := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
    simp only [z, if_false, hD]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith

theorem kw2_holds : KeyConsistent := kw2 earlyOpenings ends (keyAbove_of keySplits handsSplit_holds
    (famJoin (famPlan_of keeps passed planned (kept_of keeps planned firsts_holds enters_holds) parts fronts_holds firsts_holds enters_holds)))
end
section
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup}
theorem odds2 (stops : CheckSound) (ends : Ends) (whole : KeyConsistent) (planned : Planned) (ok : G.Ok) (B : Cheaters G) (n : ℕ)
    (bad : RunSummary G → Prop) (h : ∀ g, ∀ r ∈ B.ends n g, r.2.2.2 = false → ¬ r.2.2.1.BrokenAt g →
      (∃ j, (j, r.1.1) ∈ r.2.2.1.reports) → ¬ bad r.1) : odds B n bad ≤ 2 * (G.maxRuns / 2 ^ 329) + G.maxKeys / 2 ^ 146 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : RunSummary G → State G → X Bool := fun y s => pure (decide (bad y ∧ ∃ j, (j, y.1) ∈ s.reports)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> B.withCoordinator n () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play (B.withCoordinator n)) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    obtain ⟨hU, he⟩ := ends G _ g last (B.withCoordinator n) ok fun _ _ _ => rfl
    let pay : Pay (later G g) (RunSummary G) := fun y s =>
      if s.2 then 0 else if (bad y ∧ ∃ j, (j, y.1) ∈ s.1.reports) ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (B.withCoordinator n ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · exact absurd h2.1.1 (h g r hr (by simpa using h1) h2.2 h2.1.2)
      · rfl
    have stop := stops G _ Task.plan (later G g) pay (B.withCoordinator n ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, (ends G _ g inconsistent A' ok (broken_outer G)).2, zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : bad r.1 ∧ ∃ j, (j, r.1.1) ∈ r.2.2.1.reports <;>
      simp [l, a, b]
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := whole G A' ok
  rw [chance_eq] at w
  rw [zero_mul, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt, hd, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  rw [odds, chance_eq]
  refine this.trans ((add_le_add w le_rfl).trans ?_)
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left half_le nb0
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith

end
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
theorem names2 (stops : CheckSound) (ends : Ends) (whole : KeyConsistent) (planned : Planned) (sure : SelectionSound) : NoHonestBlamed := fun G B n ok =>
  odds2 stops ends whole planned ok B n _ fun g ⟨⟨key, p, l, missed⟩, z⟩ hr kept good told => by
    obtain ⟨-, lived, h⟩ := beside_rule ok (planned G ok) B n g hr kept good told
    obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
      (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
    rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩)
    exacts [e (h1 i hi), h2 e he d, e (h y hy).2]
theorem lasts2 (stops : CheckSound) (ends : Ends) (whole : KeyConsistent) (planned : Planned) (bounded : SelectionBound) : FailedSetsBounded := fun G B n ok =>
  odds2 stops ends whole planned ok B n _ fun g ⟨⟨key, p, l, missed⟩, z⟩ hr kept good told => by
    obtain ⟨ne, lived, h⟩ := beside_rule ok (planned G ok) B n g hr kept good told
    rintro ⟨few, bad⟩
    have big : G.minBatch key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
    obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
      (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
      (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
    rcases bad with e | ⟨z, e⟩
    · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
    · have := h1 z; rw [e] at this; cases this

theorem finds : FailureGivesFinding := fun G B n hG => by
  have hD : (n : ENNReal) * Find.eps ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  refine le_trans (Find.chance_le_of_fixed _ _ _ hD fun g => ?_) (le_of_eq ?_)
  · refine le_trans (le_of_eq (ends G (RunSummary G) g _ (B.withCoordinator n) hG fun _ _ _ => rfl).2) ?_
    refine Find.worth_le Further.findBatch hG (planned G hG) g B n _ fun a s => ?_
    show (PMF.pure _ : PMF Bool) true ≤ _
    by_cases hb : ∃ x ∈ a.2.2.1, ¬ x.2.Nonempty
    · rw [if_pos hb]; exact PMF.coe_le_one _ _
    · rw [if_neg hb]; simp [hb]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), Real.rpow_neg (by norm_num), div_eq_mul_inv]
open Shared.Gauss.Tool in
theorem stored : Stored := fun G A ok => by
  refine (Find.chance_le_of_fixed _ A (G.maxRuns / 2 ^ 336 + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ))) (by finiteness) fun g => ?_).trans ?_
  · obtain ⟨uok, e⟩ := ends G Unit g (fun _ s => pure (decide (Apart s))) A ok (fun _ _ _ => rfl)
    refine e.trans_le ?_
    refine (earlyOpenings G Unit (later G g) _ (A ()) (GameState.init.2, false) ok uok).trans (add_le_add ?_ le_rfl)
    refine le_trans ?_ (handsSplit_holds G g A ok)
    simp only [afterEngine, worth, Hop.val]
    refine avg_le_avg fun r _ => ?_
    have imp : Apart r.2.2.1 → r.2.2.1.Split := fun ⟨of, h⟩ => ⟨of, fun ⟨v, a, _, c⟩ => h ⟨v, a, c⟩⟩
    show (if r.2.2.2 = true then 0 else (PMF.pure (decide (Apart r.2.2.1)) : PMF Bool) true) ≤ payOn g State.Split () r.2.2
    unfold payOn
    by_cases l : r.2.2.2 = true
    · rw [if_pos l]; exact bot_le
    · rw [if_neg l, if_neg l]
      by_cases b : Apart r.2.2.1
      · rw [if_pos (imp b)]; exact PMF.coe_le_one _ _
      · rw [decide_eq_false b]; simp
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
    have h := half_le
    nlinarith
theorem claims : Claims := ⟨kw2_holds, names2 (stops keeps shifts) ends kw2_holds planned sure, finds,
  lasts2 (stops keeps shifts) ends kw2_holds planned bounded, stored⟩
end MoulinHelped.Tight

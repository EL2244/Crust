import MoulinHelped.Fallback.Firm.Proof.Narrow
import MoulinHelped.Fallback.Proof.Blame
/-! Sound findings and the bound on failed sets, for the firm coordinator. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Firm
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common Correct MoulinHelped.Packed MoulinHelped.Fast Common.Hop
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

abbrev endsOf (B : Cheaters G) (n L : ℕ) (g : Oracles) : Set ((RunSummary G × Memory G) × St (later G g)) :=
  (lawWith (step Task.plan (strict G g)) (beside B n L ()) (.empty, GameState.init.2, false)).support
theorem odds_le (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (ok : G.Ok) (B : Cheaters G) (n L : ℕ)
    (bad : RunSummary G → Prop) (h : ∀ g, ∀ r ∈ endsOf B n L g, r.2.2.2 = false → ¬ r.2.2.1.BrokenAt g →
      (∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports) → ¬ bad r.1.1) : odds B n L bad ≤ 2 * (G.maxRuns / 2 ^ 329) + G.maxKeys / 2 ^ 146 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : RunSummary G × Memory G → State G → X Bool := fun y s => pure (decide (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.reports)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> beside B n L () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play (beside B n L)) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    obtain ⟨hU, he⟩ := ends G _ g last (beside B n L) ok fun _ _ _ => rfl
    let pay : Pay (later G g) (RunSummary G × Memory G) := fun y s =>
      if s.2 then 0 else if (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.1.reports) ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (beside B n L ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · exact absurd h2.1.1 (h g r hr (by simpa using h1) h2.2 h2.1.2)
      · rfl
    have stop := stops G _ Task.plan (later G g) pay (beside B n L ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, (ends G _ g inconsistent A' ok (broken_outer G)).2, zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : bad r.1.1 ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports <;>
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

theorem beside_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (B : Cheaters G) (n L : ℕ) (g : Oracles) {r} (hr : r ∈ endsOf B n L g)
    (kept : r.2.2.2 = false) (whole : ¬ r.2.2.1.BrokenAt g) (told : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports) :
    (G.members r.1.1.1.committee).Nonempty ∧ Lived r.1.1.1.committee {} r.1.1.2.2.1 r.1.1.2.1 ∧
      ∀ x ∈ r.1.1.2.2.1, (∀ i ∈ x.1, i ∈ G.members r.1.1.1.committee) ∧ x.2.Sound r.1.1.1.committee G.corrupt (G.corrupt ∪ r.1.1.2.2.2) x.1 := by
  obtain ⟨j, hj⟩ := told
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ r.2.2.1.reports, x.2.keyNo = r.1.1.1.keyNo → r.2.2.1.Consistent (g (.a x.2.rho)) x.2 k :=
    by_contra fun e => whole ⟨_, e⟩
  obtain ⟨-, -, -, u, -, hu⟩ := hk _ hj rfl
  rw [endsOf, beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := L })) {}
      (.empty, GameState.init.2, false) fun y m' z' => Reached g z' ∧ (Bad g y.1 u z' ∨ Lived y.1.committee {} y.2.1.2 y.2.1.1 ∧
        ∀ x ∈ y.2.1.2, (∀ i ∈ x.1, i ∈ G.members y.1.committee) ∧ x.2.Sound y.1.committee G.corrupt (G.corrupt ∪ m'.missed) x.1) := by
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    have hz := reached_steady.free hf start
    refine (gives (life_narrows _ _ _ _ _) (life_rule (p := {}) hG hρ a.key ?_ u n hz
      ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ _)).both reached_steady hz
      fun y m' z' h1 h2 => Gives.pure ⟨h1, h2.imp_right (·.2)⟩
    split_ifs with e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      omega
    · omega
  obtain ⟨hz, h⟩ := Wp.sound B rule B.first y hy
  refine ⟨reached_reports hG hρ hz _ hj, h.resolve_left ?_⟩
  rintro (e | ⟨i, hi, x, hx, e⟩)
  · rw [kept] at e; cases e
  · exact e ((glob hG hρ hz).single i _ _ _ hx (hu.2 i hi))
theorem names_of (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (sure : SelectionSound) : NoHonestBlamed := fun G B n L ok =>
  odds_le stops ends whole planned ok B n L _ fun g ⟨⟨⟨key, p, l, missed⟩, M⟩, z⟩ hr kept good told => by
    obtain ⟨-, lived, h⟩ := beside_rule ok (planned G ok) B n L g hr kept good told
    obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
      (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
    rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩)
    exacts [e (h1 i hi), h2 e he d, e (h y hy).2]
theorem lasts_of (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (bounded : SelectionBound) : FailedSetsBounded := fun G B n L ok =>
  odds_le stops ends whole planned ok B n L _ fun g ⟨⟨⟨key, p, l, missed⟩, M⟩, z⟩ hr kept good told => by
    obtain ⟨ne, lived, h⟩ := beside_rule ok (planned G ok) B n L g hr kept good told
    rintro ⟨few, bad⟩
    have big : G.minBatch key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
    obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
      (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
      (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
    rcases bad with e | ⟨z, e⟩
    · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
    · have := h1 z; rw [e] at this; cases this
theorem noHonestBlamed : NoHonestBlamed := names_of (stops keeps shifts) ends Tight.kw2_holds planned sure
theorem failedSetsBounded : FailedSetsBounded := lasts_of (stops keeps shifts) ends Tight.kw2_holds planned bounded
end MoulinHelped.Fallback.Firm

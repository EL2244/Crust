import MoulinMajority.Live.Packed.Proof.Path
/-! # The chances add up -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.Packed
set_option exponentiation.threshold 600
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal

theorem loads_of {G : Setup} {D : Driver G} {ε : ℝ} (hG : G.Ok) (room : Room G D.committee D.runs 1) (hD : ∀ p, D.request p = none) (hl : D.late = ∅)
    (key : KeyEnds D 1 ε) : fails G D ≤ ε + 2 / 2 ^ (22.88 : ℝ) + 3 * checkError G + G.maxKeys / 2 ^ 146 := by
  have hρ := planned G hG
  set B := faithful D (1 + 1)
  have find := Find.finds_from ends keeps planned G B (1 + 1) hG
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) (Nat.cast_nonneg _)
  have one := chance_le_add (E := fun (o : Output G) z => ¬ (o.1.1.committee = D.committee ∧ Ready (first o.1.1 D.size) o.1.1 z))
    (E₁ := fun (o : Output G) _ => o.1.1.committee ≠ D.committee)
    (E₂ := fun (y : RunSummary G) z => (∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.reports) (network D 1) (Find.modelFrom B (1 + 1)) dt fun g => by
    have tale : avg (lawWith (step Task.plan (strict G g)) (network D 1 ()) (.empty, GameState.init.2, false))
        (fun r => mark1 ((∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports)) ≤
        avg (lawWith (step Task.plan (strict G g)) (Find.modelFrom B (1 + 1) ()) (.empty, GameState.init.2, false))
          fun r => mark1 ((∃ x ∈ r.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1) ∈ r.2.2.1.reports) := by
      refine le_trans ?_ (show avg (lawWith (step Task.plan (strict G g)) (B.lift.withFirstBatches 1 ()) (.empty, GameState.init.2, false))
        (fun r => mark1 ((∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports)) ≤ _ from ?_)
      swap
      · rw [besideT_drop, beside_drop, lawWith_map, lawWith_map, avg_map, avg_map, drop_bind, drop_bind]
        refine ((meanOf_bind _ (fun (y : KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G)) z => mark1 ((∃ x ∈ y.2.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.1.reports)) ..).trans_le
          (avg_le_avg fun r _ => ?_)).trans_eq (meanOf_bind _ (fun (y : KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G)) z => mark1 ((∃ x ∈ y.2.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.1.reports)) ..).symm
        rw [drop_bind, drop_bind, meanOf_bind, meanOf_bind]
        simp only [drop_pure, meanOf_pure]
        simpa only [false_or, meanOf] using early_stop_le _ _ _ 1 _ False _ _ _
      rw [network, Cheaters.withRecords]
      erw [lawWith_bind]
      refine (avg_bind ..).trans_le (avg_le_avg fun y _ => avg_le_of _ _ _ fun r hr => ?_)
      erw [lawWith_bind] at hr
      obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      rw [tail_same _ _ _ hy']
    refine le_trans ?_ (add_le_add (add_le_add le_rfl tale) (Correct.lost_le (g := g) hG (network D 1)))
    rw [Hop.val, ← avg_add', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    by_cases l : r.2.2.2 = true
    · rw [if_pos l]; exact le_add_left (mark1_le _)
    by_cases k : r.1.1.1.committee = D.committee
    · rcases network_ready hD hG hρ hl room hr (by simpa using l) k with h | h
      · rw [mark1_neg (not_not.2 ⟨k, h⟩)]; exact zero_le
      · rw [mark1_pos h]; exact le_add_right (le_add_left (mark1_le _))
    · rw [mark1_pos (P := r.1.1.1.committee ≠ D.committee) k]; exact le_add_right (le_add_right (mark1_le _))
  have k' : (Correct.watched fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance (network D 1) ≤ _ := key
  have f' : (Correct.watched fun (y : RunSummary G) z => pure (decide ((∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.reports))).chance
      (Find.modelFrom B (1 + 1)) ≤ blameError G + ((1 + 1 : ℕ) : ℝ) / 2 ^ (22.88 : ℝ) := by
    refine le_of_eq_of_le (congrArg (fun l => (Correct.watched l).chance (Find.modelFrom B (1 + 1))) (funext₂ fun y z => congrArg pure ?_)) find
    exact decide_eq_decide.2 .rfl
  rw [blameError, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] at f'
  refine le_trans (show fails G D ≤ _ from one) ?_
  linarith
theorem loads : Loads := fun G c K search hG room ne =>
  (loads_of (D := driver c 2048 K search) hG room (fun _ => rfl) rfl (keygen_figure G _ 1 hG room ne rfl)).trans_eq (by ring)
theorem first_at {G : Setup} (all : #(G.members 0) = 25) (t : G.threshold 0 = 17) (key : KeyInfo) (home : key.committee = 0) :
    first key 32 = (.batch (G.members 0) key ⟨32, 5, 17⟩ : Task G) := by
  have len : ((G.members 0).sort (· ≤ ·)).length = 25 := by rw [length_sort, all]
  simp only [first, home, Selector.widen, Setup.f, t, len, List.length_take]
  rw [if_neg (by decide)]
  show Task.batch (List.take 25 _).toFinset key ⟨32, 5, 17⟩ = _
  rw [List.take_of_length_le len.le, sort_toFinset]
theorem end_le : 2 / 2 ^ (22.88 : ℝ) ≤ (2 / (1.84 * 2 ^ 22) : ℝ) := by
  have p : (1.84 * 2 ^ 22 : ℝ) ≤ 2 ^ (22.88 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (22.88 : ℝ)), ← Real.rpow_mul zero_le_two, show (22.88 * (25 : ℕ) : ℝ) = (572 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  gcongr
theorem atCaps : AtCaps := by
  obtain ⟨G, ok, room, -, sz, hn, -, all, t, eight, -⟩ := roomAtCaps
  refine ⟨G, ok, sz, hn, all, t, eight, first_at all t, fun z => ⟨rfl, ?_⟩⟩
  have a := loads G 0 32 z ok ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) room.runCap, room.keyCap, le_trans (by omega) room.batchCap,
    le_trans (by omega) room.attemptCap⟩ (card_pos.1 (by omega))
  have r := ratio_le sz.1 sz.2.1
  have k : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast sz.1
  have c : checkError G ≤ 2 ^ 90 / 2 ^ 329 := div_le_div_of_nonneg_right (by exact_mod_cast sz.2.2.2) (by positivity)
  have p := end_le
  refine a.trans ?_
  calc _ ≤ 2 / (1.84 * 2 ^ 22) + (2 + 1.001) / 2 ^ 90 + 4 * (2 ^ 90 / 2 ^ 329) + (2 ^ 23 / 2 ^ 146 : ℝ) := by gcongr
    _ ≤ _ := by norm_num
end MoulinMajority.Live.Packed

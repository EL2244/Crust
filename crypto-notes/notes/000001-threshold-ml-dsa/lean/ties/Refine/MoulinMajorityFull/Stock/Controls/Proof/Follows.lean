import Refine.MoulinMajorityFull.Stock.Controls.Proof.Refuse
import Refine.MoulinMajorityFull.Witness.Top.StartKeeps
/-! # The translated Signer follows the game, and the program that refuses does not

On the translated Signer a start shows a handle unless a stop comes (Witness.Top.StartLive). So the game beside the code shows
one too, and a program that follows the game cannot refuse each start. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Common Shared.Games Moulin.Proof MoulinMajority TopWitness MeasureTheory
open scoped ENNReal

theorem long_read {G : Setup} (g : Tables) (o : Forgery G) :
    Long g o.read ↔ (o.signature.take 48).length = 48 ∧ Short (g.ora (.h (o.signature.take 48))) := by
  rw [← show (decoded o.signature).ct = o.signature.take 48 by rewrite [decoded, Fips204.sigDecode_form]; rfl]
  show _ ∈ (if (decoded o.signature).ct.length = 48 then {x | Short x} else ∅ : Set Common.Out) ↔ _
  split_ifs with l
  exacts [(and_iff_right l).symm, iff_of_false id fun h => l h.1]
theorem follows (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : Follows N fun G => signerProgram (G := G) E := fun _ k M ok tk reach r d =>
  let ⟨Rel, h0, h1, h2, h3⟩ := keeps_plain k N hw E hE laws ok tk r M reach d
  ⟨Rel, h0, h1, h2, fun _ n w t hist ht ⟨o, e, lost, full⟩ => h3 _ n w t hist ht (e ▸ (lost_read k _ o w lost).resolve_right fun long =>
    full ((long_read _ o).1 long))⟩
theorem transfers_of {N : ℕ} {P : (G : Setup) → Program G} (H : Follows N P) : Transfers N P := fun G k ok tk r A v M reach hv hs => by
  refine (chance_map_le k N (P G) r Forgery.read (win := Defeated k) (fun g o w f => ?_) A).trans
    (transfer_long k N (P G) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _) M (H G k M ok tk reach r)
      (besideProgCombined_sc k _ outEnd (beside_sourced k ok N)) (reading A) v (bounds_reading hv hs) (calls_reading hs))
  by_cases short : (o.signature.take 48).length = 48 ∧ Short (g.ora (.h (o.signature.take 48)))
  · exact .inr ((long_read g o).2 short)
  · exact .inl ⟨o, rfl, f, short⟩
theorem followingBounds : FollowingBounds := fun _ _ H =>
  have t := transfers_of H; ⟨onCode_of t, onStreams_of t, plain_of (onCode_of t)⟩

/-- Against the program that refuses, the start of a key generation never shows a handle. -/
theorem never_shows (N : ℕ) (g : Tables) : (play kitB N (refuses big) g starter).toOuterMeasure {e | e.2.broke = false ∧ Shows e.1} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro e he ⟨-, hS⟩
  simp only [play, starter, distOn, PMF.support_bind, PMF.support_map, PMF.support_pure, Set.mem_iUnion, Set.mem_image,
    Set.mem_singleton_iff] at he
  obtain ⟨s, -, _, ⟨u1, -, rfl⟩, _, ⟨u2, -, rfl⟩, _, ⟨u3, -, rfl⟩, _, ⟨u4, -, rfl⟩, _, ⟨u5, -, rfl⟩, rfl⟩ := he
  have last (u y) (w : World (refuses big) g) (hw : Untouched w) :
      ¬ Shows (TopWitness.mark (World.move kitB N (refuses big) g u (.ask jB1 (.start y) calmB 0) w).1) := by
    simp [World.move, hw.1, Shows, TopWitness.mark]
  refine last _ _ _ (move_blank _ N g _ _ _ (move_blank _ N g _ _ _ (move_blank _ N g _ _ _ (move_blank _ N g _ _ _ ?_)))) hS
  exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
theorem outer_split {β : Type} (p : PMF β) (A B C : Set β) (h : ∀ e, e ∈ A ∨ e ∈ B ∨ e ∈ C) :
    1 ≤ p.toOuterMeasure A + p.toOuterMeasure B + p.toOuterMeasure C :=
  ((PMF.toOuterMeasure_apply_eq_one_iff p _).2 (Set.subset_univ _)).symm.trans_le
    ((measure_mono (μ := p.toOuterMeasure) (t := A ∪ B ∪ C) fun e _ => or_assoc.2 (h e)).trans
      ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)))
theorem outer_apart {β : Type} (p : PMF β) (A B : Set β) (h : Disjoint A B) : p.toOuterMeasure A + p.toOuterMeasure B ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun e => (congrFun (Set.indicator_union_of_disjoint h p) e).symm.trans_le (Set.indicator_le_self _ _ e)
/-- If two programs follow one game, one never shows a handle and the other misses it with chance at most t, then the game stops with
chance at least 1 - t. -/
theorem stops_often {N : ℕ} {r : Rest} {B : Fed big (Named big)} {P : Program big} {win win'} (h : Keeps kitB N (refuses big) r 4 B win)
    (h' : Keeps kitB N P r 4 B win') (d : Drawn) {t : ℝ≥0∞}
    (c : 1 ≤ (play kitB N P (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.broke = false ∧ Shows e.1} + t) :
    1 ≤ t + (B.play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true} := by
  obtain ⟨Rel, h0, h1, h2, -⟩ := h d
  obtain ⟨Rel', h0', h1', h2', -⟩ := h' d
  have a := (lower_at Rel h0 h1 h2 (fun a _ => Shows a) (fun a _ => Shows a) (fun _ _ _ _ _ _ h => h) starter starter_sends).trans_eq
    (never_shows N _)
  have b := lower_at Rel' h0' h1' h2' (fun a _ => ¬ Shows a) (fun a _ => ¬ Shows a) (fun _ _ _ _ _ _ h => h) starter starter_sends
  have e := outer_apart (play kitB N P (Tables.of kitB r d) starter) {e | e.2.broke = false ∧ Shows e.1}
    {e | e.2.broke = false ∧ ¬ Shows e.1} (Set.disjoint_left.2 fun _ x y => y.2 x.2)
  have f := (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top (TopWitness.outer_le_one _ _))).1 (e.trans c)
  refine (outer_split (B.play kitB (Tables.of kitB r d) starter) {e | e.2.2 = false ∧ Shows e.1} {e | e.2.2 = false ∧ ¬ Shows e.1}
    {e | e.2.2 = true} fun e => ?_).trans (add_le_add_left ((add_le_add a (b.trans f)).trans_eq (zero_add _)) _)
  cases h : e.2.2 <;> by_cases s : Shows e.1 <;> simp [h, s]
theorem not_both {f f' : Drawn → ℝ≥0∞} (sum : ∀ d, 1 ≤ f' d + f d) (s : upperE f < 1 / 2) (s' : upperE f' < 1 / 2) : False := by
  obtain ⟨u, hu, le, lt⟩ : ∃ u, Measurable u ∧ f' ≤ u ∧ ∫⁻ d, u d ∂Drawn.dist < 1 / 2 := by
    simpa only [upperE, iInf_lt_iff, exists_prop] using s'
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  have one : (1 : ℝ≥0∞) ≤ upperE (u + f) := le_iInf fun v => le_iInf fun _ => le_iInf fun hv =>
    le_trans (by rw [lintegral_const, measure_univ, mul_one]) (lintegral_mono (f := fun _ => 1) fun d =>
      ((sum d).trans (add_le_add_left (le d) _)).trans (hv d))
  exact absurd ((one.trans (upperE_add hu)).trans_lt (ENNReal.add_lt_add lt s)) (by rw [ENNReal.add_halves]; exact lt_irrefl _)
set_option exponentiation.threshold 1100 in
theorem stops_half : ENNReal.ofReal (stops (Gains.counted 1) 4 + clashes kitB) < 1 / 2 := by
  have h := counted_atS kitB 4 0 (by norm_num) caps_four reach_four (keyClash_kitB.trans (by norm_num))
  rw [pow_zero] at h
  rw [show (1 / 2 : ℝ≥0∞) = .ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (h.trans_lt (by simp only [zpow_neg]; norm_num))
theorem stop_combined (N : ℕ) (r : Rest) : upperE (fun d => ((besideFedCombined kitB (relayPlain kitB N (finEnd (G := big))) outEnd).play kitB
    (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true}) < 1 / 2 := by
  unfold besideFedCombined
  exact lt_of_le_of_lt (stop_boundSC kitB _ (besideProgCombined_sc kitB _ outEnd (beside_sourced kitB kitB_ok N)) r starter (Gains.counted 1) 4
    ((Hop.tools.meets _ _ _ _ _).1 starter 1 starter_calls) starter_sends) stops_half
theorem stop_side (N : ℕ) (r : Rest) :
    upperE (fun d => ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true}) < 1 / 2 := by
  rw [show sideB N = (besideProg kitB (relayPlain kitB N finEnd) outEnd (OnBytes.lost 0)).toFed from rfl]
  exact lt_of_le_of_lt (stops_bound N r) stops_half
theorem refusal_strays (hw : System.Platform.numBits = 64) (N : ℕ) (hN : 2 ≤ N) : ¬ Follows N refuses := fun H =>
  let r : Rest := ⟨0, fun _ => Classical.arbitrary _, 0, 0, 0⟩
  not_both (fun d => stops_often (H big kitB 4 kitB_ok kitB_takes reach_four r)
    (follows hw extOf (fun _ => rfl) topMet.2.1 N big kitB 4 kitB_ok kitB_takes reach_four r) d
    ((split_at N r d (fed_live' big_ok kitB_ok (fun y hy => (kitB_takes.1 y).2 hy) hw
      (partyQParts_sound hw extOf (fun _ => rfl) topMet.2.1) N hN r d reach_four)).trans
      (add_le_add_left (low_at N r (keeps_starter hw N r) d) _))) (stop_combined N r) (stop_side N r)
end Refine.MoulinMajorityFull.Stock.Controls

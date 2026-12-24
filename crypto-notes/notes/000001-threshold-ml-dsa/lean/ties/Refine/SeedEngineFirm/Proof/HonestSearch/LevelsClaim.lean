import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsSide
/-! # The sum of Z gives the value of a true preparer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Track (Sited)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem cells_sum (K : Checks R) {a : Line × List R} (ok : Slots.LineOk v.P a.1) (g : ℕ → R) :
    ((cells C a.1).map fun i => factor C (K, a) i * g i).sum = ∑ i ∈ range a.1.count.val, factor C (K, a) i * g i := by
  unfold cells
  cases e : a.1.dot with
  | none => exact range_sum ..
  | some d =>
    obtain ⟨fit, -, c, -⟩ := ok.2.1 d e
    rw [c, ← over_eq K e fit.2.1, Option.elim_some, flat_sum, range_sum, sum_mul_range, overLanes]
    refine sum_congr rfl fun r hr => ?_
    simp only [mul_sum, List.map_map, range_sum]
    rw [sum_comm]
    refine sum_congr rfl fun o ho => sum_congr rfl fun q hq => ?_
    obtain ⟨-, k1, k2⟩ := lane_of (mem_range.1 hr) (mem_range.1 hq) (mem_range.1 ho)
    simp only [Function.comp, (Dots.split_div (mem_range.1 hq)).1, (Dots.split_div (mem_range.1 hq)).2, factor, e, Option.elim_some, k1, k2, mul_assoc]
theorem line_claim (K : Checks R) (hK : K.basis = C.basis ∧ K.pack = C.pack) {a : Line × List R} (ok : Slots.LineOk v.P a.1) {b} (eb : a.1.slot = some b)
    (hp : ∀ w ∈ a.1.parts.val ++ a.1.form.linear.toList ++ a.1.wire.toList, ∀ i, point C v.toSeen w.val i = entry K a.1 (v.x.points w.val) i)
    (hu : ∀ y i, C.lane a.1.ring y i = entry K a.1 y i) (s : ℕ) :
    termSum C v (lineTerms C v s (K, a)) + (if a.1.slot ≠ none ∧ inSlot s a then replyTerm C v (K, a) else 0) = -smallIn K v.P v.x s a := by
  have on : ∀ w ∈ a.1.parts.val ++ a.1.form.linear.toList ++ a.1.wire.toList, ∀ x, termSum C v (onCells C (K, a) x w) =
      x * ∑ i ∈ range a.1.count.val, factor C (K, a) i * entry K a.1 (v.x.points w.val) i := fun w m x => by
    rw [← cells_sum K ok, termSum, onCells, List.map_map, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun i _ => by simp only [Function.comp, pointOn, hp w m, mul_assoc])
  have own : a.1.dot.elim (linearIn K v.x s a) (fun d => if inSlot s a then overLanes K.basis d K.pack a.2 (plain K v.x a.1) else 0) =
      if inSlot s a then ∑ i ∈ range a.1.count.val, factor C (K, a) i * plain K v.x a.1 i else 0 := by
    cases e : a.1.dot with
    | none => simp only [linearIn, eb, Option.elim_none, factor, e, inSlot, Option.elim_some, beq_iff_eq]
    | some d => rw [Option.elim_some, hK.1, hK.2, over_eq K e (ok.2.1 d e).1.2.1, ← (ok.2.1 d e).2.2.1]
  have parts : termSum C v ((a.1.parts.val.filter fun w => (node v.P w.val).slot.val = s).flatMap (onCells C (K, a) (-1))) = -partsIn K v.P v.x s a := by
    rw [termSum_flat, sum_filter', partsIn, List.sum_neg, List.map_map]
    refine congrArg _ (List.map_congr_left fun w m => ?_)
    have d : a.1.dot = none := by
      by_contra c; obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 c; simp [(ok.2.1 d e).2.2.2.2.2.1] at m
    by_cases c : (node v.P w.val).slot.val = s <;> simp [c, on w (by simp [m]), factor, d]
  rw [lineTerms, if_neg (by simp [eb]), termSum_append, parts, smallIn, own]
  by_cases c : inSlot s a
  · simp only [c, eb, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true, termSum_append, termSum_flat, replyTerm, plain, hu, mul_sub, sum_sub_distrib]
    rw [List.map_congr_left fun w m => on w (by simp [m]) _, List.map_congr_left (l := a.1.wire.toList) fun w m => on w (by simp [m]) _]
    cases a.1.form.linear <;> cases a.1.wire <;> cases a.1.public <;> simp [cells_sum K ok] <;> ring
  · simp [c, termSum]
variable (h : Honestly C I v len o log)
include h
/-- **The sum of Z** gives its value before the first level. -/
theorem claim_true (h0 : v.t.blocks.val ≠ []) {s} (hs : s < v.P.terms.slots.val) :
    o.replay.first.getD s 0 = whole C v o (claim C v s) + (claim C v s).constant := by
  have e : claim C v s = ⟨(lines C v).flatMap (lineTerms C v s),
      (((lines C v).filter fun l => l.2.1.slot ≠ none ∧ inSlot s l.2).map (replyTerm C v)).sum⟩ := rfl
  rw [((replay_stage h.faithful).1 s hs).1, whole_lanes, e, termSum_flat, sum_filter', ← List.sum_map_add, lines_split]
  · simp only [Slots.claim, List.map_append, List.sum_append, List.map_map, neg_add, List.sum_neg, decide_eq_true_eq]
    congr 1 <;> refine congrArg _ (List.map_congr_left fun a m => Eq.symm ?_)
    · obtain ⟨-, r, ok, -, ⟨b, eb, f⟩, t, -⟩ := h.small_line m
      have k := ok.2.2.2
      rw [eb] at k
      refine (line_claim (C.on a.1) ⟨rfl, rfl⟩ ok eb (fun w mw i => ?_) (fun y i => by
        rw [Dead.lane, if_neg (h.laws.narrow _ r).1, entry, if_pos (show a.1.ring = (C.on a.1).small from rfl)]; rfl) s).trans (by
        simp only [Function.comp, Slots.smallAt, Slots.InRows, h0, false_and, if_false])
      simp only [List.mem_append, Option.mem_toList] at mw
      rcases mw with (mw | mw) | mw
      · exact small_point h m (ok.2.2.1 w mw).1 (t _ (by simp [nats]; exact .inr (.inl ⟨w, mw, rfl⟩))) i
      · have : w.val ∈ formWires a.1.form := List.mem_append_right _ (by simp [show a.1.form.linear = some w from mw])
        exact small_point h m (f.2.2 _ this) (t _ (by simp [this])) i
      · exact small_point h m (k.2.2.2.1 w mw) (t _ (by simp [nats, show a.1.wire = some w from mw])) i
    · obtain ⟨r, ok, d, p, t⟩ := h.whole_line m
      have k := ok.2.2.2
      cases eb : a.1.slot with
      | some b =>
        rw [eb] at k
        refine (line_claim C.toChecks ⟨rfl, rfl⟩ ok eb (fun w mw i => ?_) (fun y i => by
          rw [Dead.lane, if_pos (r ▸ h.laws.shape.2.2.2.2.2.2.2.1), entry, if_neg (r ▸ h.laws.unshifted.1.symm)]) s).trans (by
          simp [smallIn, partsIn, p, d])
        simp only [p, List.nil_append, List.mem_append, Option.mem_toList] at mw
        rcases mw with mw | mw
        · have : w.val ∈ formWires a.1.form := List.mem_append_right _ (by simp [show a.1.form.linear = some w from mw])
          exact whole_point h r (k.2.1.2.2 _ this) (t _ (by simp [this])) i
        · exact whole_point h r (k.2.2.2.1 w mw) (t _ (by simp [nats, show a.1.wire = some w from mw])) i
      | none =>
        rw [eb] at k
        obtain ⟨-, -, -, k4, k5, w, ew, hw⟩ := k
        have ew : a.1.form.linear = some w := ew
        have : w.val ∈ formWires a.1.form := List.mem_append_right _ (by simp [ew])
        simp [lineTerms, eb, ew, termSum, pointOn, whole_point h r hw (t _ (by simp [this])), linearIn, plain, k4, k5, rowWeight,
          show a.1.ring ≠ C.small from r ▸ h.laws.unshifted.1.symm]
  · intro t m
    obtain ⟨l, -, m⟩ := List.mem_flatMap.1 m
    have on : ∀ (x : R) (u : List Wire), t ∈ u.flatMap (onCells C l x) → ∃ w i, t.1 = .lane w i := fun x u k => by
      obtain ⟨_, -, k⟩ := List.mem_flatMap.1 k; obtain ⟨_, -, rfl⟩ := List.mem_map.1 k; exact ⟨_, _, rfl⟩
    change t ∈ lineTerms C v s l at m
    unfold lineTerms at m
    split at m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl⟩
    · rcases List.mem_append.1 m with m | m
      · exact on _ _ m
      · split at m
        exacts [(List.mem_append.1 m).elim (on _ _) (on _ _), nomatch m]

end Refine.SeedEngineFirm.Dispute

import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsClaim

/-! # The true answer on the levels keeps their identities -/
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

theorem flat_getD {α : Type} (F : α → List R) : ∀ (l : List α) (k : ℕ) (hk : k < l.length) (j : ℕ), j < (F l[k]).length →
    (l.flatMap F).getD (((l.take k).map fun a => (F a).length).sum + j) 0 = (F l[k]).getD j 0
  | a :: l, 0, _, j, hj => by simpa using List.getD_append _ _ _ _ hj
  | a :: l, k + 1, hk, j, hj => by
    rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_append_right _ _ _ _ (by omega), add_assoc, Nat.add_sub_cancel_left]
    exact flat_getD F l k (by simpa using hk) j hj
theorem sum_slots {α : Type} (l : List α) (f : α → ℕ) (g : α → R) {n : ℕ} (h : ∀ a ∈ l, f a < n) :
    ∑ s ∈ range n, ((l.filter (f · = s)).map g).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [sum_filter', List.map_cons, List.sum_cons, sum_add_distrib, decide_eq_true_eq] at ih ⊢
    rw [ih fun b m => h b (.tail _ m), sum_ite_eq, if_pos (mem_range.2 (h a (.head _)))]
theorem next_z (p : Check.Parts R) (b : ℕ) (apart : Bool) (kept : List R) (z : R) : (p.next C.toChecks b apart kept z).z =
    lag C.nodes (2 * b - 1) 0 z * (p.z - ∑ m ∈ range (b - 1), kept.getD m 0) + ∑ m ∈ range (2 * b - 2), lag C.nodes (2 * b - 1) (m + 1) z * kept.getD m 0 := by
  cases apart <;> simp only [next_joined, next_apart, nextZ, sum_Ico_eq_sum_range, Nat.add_sub_cancel, show 2 * b - 1 - 1 = 2 * b - 2 by omega, add_comm 1]
variable (h : Honestly C I v len o log)
include h
theorem level_place {l} (hl : l < v.t.levels.val.length) : let p := v.t.levels.val[l]; let n := 2 * Slots.blocks v.t l - 2
    (nats v.t.levels.val)[l]! = p.val ∧ (step v.P p.val).count.val = n ∧ 2 ≤ Slots.blocks v.t l ∧ Slots.blocks v.t l ≤ 8 ∧
    ∃ a, (step v.P p.val).mask = some a ∧ ∀ m, (keptIn C v l).getD m 0 = point C v.toSeen a.val m + (replyTo C v p.val).getD m 0 := by
  have e : (nats v.t.levels.val)[l]! = (v.t.levels.val[l]).val := by rw [getElem!_pos (nats v.t.levels.val) l (by simpa using hl)]; simp [nats]
  have hb : l < (nats v.t.blocks.val).length := by simpa [← h.ht.levels.1] using hl
  obtain ⟨k1, -, -, ⟨a, ea, wa⟩, u, eu, -⟩ := h.test.places.1 l hl
  obtain ⟨-, w, ew, ww⟩ := h.ht.levels.2 l (h.ht.levels.1 ▸ hl)
  have t := h.faithful.there.2 l hl
  have b := h.ht.counts.2.1 _ (List.getElem_mem hb)
  rw [← getElem!_pos (nats v.t.blocks.val) l hb] at b
  have wh := h.laws.shape.2.2.2.2.2.2.2.1
  unfold Slots.KeptThere at t
  unfold keptIn
  rw [e] at k1 ea eu ew t ⊢
  refine ⟨rfl, k1.2.2.2, b.1, b.2, a, ea, fun m => ?_⟩
  have g := h.faithful.points.2.2.2 (a.val, w.val, u.val) (List.mem_flatMap.2 ⟨step v.P _, by
    rw [step, getElem!_pos v.P.steps.val _ k1.1]; exact List.getElem_mem _, by
    simp [masked, Option.mem_def.1 ea, Option.mem_def.1 ew, Option.mem_def.1 eu]⟩) m
  simp only [keptAt, Option.mem_def.1 ew, Option.elim_some] at t ⊢
  simp only [point_there t, ww.2.1, wa.2.1, Dead.lane, if_pos wh] at g
  rw [g, replyTo, shownAt, Option.mem_def.1 eu]; rfl
/-- The entries of the true answer. -/
theorem levels_cells : let c := onLevels C v o; let n := v.t.lasts.val.length; let k := v.P.terms.slots.val
    c.length = nodeAt v v.t.levels.val.length 0 ∧ (∀ a ∈ v.t.lasts.val.zipIdx, c.getD a.2 0 = o.replay.y.getD a.1.slot.val 0) ∧
    (∀ s < k, c.getD (n + s) 0 = o.replay.first.getD s 0) ∧ c.getD (n + k) 0 = term C v o (0, (rows v).length) ∧
    ∀ l (hl : l < v.t.levels.val.length), ∀ m < 2 * Slots.blocks v.t l - 2,
      c.getD (nodeAt v l m) 0 = (step v.P v.t.levels.val[l].val).mask.elim 0 (point C v.toSeen ·.val m) ∧
      c.getD (nodeAt v l m + 1) 0 = (o.replay.levels.getD l []).getD m 0 * (factors C v o).getD 0 0 := by
  have lf := (replay_stage h.faithful).2.1
  let F (p : Usize × ℕ) : List R := (List.range (step v.P p.1.val).count.val).flatMap fun m =>
    ((step v.P p.1.val).mask.toList.map fun a => point C v.toSeen a.val m) ++ [(o.replay.levels.getD p.2 []).getD m 0 * (factors C v o).getD 0 0]
  have e : onLevels C v o = v.t.lasts.val.map (o.replay.y.getD ·.slot.val 0) ++ o.replay.first ++ [term C v o (0, (rows v).length)] ++
    v.t.levels.val.zipIdx.flatMap F := by simp [onLevels, F]
  have len : ∀ l ≤ v.t.levels.val.length, ((v.t.levels.val.zipIdx.take l).map fun a => (F a).length) = ((nats v.t.blocks.val).take l).map (4 * · - 4) :=
    fun l hl => List.ext_getElem (by simp [h.ht.levels.1]) fun i h1 h2 => by
      have hi : i < v.t.levels.val.length := by simp at h1; omega
      obtain ⟨-, k1, k2, -, a, ea, -⟩ := level_place h hi
      have : Slots.blocks v.t i = (nats v.t.blocks.val)[i]'(by simpa [← h.ht.levels.1] using hi) := getElem!_pos (nats v.t.blocks.val) i _
      simp [F, ea, k1, List.length_flatMap, ← this]; omega
  simp only [e]
  refine ⟨?_, fun a m => ?_, fun s hs => ?_, ?_, fun l hl m hm => ?_⟩
  · have := len _ le_rfl
    rw [List.take_of_length_le (by simp)] at this
    simp [List.length_flatMap, this, nodeAt, lf]; omega
  · obtain ⟨h1, h2⟩ := List.mem_zipIdx' m
    rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map, ← h2]
  · rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega)]; simp
  · rw [List.getD_append _ _ _ _ (by simp [lf]), List.getD_append_right _ _ _ _ (by simp [lf])]; simp [lf]
  · obtain ⟨-, k1, -, -, a, ea, -⟩ := level_place h hl
    have two : ∀ j < 2, (v.t.lasts.val.map (o.replay.y.getD ·.slot.val 0) ++ o.replay.first ++ [term C v o (0, (rows v).length)] ++
        v.t.levels.val.zipIdx.flatMap F).getD (nodeAt v l m + j) 0 =
        [point C v.toSeen a.val m, (o.replay.levels.getD l []).getD m 0 * (factors C v o).getD 0 0].getD j 0 := fun j hj => by
      have in1 := flat_getD (fun m => [point C v.toSeen a.val m, (o.replay.levels.getD l []).getD m 0 * (factors C v o).getD 0 0])
        (List.range (2 * Slots.blocks v.t l - 2)) m (by simpa using hm) j (by simpa using hj)
      have in2 := flat_getD F v.t.levels.val.zipIdx l (by simpa using hl) (2 * m + j) (by simp [F, ea, k1, List.length_flatMap]; omega)
      rw [List.getD_append_right _ _ _ _ (by simp [nodeAt, lf]; omega), show nodeAt v l m + j - _ = ((v.t.levels.val.zipIdx.take l).map fun a => (F a).length).sum + (2 * m + j) by
        rw [len l hl.le]; simp [nodeAt, lf]; omega, in2]
      simpa [F, ea, k1, min_eq_left hm.le, mul_comm] using in1
    exact ⟨by simpa [ea] using two 0 (by omega), two 1 (by omega)⟩
theorem factors_weights (h0 : v.t.levels.val ≠ []) {s} (hs : s < v.P.terms.slots.val) :
    (factors C v o).getD s 0 = C.weight v.P.terms (preparers v.P) o.me s := by rw [factors, getD_range_map, if_pos hs, if_neg h0, mul_one]
theorem stage_dvd (s : ℕ) : ∀ l, C.pack ∣ (stage C v s l).xs.length
  | 0 => Honest.Track.pack_dvd ..
  | l + 1 => by simp only [stage]; cases (v.t.split && l == 0) <;> simp [next_joined, next_apart, Check.Parts.near]
/-- The chain on the true answer follows the claims of all slots. -/
theorem chain_true (h0 : v.t.levels.val ≠ []) : ∀ l ≤ v.t.levels.val.length, let y := chain C v (factors C v o) (onLevels C v o) l
    y.1 = ∑ s ∈ range v.P.terms.slots.val, (factors C v o).getD s 0 * ((stage C v s l).error C.toChecks + (stage C v s l).z) ∧
      ∀ s < v.P.terms.slots.val, y.2 s = (stage C v s l).z
  | 0, _ => by
    obtain ⟨-, -, c2, c3, -⟩ := levels_cells h
    have z := fun s hs => (c2 s hs).trans ((replay_stage h.faithful).1 s hs).1
    refine ⟨?_, z⟩
    simp only [chain, c3, rows_true h, stage, mul_add, sum_add_distrib, add_right_inj]
    exact sum_congr rfl fun s hs => by rw [z s (mem_range.1 hs)]
  | l + 1, hl => by
    obtain ⟨a, b⟩ := chain_true h0 l (by omega)
    obtain ⟨_, _, S⟩ := h.sited
    obtain ⟨e, -, b2, b8, mask, em, kept⟩ := level_place h hl
    have cell := (levels_cells h).2.2.2.2 l hl
    have s0 : 0 < v.P.terms.slots.val := h.ht.plan.1.2.2.2.2.1
    have wide : v.P.parties.wide.val = preparers v.P := congrArg (·.val) h.facts.plan.2.2.2.2.2.senders.2.2.2.1
    have g : ∀ m < 2 * Slots.blocks v.t l - 2, (onLevels C v o).getD (nodeAt v l m + 1) 0 = ∑ s ∈ range v.P.terms.slots.val,
        (factors C v o).getD s 0 * ((stage C v s l).values C.toChecks (Slots.blocks v.t l)).getD m 0 := fun m hm => by
      rw [(cell m hm).2, (replay_stage h.faithful).2.2.1 l hl m hm, wide, factors_weights h h0 s0, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [factors_weights h h0 (mem_range.1 hs), mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (Honest.Track.unit_first S h.ht h.faithful.keys.1)]; ring
    simp only [chain, stage]
    refine ⟨?_, fun s hs => ?_⟩
    · rw [a, sum_congr rfl fun m hm => g m (by have := mem_range.1 hm; omega), sum_congr (s₁ := range (2 * Slots.blocks v.t l - 2)) rfl fun m hm => by
        rw [g m (mem_range.1 hm)]]
      simp only [mul_sum, mul_sub]
      rw [sum_comm (s := range (Slots.blocks v.t l - 1)), sum_comm (s := range (2 * Slots.blocks v.t l - 2)), ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [Honest.Track.next_error S _ (by omega) b8 (stage_dvd h s l), next_z]
      simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel, show 2 * Slots.blocks v.t l - 1 - 1 = 2 * Slots.blocks v.t l - 2 by omega, add_comm 1,
        mul_sub, mul_add, sum_sub_distrib, mul_sum, mul_left_comm ((factors C v o).getD s 0)]
      ring
    · rw [next_z]
      split
      · next z =>
        subst z
        have k : ∀ m < 2 * Slots.blocks v.t l - 2, (onLevels C v o).getD (nodeAt v l m) 0 + (replyTo C v (nats v.t.levels.val)[l]!).getD m 0 =
            (keptIn C v l).getD m 0 := fun m hm => by rw [(cell m hm).1, em, kept, e]; rfl
        rw [b 0 hs, sum_congr rfl fun m hm => k m (by have := mem_range.1 hm; omega),
          sum_congr (s₁ := range (2 * Slots.blocks v.t l - 2)) rfl fun m hm => by rw [k m (mem_range.1 hm)]]
      · simp [b s hs]
/-- **The true answer keeps the identities of the levels.** -/
theorem keeps_true (h0 : v.t.levels.val ≠ []) {left sums j} (hf : W.factors.getD j [] = factors C v o)
    (hl : ∀ a ∈ v.t.lasts.val.zipIdx, cell left a.2 j = o.replay.x.getD a.1.slot.val 0)
    (hr : ∀ s < v.P.terms.slots.val, v.t.rows.val.getD s none ≠ none → cell sums s j = o.replay.rows.getD s 0) :
    Keeps C v W left sums (onLevels C v o) j := by
  obtain ⟨a, b⟩ := chain_true h h0 _ le_rfl
  have c1 := (levels_cells h).2.1
  have b0 : v.t.blocks.val ≠ [] := fun e => h0 (List.eq_nil_of_length_eq_zero (by rw [h.ht.levels.1, e]; rfl))
  have fst {α : Type} (l : List α) (p : α → Bool) (g : α → R) : ((l.zipIdx.filter (p ·.1)).map (g ·.1)).sum = ((l.filter p).map g).sum := by
    rw [sum_filter', sum_filter']; conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
    rfl
  unfold Keeps
  rw [hf]
  refine ⟨?_, fun s hs => (Classical.em _).imp_right fun k => ?_⟩
  · rw [a, List.map_congr_left (g := fun a => (factors C v o).getD a.1.slot.val 0 * o.replay.x.getD a.1.slot.val 0 * o.replay.y.getD a.1.slot.val 0)
      fun a m => by rw [hl a m, c1 a m]]
    have := fst v.t.lasts.val (fun _ => true) fun a => (factors C v o).getD a.slot.val 0 * o.replay.x.getD a.slot.val 0 * o.replay.y.getD a.slot.val 0
    simp only [List.filter_true] at this
    rw [this, ← sum_slots _ (·.slot.val) _ fun a m => (h.ht.lasts.2.2.2 a m).1]
    refine sum_congr rfl fun s hs => ?_
    rw [error_eq _ (stage_dvd h s _), sub_add_cancel]
    change _ = ((Slots.lastsIn v.t s).map _).sum
    cases e : Slots.lastsIn v.t s with
    | nil => simp [stage_none h b0 e _ le_rfl, dot]
    | cons a _ =>
      have m : a ∈ Slots.lastsIn v.t s := e ▸ .head _
      obtain ⟨m', rfl⟩ : a ∈ v.t.lasts.val ∧ a.slot.val = s := by simpa [Slots.lastsIn] using m
      obtain ⟨k1, k2⟩ := stage_last h m'
      obtain ⟨-, x, y, -⟩ := (replay_stage h.faithful).1 _ (mem_range.1 hs)
      rw [← e, lasts_in h m', k1, dot_getD (stage C v _ _).xw _ (n := 1) (by omega)]
      simp only [List.map_singleton, List.sum_singleton, x, y, dot, List.zipWith_nil_left, List.sum_nil, zero_add, sum_range_one, mul_assoc]
  · rw [hr s hs k, ((replay_stage h.faithful).1 s hs).2.2.2, b s hs]
    split
    · next e =>
      obtain ⟨k1, k2⟩ := stage_none h b0 (s := s) (by simp [Slots.lastsIn, e]) _ le_rfl
      simp [error_eq _ (stage_dvd h s _), k1, k2, e, dot]
    · congr 1
      rw [List.map_congr_left (l := List.filter _ _) (g := fun a => Slots.opened C.toField v.P v.x a.1 * o.replay.y.getD a.1.slot.val 0) fun a m => by
        rw [c1 a (List.mem_filter.1 m).1], fst v.t.lasts.val (·.slot.val = s) fun a => Slots.opened C.toField v.P v.x a * o.replay.y.getD a.slot.val 0]
      refine congrArg _ (List.map_congr_left fun a m => ?_)
      obtain ⟨m', rfl⟩ : a ∈ v.t.lasts.val ∧ a.slot.val = s := by simpa [Slots.lastsIn] using m
      rw [(first_entry _ (stage_last h m').1).2, ((replay_stage h.faithful).1 _ hs).2.2.1]

end Refine.SeedEngineFirm.Dispute

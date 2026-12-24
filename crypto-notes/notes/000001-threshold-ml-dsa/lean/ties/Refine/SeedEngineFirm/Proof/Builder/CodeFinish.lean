import Refine.SeedEngineFirm.Proof.Builder.CodeEnd
/-! # finish on a firm program -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Build (opening ServeOnce)
open Full (link formed)
open Full.Code (Keep)
variable [M : Mode]

/-- The program before the round of the weights. -/
def linked (c : Program) : Program := if c.plan.ties.val ≠ [] then link c else c
theorem linked_eq (W : Words64) (h : Firm c n) (hn : n ≤ 2 ^ 31) :
    (if decide (c.plan.ties.val = []) = true then ok c else Program.add_link c) = ok (linked c) ∧ Keep c (linked c) (n + 2 ^ 20) ∧
      (c.plan.link = none → 2 * (dealers (linked c).plan).length ≤ (linked c).plan.lines.val.length) := by
  unfold linked
  by_cases e : c.plan.ties.val = []
  · rw [if_neg (not_not.2 e), if_pos (decide_eq_true e)]
    exact ⟨rfl, (Keep.refl h).mono (by omega) (by omega), fun x => by simp [dealers, x]⟩
  · obtain ⟨a, b, d⟩ := Full.Code.addLink_eq W h hn
    rw [if_pos e, if_neg (by simpa using e)]
    exact ⟨a, b, fun _ => d⟩
theorem finish_eq (W : Words64) (hm : M.firm = true) (hs : Firm c n) (hn : n + 2 ^ 24 < 2 ^ 31) (hides : c.hides = false)
    (rd : c.refused = false → c.plan.run = false → Ready c ∧ c.plan.link = none) :
    Program.finish c = ok ((finish c).elim (.Err .Order) .Ok) := by
  generalize hp : (((∃ i, Full.Tests c.plan .F i) ↔ ∃ j, Full.Deals c.plan j 0) ∧ ((∃ i, Full.Tests c.plan .P26 i) ↔ ∃ j, Full.Deals c.plan j 1)) = p
  have hw := firm_widened hs
  have i0 := Full.Code.firm_opening hw
  obtain ⟨e4, k1, dl⟩ := linked_eq W i0 (by omega)
  have cl : closed c = ended (weigh (linked (opening (widened c)))) := rfl
  have w0 : (c.refused = false → c.plan.run = false → Ready (opening (widened c)) ∧ (opening (widened c)).plan.link = none) ∧
      ((widened c).refused = false → c.refused = false) ∧ (widened c).hides = false := by
    obtain ⟨g, q, e, hg⟩ := widened_same c
    obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (firm_some hs hm)
    rw [e]
    refine ⟨fun a b => ?_, fun x => ((Build.need_refused ..).1 x).1, hides⟩
    obtain ⟨⟨r1, r2, r3, r4⟩, r5⟩ := rd a b
    rw [span, eF] at r3
    rw [tallies, eF] at r4
    refine ⟨⟨r1, r2, ?_, ?_⟩, r5⟩ <;> simp only [span, tallies, opening, onFirm, Build.need_plan, eF, Option.map_some] <;> rw [hg F] <;> assumption
  obtain ⟨w1, w2, w3⟩ := w0
  obtain ⟨z, fz, hz⟩ : ∃ z : Prop, (∀ q, Program.fit_loose (need (widened c) q) = ok (need (need (widened c) q) z)) ∧
      ((∀ s ∈ (widened c).plan.steps.val, ∀ v, s.kind ≠ .Loose v) → z) :=
    ⟨(widened c).plan.terms.slots.val = 1 ∨ (∀ s ∈ (widened c).plan.steps.val, ∀ v, s.kind ≠ .Loose v) ∨
      ¬ ((widened c).plan.run = true ∨ Full.Later (widened c)) ∧ ¬ Build.Unpacked (widened c).plan,
      fun q => Full.Code.fitLoose_eq (hw.need q), fun x => Or.inr (Or.inl x)⟩
  unfold Program.finish finish
  simp only [Full.Code.first_eq hs, hp, bind_tc_ok, Full.Code.masks_any (hs.need p) (by omega), need_eq, Build.need_plan, need_need]
  rw [widened_eq hm (hs.need _), bind_tc_ok, widened_need, need_congr _ (q := p ∧ c.plan.run = false ∧ ServeOnce c.plan)
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]; exact and_congr_right' (and_congr_right' decide_eq_true_iff)),
    fz, bind_tc_ok, need_need,
    Build.Code.fitSlots_eq, bind_tc_ok, Spread.fitSlots, need_true (need _ _) ⟨fun x => absurd (firm_some hw hm) (by
      rw [show (widened c).plan.firm = none from x.2.2]; nofun), fun x => Bool.false_ne_true (w3.symm.trans x.1)⟩, cl]
  have ho : ({ widened c with plan := { (widened c).plan with own_wires := (widened c).plan.nodes.len }, slot := 0#usize } : Program) =
    opening (widened c) := by rw [len_eq]; rfl
  have own : (opening (widened c)).plan.own_wires.val ≤ (opening (widened c)).plan.nodes.val.length := Full.word_le _
  have l2 := k1.short (Full.Code.short_of i0 (by omega))
  have s1 : (linked (opening (widened c))).slot = 0#usize := k1.slot
  have back : (linked (opening (widened c))).refused = false → (widened c).refused = false := k1.rest.2.2.2.2.2
  generalize linked (opening (widened c)) = d at *
  have i1 := k1.firm
  generalize hX : max (max 1 (most ((d.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
    (most ((formed d).map fun L => Build.readyOf d L.form)) = X
  have x1 : X ≤ n + 2 ^ 20 + 1 := hX ▸ max_le (max_le (by omega) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (i1.steps s (List.mem_of_mem_filter hs)).1.trans (by omega))) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (Full.Code.reads_le i1 (Full.Code.reads_in i1 (List.mem_of_mem_filter hs))).trans (by omega))
  have wv : (weigh d).plan.weighed = word X := hX ▸ rfl
  have xv : (word X).val = X := word_val (by omega)
  have i2 : Firm (weigh d) (n + 2 ^ 20) := (Full.Code.firm_weighed i1 _).need _
  have h3 : ∀ s ∈ d.plan.steps.val, (∀ v, s.kind ≠ .Loose v) → s.round.val ≤ X := fun s hs y => hX ▸ le_max_of_le_left (le_max_of_le_right
    (le_most (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simpa using y⟩))))
  have fin (x : (ended (weigh d)).refused = false) := ended_ok W hm i2 (by rw [wv]; omega) x
  rw [wv, xv] at fin
  by_cases loose : z
  swap
  · rw [if_pos (by rw [Build.Code.need_refused]; exact .inr fun x => loose x.2),
      if_neg fun x => loose (hz fun s hs => ((fin x.2.2.2.2.2).2.1.1 s (k1.steps.subset hs)).1)]
    rfl
  rw [need_congr _ (and_iff_left loose)]
  by_cases good : (widened c).refused = false ∧ p ∧ c.plan.run = false ∧ ServeOnce c.plan
  swap
  · rw [if_pos (by rw [Build.Code.need_refused]; by_contra x; exact good (by simpa only [not_or, not_not, Bool.not_eq_true] using x)),
      if_neg fun x => good ⟨back ((Build.need_refused ..).1 (fin x.2.2.2.2.2).1).1, hp ▸ ⟨x.2.2.1, x.2.2.2.1⟩, x.2.1, x.2.2.2.2.1⟩]
    rfl
  obtain ⟨r0, lk⟩ := w1 (w2 good.1) good.2.2.1
  rw [need_true _ good.2, if_neg (by simp [good.1])]
  obtain ⟨s, e5⟩ := Full.Code.lines_any W i1 l2 _ ((le_max_left ..).trans_lt (show _ < 2 ^ 32 by rw [hX]; omega))
  rw [hX] at e5
  have e6 : ({ need { d with slot := s } (∀ L ∈ formed d, Full.Code.InShape d L) with
      plan := { d.plan with weighed := word X }, slot := 0#usize } : Program) = weigh d := hX ▸ ext' rfl s1.symm rfl rfl rfl rfl Iff.rfl
  have wlt : word X < 65535#usize ↔ X < 65535 := by rw [UScalar.lt_equiv, xv]; simp
  dsimp only at ho
  simp only [Local.empty_eq, bind_tc_ok, ho]
  refine Forms.bind_eq e4 ?_
  simp only [bind_tc_ok, Full.Code.steps_eq i1, e5, unc, Build.Code.fitRounds_eq, need_need, Build.need_plan, wlt,
    decide_eq_true_eq]
  have g := hp ▸ good.2.1
  simp only [w2 good.1, good.2.2.1, good.2.2.2, g.1, g.2, true_and]
  by_cases few : (weigh d).refused = false ∧ (∀ s ∈ d.plan.steps.val, s.round.val < 65535) ∧ X < 65535
  swap
  · rw [if_pos (by
      rw [Build.Code.need_refused]; by_contra x; exact few (by rw [← e6]; simpa only [not_or, not_not, Bool.not_eq_true] using x)), if_neg fun x => few ?_]
    · rfl
    obtain ⟨a, b, z⟩ := fin x
    exact ⟨a, fun s hs => by have := h3 s hs (b.1 s hs).1; omega, by omega⟩
  have r1 : Ready (weigh d) := ⟨fun s hs => (k1.fresh s hs).elim (fun m => k1.terms ▸ r0.steps s m) fun m => ⟨m.1, by simp [m.2]⟩,
    fun x hx => by have := r0.numbers x (k1.numbers ▸ hx); rwa [← k1.ties] at this,
    by have := r0.span; rwa [span, ← k1.rest.1] at this, by have := r0.tallies; rwa [tallies, ← k1.rest.1] at this⟩
  have e7 := finishFirm_eq W hm i2 (by rw [wv]; omega) r1 ((k1.rest.2.2.2.1 ▸ own).trans k1.nodes.length_le) (dl lk) (by rw [wv, xv]; exact h3)
  rw [need_true _ few.2, if_neg (by rw [← e6] at few; simpa using few.1), if_pos (by exact (firm_some i1 hm :))]
  refine Eq.trans (congrArg (firm.Program.finish_firm · (word X)) e6) ((wv ▸ e7).trans ?_)
  split <;> rfl

end Refine.SeedEngineFirm.Builder.Code

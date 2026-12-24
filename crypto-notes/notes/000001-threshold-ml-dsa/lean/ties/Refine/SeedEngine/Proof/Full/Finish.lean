import Refine.SeedEngine.Proof.Full.Finish.Lines
import Refine.SeedEngine.Proof.Full.Finish.Weigh
import Refine.SeedEngine.Proof.Full.Finish.Settle
import Refine.SeedEngine.Proof.Full.Closed.Stages
import Refine.SeedEngine.Proof.Full.Even
import Refine.SeedEngine.Statement.RunCalls
/-! # finish computes the stages -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val word_eq most_le roundsOf opening)
open Build.Code (Late Short empty_eq uncurry_eq rows)

theorem words_len {l : List ℕ} (h : l.length < 2 ^ 32) : (vec (l.map word)).len = word l.length := by
  rw [len_eq, vec_val (by simpa using h), List.length_map]
theorem size_none : program.size (vec [], vec [], vec [], false) = ok 0#usize := by
  unfold program.size
  simp only [uncurry_apply_pair, len_eq, Build.vec_nil, List.length_nil]
  rw [add_eq] <;> rw [word_val (by omega)]
  · exact congrArg ok (word_eq (x := 0#usize) rfl).symm
  · omega
theorem size_eq (c : Program) (R : Ring × Ring × ℕ)
    (hab : (linesIn c.plan (everyLine c.plan) R.1).length + (linesIn c.plan (everyLine c.plan) R.2.1).length < 2 ^ 32) :
    program.size (lineLists c.plan R) =
      ok (word ((linesIn c.plan (everyLine c.plan) R.1).length + (linesIn c.plan (everyLine c.plan) R.2.1).length)) := by
  unfold program.size lineLists
  simp only [uncurry_apply_pair, words_len (show (linesIn c.plan (everyLine c.plan) R.1).length < 2 ^ 32 by omega),
    words_len (show (linesIn c.plan (everyLine c.plan) R.2.1).length < 2 ^ 32 by omega)]
  rw [add_eq] <;> rw [word_val (by omega), word_val (by omega)]
  exact hab
theorem lists_congr {P P' : Plan} (h1 : P'.lines = P.lines) (h2 : P'.parties = P.parties) (R) : lineLists P' R = lineLists P R := by
  cases P
  cases P'
  dsimp only at h1 h2
  subst h1 h2
  rfl
/-- The round of the weights. -/
def weighedOf (c : Program) : ℕ := max (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
  (most ((formed c).map fun L => readyOf c L.form))
theorem weighedOf_le (h : Firm c n) : weighedOf c ≤ n + 1 :=
  max_le (max_le (by omega) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (h.steps s (List.mem_of_mem_filter hs)).1.trans (by omega))) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (readyOf_le h (List.mem_of_mem_filter hs)).trans (by omega))

theorem finish_eq (W : Words64) (hs : Firm c n) (hn : n < 2 ^ 31) {K} (ev : Even K c)
    (fl : c.refused = false → c.plan.run = false → (c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) ∧
      let d := if c.plan.ties.val ≠ [] then link (opening c) else opening c; d.refused = false → Flat d.plan) : Program.finish c = ok ((finish c).elim (.Err .Order) .Ok) := by
  generalize hp : (((∃ i, Tests c.plan .F i) ↔ ∃ j, Deals c.plan j 0) ∧ ((∃ i, Tests c.plan .P26 i) ↔ ∃ j, Deals c.plan j 1)) = p
  have s0 := hs.need p
  unfold Program.finish
  simp only [first_eq hs, hp, bind_tc_ok, masks_eq s0 hn, need_eq, Build.need_plan, need_need]
  rw [unmixed_eq (hs.need _), bind_tc_ok, fitLoose_eq (hs.need _), bind_tc_ok, need_need,
    need_congr c (q := p ∧ c.plan.run = false ∧ LooseApart c) (by
      show (p ∧ _) ∧ (_ ∨ _ ∨ ¬ (c.plan.run = true ∨ Later c) ∧ ¬ Build.Unpacked c.plan) ↔ _
      by_cases r : c.plan.run = true <;> simp [r, LooseApart])]
  by_cases good : c.refused = false ∧ p ∧ c.plan.run = false ∧ LooseApart c
  swap
  · rw [Build.Code.fitSlots_eq, bind_tc_ok, Spread.fitSlots, need_need,
      if_pos (by rw [Build.Code.need_refused]; by_contra x; exact good (by simp only [not_or, not_not, Bool.not_eq_true] at x; exact ⟨x.1, x.2.1⟩)), finish,
      if_neg fun x => good ⟨x.1, hp ▸ ⟨x.2.2.1, x.2.2.2.1⟩, x.2.1, x.2.2.2.2.2⟩]; rfl
  obtain ⟨f0, fl⟩ := fl good.1 good.2.2.1
  rw [need_true c good.2, Build.Code.fitSlots_none ev.hides f0, bind_tc_ok, if_neg (by simp [good.1])]
  replace ev := ev.linked
  have ho : ({ c with plan := { c.plan with own_wires := c.plan.nodes.len }, slot := 0#usize } : Program) = opening c := by rw [len_eq]; rfl
  dsimp only at ho
  have i0 := firm_opening hs
  obtain ⟨d, hd, e4, k1⟩ : ∃ d, (if c.plan.ties.val ≠ [] then link (opening c) else opening c) = d ∧
      (if decide (c.plan.ties.val = []) = true then ok (opening c) else Program.add_link (opening c)) = ok d ∧
      Keep (opening c) d (n + 2 ^ 20) := by
    by_cases e : c.plan.ties.val = []
    · exact ⟨_, if_neg (not_not.2 e), if_pos (by simpa using e), (Keep.refl i0).mono (by omega) (by omega)⟩
    · exact ⟨_, if_pos e, (if_neg (by simpa using e)).trans (addLink_eq W i0 hn.le).1, (addLink_eq W i0 hn.le).2.1⟩
  have l1 : Late d := k1.late fun s h => (hs.steps s h).2.2.2.1 good.1
  have l2 : Short d := k1.short (short_of i0 hn)
  have i1 := k1.firm
  have s1 : d.slot = 0#usize := k1.slot
  simp only [empty_eq, bind_tc_ok, ho, e4]
  rw [finish, closed, hd]
  rw [hd] at ev fl
  clear hd e4 k1
  have w1 := weighedOf_le i1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (n := weighedOf d) (by omega)
  have i2 : Firm (weigh d) (n + 2 ^ 20 + 1) := ((firm_weighed i1 _).need _).mono (by omega) (by omega)
  obtain ⟨s5, e5, h5, p5, hw, q5⟩ : ∃ s5, Program.finish_loop2 ⟨0#usize, d.plan.lines.len⟩ d
      (word (max 1 (most ((d.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))) = ok (s5, word (weighedOf d)) ∧
      Program.finish_loop3 ⟨0#usize, s5.plan.lines.len⟩ s5.plan.lines 17#usize = ok 17#usize ∧ s5.plan.lines.len = word d.plan.lines.val.length ∧
      ({ s5 with plan := { s5.plan with weighed := word (weighedOf d) }, slot := 0#usize } : Program) = weigh d ∧ s5.plan.steps = d.plan.steps := by
    obtain ⟨s, e⟩ := lines_eq W i1 l2 _ ((le_max_left ..).trans_lt (show weighedOf d < 2 ^ 32 by omega))
    exact ⟨_, e, wide_eq (c := d) i1, len_eq _, ext' rfl s1.symm rfl rfl rfl rfl Iff.rfl, rfl⟩
  dsimp only at hw
  rw [p5] at h5
  have r1 : ((.Bit, .K, 256) : Ring × Ring × ℕ) ∈ rings := by simp [rings]
  have r2 : ((.Residue, .F, 11) : Ring × Ring × ℕ) ∈ rings := by simp [rings]
  have r3 : ((.Short, .P26, 26) : Ring × Ring × ℕ) ∈ rings := by simp [rings]
  obtain ⟨z, ez⟩ : ∃ z : Usize, (match s5.wide with | none => ok 17#usize | some named => ok named : Result Usize) = ok z := by
    cases s5.wide <;> exact ⟨_, rfl⟩
  have k1 := (eights_small (weigh d).plan (everyLine (weigh d).plan) (.Bit, .K, 256)).1
  have k2 := (eights_small (weigh d).plan (everyLine (weigh d).plan) (.Residue, .F, 11)).1
  have k3 := (eights_small (weigh d).plan (everyLine (weigh d).plan) (.Short, .P26, 26)).1
  have m1 (R) : (lineLists (weigh d).plan R).2.2.1.len = word (eights (weigh d).plan (everyLine (weigh d).plan) R).length :=
    words_len (by have := (eights_small (weigh d).plan (everyLine (weigh d).plan) R).1; omega)
  have m0 : (vec ([] : List Usize)).len = word 0 := words_len (l := []) (by simp)
  have lc := lines_count i2
  have ll := i2.lines_le
  dsimp only at lc
  obtain ⟨M, hM⟩ : ∃ M, most (rings.map fun R => (eights (weigh d).plan (everyLine (weigh d).plan) R).length) = M := ⟨_, rfl⟩
  rw [show checked (weigh d) = check M (check M (check M (weigh d) (.Bit, .K, 256)) (.Residue, .F, 11)) (.Short, .P26, 26) by
    rw [checked, hM]; rfl]
  have hM' : max (max (eights (weigh d).plan (everyLine (weigh d).plan) (.Bit, .K, 256)).length
      (eights (weigh d).plan (everyLine (weigh d).plan) (.Residue, .F, 11)).length)
      (eights (weigh d).plan (everyLine (weigh d).plan) (.Short, .P26, 26)).length = M := by
    rw [← hM]; simp [rings, most]
  have lv : M ≤ 66 := by omega
  have late : (weigh d).refused = true →
      (check M (check M (check M (weigh d) (.Bit, .K, 256)) (.Residue, .F, 11)) (.Short, .P26, 26)).refused = true :=
    fun e => check_refused _ _ (check_refused _ _ (check_refused _ _ e))
  have st (y : Program) : (ending y).refused = false ↔ y.refused = false ∧ (y.plan.terms.slots.val = 1 ∧ roundsOf y < 65535 ∨ roundsOf y < 256) ∧
      y.plan.folds.val ≠ [] :=
    Build.need_refused ..
  have wlt : word (weighedOf d) < 65535#usize ↔ weighedOf d < 65535 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  simp only [steps_eq i1, bind_tc_ok, e5, uncurry_eq, Build.Code.fitRounds_eq, need_need, Build.need_plan, wlt, decide_eq_true_eq]
  by_cases early : (weigh d).refused = true
  · have e : s5.refused = true := by rw [← hw] at early; exact early
    rw [if_pos (by rw [Build.Code.need_refused]; exact .inl e), if_neg fun x => by simpa [late early] using ((st _).1 x.2.2.2.2.1).1]; rfl
  have fw : Flat (weigh d).plan := fl ((Build.need_refused ..).1 (Bool.eq_false_iff.2 early)).1
  by_cases few : (∀ s ∈ s5.plan.steps.val, s.round.val < 65535) ∧ weighedOf d < 65535
  swap
  · rw [if_pos (by rw [Build.Code.need_refused]; exact .inr few), if_neg fun x => few ?_]
    · rfl
    obtain ⟨-, g3⟩ := addCheck_eq W r1 i2 (by omega) (by omega) lv fw
    obtain ⟨-, g4⟩ := addCheck_eq W r2 g3.firm (by omega) (by rw [g3.weighed]; omega) lv (g3.flat fw)
    obtain ⟨-, g5⟩ := addCheck_eq W r3 g4.firm (by omega) (by rw [g4.weighed, g3.weighed]; omega) lv (g4.flat (g3.flat fw))
    have r := ((st _).1 x.2.2.2.2.1).2.1.elim (·.2) fun a => a.trans (by norm_num : 256 < 65535)
    refine ⟨fun s hs => lt_of_le_of_lt ((Build.le_most (List.mem_map_of_mem (f := fun s : Step => s.round.val) (((g3.steps.trans g4.steps).trans g5.steps).subset (q5 ▸ hs :)))).trans
      (le_max_right ..)) r, lt_of_le_of_lt ?_ r⟩
    rw [roundsOf, g5.weighed, g4.weighed, g3.weighed, wv]; exact le_max_left ..
  have pf : s5.plan.firm = none := by have := i2.plain; rw [← hw] at this; exact this
  rw [need_true _ few, if_neg (by rw [← hw] at early; exact early), if_neg (by simp [pf])]
  simp only [bind_tc_ok, h5, p5, hw]
  refine Eq.trans (congrArg (· >>= _) (show _ = ok z by revert ez; cases s5.wide <;> exact id)) ?_
  simp only [bind_tc_ok, fit_eq i2]
  rw [if_neg early]
  have ev5 := ((ev.weigh.check M (.Bit, .K, 256)).check M (.Residue, .F, 11)).check M (.Short, .P26, 26)
  have b1 : Program.lines_of (weigh d) (.Bit, .K) 256#usize 0#usize = ok (lineLists (weigh d).plan (.Bit, .K, 256)) :=
    linesOf_eq W i2 r1 _ rfl fw
  have b2 : Program.lines_of (weigh d) (.Residue, .F) 11#usize 0#usize = ok (lineLists (weigh d).plan (.Residue, .F, 11)) :=
    linesOf_eq W i2 r2 _ rfl fw
  have b5 : Program.lines_of (weigh d) (.Short, .P26) 26#usize 0#usize = ok (lineLists (weigh d).plan (.Short, .P26, 26)) :=
    linesOf_eq W i2 r3 _ rfl fw
  have b6 (x y) := linesOf_none i2 (small := .Large) (whole := .Large6) (by simp [Served, PlainRing]) (by simp [Served, PlainRing]) fw x y
  have b3 (x y) := linesOf_none i2 (small := .Z z) (whole := .L z) (by simp [Served, PlainRing]) (by simp [Served, PlainRing]) fw x y
  have b4 (x y) := linesOf_none i2 (small := .P) (whole := .Six) (by simp [Served, PlainRing]) (by simp [Served, PlainRing]) fw x y
  obtain ⟨c3, g3⟩ := addCheck_eq W r1 i2 (by omega) (by omega) lv fw
  generalize check M (weigh d) (.Bit, .K, 256) = d3 at *
  obtain ⟨c4, g4⟩ := addCheck_eq W r2 g3.firm (by omega) (by rw [g3.weighed]; omega) lv (g3.flat fw)
  rw [lists_congr g3.lines g3.parties] at c4
  generalize check M d3 (.Residue, .F, 11) = d4 at *
  obtain ⟨c5, g5⟩ := addCheck_eq W r3 g4.firm (by omega) (by rw [g4.weighed, g3.weighed]; omega) lv (g4.flat (g3.flat fw))
  rw [lists_congr (g4.lines.trans g3.lines) (g4.parties.trans g3.parties)] at c5
  generalize check M d4 (.Short, .P26, 26) = d5 at *
  dsimp only at c3 c4 c5
  have w5 : d5.plan.weighed.val = weighedOf d := by rw [g5.weighed, g4.weighed, g3.weighed, wv]
  obtain ⟨v5, e6, h6⟩ := spec_imp_exists (fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize)
    (vecClone_eq _ (fun _ => rfl) _) (word (weighedOf d)))
  have r4 := rounds_eq g5.firm (g5.late (g4.late (g3.late l1))) v5 (by omega) (by rw [h6, w5, word_val (by omega), new_eq])
  have rn : roundsOf d5 ≤ n + 2 ^ 20 + 1 + 2 ^ 17 + 2 ^ 17 + 2 ^ 17 := max_le (by omega) (most_le fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (g5.firm.steps s hs).1)
  have rl : (vec (rows d5.plan d5.plan.steps.val.length (roundsOf d5))).len = word (roundsOf d5) := by
    rw [len_eq, vec_val (by simp [rows]; omega)]; simp [rows]
  simp only [bind_tc_ok, b1, b2, b3, b4, b5, b6, m0, m1, larger_eq, show (weigh d).plan.lines.len = _ from len_eq d.plan.lines,
    size_eq (weigh d) (.Bit, .K, 256) (by dsimp only; omega), size_eq (weigh d) (.Residue, .F, 11) (by dsimp only; omega),
    size_eq (weigh d) (.Short, .P26, 26) (by dsimp only; omega), size_none]
  have a0 (a : Usize) : a + 0#usize = ok a := by
    obtain ⟨y, e, hy⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := 0#usize) (by scalar_tac))
    rw [e]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hy))
  have a1 (x y : ℕ) (h : x + y < 2 ^ 32) : word x + word y = ok (word (x + y)) := by
    rw [add_eq] <;> rw [word_val (by omega), word_val (by omega)]
    exact h
  rw [a1 _ _ (by omega)]
  simp only [a0, bind_tc_ok]
  rw [a1 _ _ (by omega), lc]
  simp (disch := omega) only [bind_tc_ok, word_val, Nat.max_self, Nat.max_zero, hM']
  rw [need_true (weigh d) (by rfl)]
  simp only [c3, c4, c5, bind_tc_ok, addCheck_none g4.firm (ring := .L z) (by simp), addCheck_none g4.firm (ring := .Six) (by simp),
    addCheck_none g5.firm (ring := .Large6) (by simp), placeRegions_eq W g5.firm, e6, r4]
  rw [Build.Code.cutRounds_none (by exact ev5.hides), bind_tc_ok, Build.Code.fitCovering_none (by exact ev5.covered), bind_tc_ok]
  simp only [rl]
  have lt : word (roundsOf d5) < 256#usize ↔ roundsOf d5 < 256 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  have lt' : word (roundsOf d5) < 65535#usize ↔ roundsOf d5 < 65535 := by
    rw [UScalar.lt_equiv, word_val (by omega)]; simp
  have b' : (d5.plan.terms.slots.val = 1 ∧ roundsOf d5 < 65535 ∨ roundsOf d5 < 256) ↔
    (d5.plan.terms.slots.val = 1 ∨ roundsOf d5 < 256) ∧ roundsOf d5 < 65535 := by omega
  have one : d5.plan.terms.slots = 1#usize ↔ d5.plan.terms.slots.val = 1 := by rw [UScalar.eq_equiv]; simp
  have g := hp ▸ good.2.1
  simp only [Build.Code.need_refused, st, good, g.1, g.2, true_and, and_true, b']
  by_cases a : d5.refused = false <;> by_cases b : d5.plan.terms.slots.val = 1 ∨ roundsOf d5 < 256 <;> by_cases f : d5.plan.folds.val = [] <;>
    by_cases u : roundsOf d5 < 65535 <;> simp [a, b, f, u, lt, lt', one]
  rfl

end Refine.SeedEngine.Batch.Full.Code
namespace Refine.SeedEngine.Batch.Full
theorem finishes_holds : Finishes := fun W c _ h => Code.finish_eq W h.firm.1 h.firm.2 h.even fun ok hr => by
  obtain ⟨g, r, u⟩ := h.ruled ok
  have nb := u.streams hr
  refine ⟨g.parties.2.2.2.2.2.2.imp_right fun e => (e.resolve_right nofun).1, fun x => ?_⟩
  obtain ⟨g, r, -⟩ := (Closed.linked_spec (c := c) ⟨h.firm.1, fun _ => ⟨g, r, hr, fun G hG => by
    rcases nb G hG with e | e <;> rw [e] <;> rfl⟩⟩ h.firm.2 (fun _ => nb) u.none).1.2 x
  refine g.parties.2.2.2.2.2.2.elim (fun e => .inr ⟨e, fun L hL s hs => ?_⟩) fun e => .inl (e.resolve_right nofun).1
  have y := (r.lines L hL).2.2.2
  rw [Option.mem_def.1 hs] at y
  have := y.1
  omega
end Refine.SeedEngine.Batch.Full

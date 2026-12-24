import Refine.SeedEngine.Proof.Full.Dots
import Refine.SeedEngine.Proof.Full.Runs.Names
/-! # Early places and their late rows -/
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
open Build (word_val vec_val vec_eq word_eq)

theorem before_eq (c : Program) (w : Usize) (hw : w.val < c.plan.nodes.val.length) (p : Prop) (round : Usize) :
    runs.Program.before (need c p) w round =
      ok (decide ((wire c w).ring = .Short ∧ (wire c w).slot = c.slot ∧ (wire c w).ready.val < round.val)) := by
  unfold runs.Program.before
  simp only [nodeAt (need c p) w hw, bind_tc_ok, ringEq_eq]
  exact congrArg ok (by rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, UScalar.lt_equiv]; rfl)
theorem loneForm_eq (w : Wire) : Form.impl.linear w = ok (lone (some w)) := by unfold Form.impl.linear; simp only [new_eq]; rfl
theorem early_eq [Mode] (W : Words64) (h : Firm c n) (L : View) (ψ : Dot) (μ : Wire) (round : Usize)
    (hw : ∀ w ∈ [L.wire, ψ.left.wire, ψ.right.wire, μ], w.val < c.plan.nodes.val.length) :
    runs.Program.early c L ψ μ round = ok (early L ψ μ round c) := by
  obtain ⟨-, l2, l3, -, -, -, -, -, -, -, l11⟩ := h.lens
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have d1 := dotted_eq W h ψ none (by simp [w2, w3])
  have d2 := dotted_eq W (h.need (Dotted c ψ none)) (outerDot L ψ μ) (some μ) (by simp [outerDot, w1, w4])
  have same (p : Prop) (d a) : Dotted (need c p) d a ↔ Dotted c d a := Iff.rfl
  unfold runs.Program.early
  rw [d1, bind_tc_ok, unc]
  refine (congrArg (· >>= _) d2).trans ?_
  simp only [bind_tc_ok, unc, need_need, same, before_eq c _ w1, before_eq c _ w2, before_eq c _ w3, before_eq c _ w4, need_eq, Build.need_plan]
  rw [step_eq' (by simp only [Build.need_plan]; omega) (by exact h.forced), bind_tc_ok, unc, shown_eq' (by simp only [Build.addStep_publics, Build.need_plan]; omega)]
  simp only [bind_tc_ok, unc, Build.addShown_steps, Build.addStep_steps, Build.addStep_fst, Build.need_plan,
    idxMut_last _ _ (show c.plan.steps.val.length + 1 < _ by omega), loneForm_eq, Build.addShown_growth, Build.addStep_growth, Build.need_growth,
    push_eq _ _ (show c.growth.ahead.val.length + 1 < _ by omega), last_eq _ _ (show c.growth.ahead.val.length + 1 < _ by omega)]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [early, Build.addShown_refused, Build.addStep_refused, Build.told_refused, Build.need_refused, bare, Build.need_plan]
  refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    UScalar.eq_equiv (x := ψ.outer), Bool.not_eq_true, and_assoc]
  constructor
  · rintro ⟨a, b, x1, -, y1, x4, -, y4, x2, -, y2, x3, -, y3, r, f, o⟩
    exact ⟨r, f, o, a, b, x1, y1, x2, y2, x3, y3, x4, y4⟩
  · rintro ⟨r, f, o, a, b, x1, y1, x2, y2, x3, y3, x4, y4⟩
    exact ⟨a, b, x1, (b.2.2.1 _ (by simp [outerDot])).2.1, y1, x4, (b.2.2.1 _ (by simp)).2.1, y4, x2, (a.2.2.1 _ (by simp)).2.1, y2, x3,
      (a.2.2.1 _ (by simp)).2.1, y3, r, f, o⟩
/-- late, where keep is the call that keeps the inner dot and early says how many rounds before the round after the early place. -/
def lateBy (keep : Dot → U32 → Usize → Makes Wire) (early : ℕ) (e after : Usize) : Makes Wire := fun c =>
  let a := c.growth.ahead.val[e.val]!
  let s := step c.plan a.place.val
  let Y := keep a.inner c.plan.parties.preparers (word (max after.val (s.round.val - early))) (need
    { c with slot := s.slot, growth.ahead := vec (c.growth.ahead.val.set e.val { a with kept := true }) } (a.kept = false ∧ a.«name» = c.«name».1))
  (Y.1, addRow ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, ruled 39 ||| a.rule,
    some { a.dot with right.wire := Y.1 }, vec [], 0#usize⟩ { Y.2 with slot := c.slot })
theorem late_any [Mode] (W : Words64) (h : Firm c n) (e after : Usize) (he : e.val < c.growth.ahead.val.length)
    (hc : n + dotCost c c.growth.ahead.val[e.val]!.inner + after.val < 2 ^ 31) : runs.Program.late c e after =
      ok (lateBy (fun d U t c => spanned (wire c d.left.wire).slot (keepDot d U t) c) c.plan.firm.isSome.toNat e after c) := by
  have ha := h.ahead _ (show c.growth.ahead.val[e.val]! ∈ c.growth.ahead.val by rw [getElem!_pos c.growth.ahead.val _ he]; exact List.getElem_mem he)
  generalize ea : c.growth.ahead.val[e.val]! = a at ha hc
  obtain ⟨p, -, -, hw, hr⟩ := ha
  have hs := h.steps _ (show step c.plan a.place.val ∈ c.plan.steps.val by rw [← step_eq p]; exact List.getElem_mem p)
  have k := ((h.kept he).atSlot hs.2.1).need (a.kept = false ∧ a.«name» = c.«name».1)
  rw [ea] at k
  generalize hb : (step c.plan a.place.val).round.val - c.plan.firm.isSome.toNat = r
  have mx : (word (max after.val r)).val = _ := word_val (by omega)
  have e1 := keepDot_any W k a.inner c.plan.parties.preparers (word (max after.val r))
    ⟨hw _ (by simp), hw _ (by simp)⟩ hr ⟨by omega, by show n + dotCost c a.inner < _; omega⟩
  have k2 := ((k.narrowed (wire c a.inner.left.wire).slot).keepDot (m := n + dotCost c a.inner + after.val + 1) (by omega) a.inner
    c.plan.parties.preparers (word (max after.val r)) ⟨hw _ (by simp), hw _ (by simp)⟩ (by show n + dotCost c a.inner ≤ _; omega)
    (by omega)).lens.2.2.2.1
  unfold runs.Program.late
  have z : core.num.Usize.saturating_sub c.plan.steps.val[a.place.val]!.round
      (UScalar.cast_fromBool .Usize (core.option.Option.is_some c.plan.firm)) = word r := by
    have y : (UScalar.cast_fromBool .Usize (core.option.Option.is_some c.plan.firm)).val = c.plan.firm.isSome.toNat :=
      UScalar.cast_fromBool_val_eq ..
    refine Build.word_eq ?_
    rw [← hb, ← y, step]
    generalize UScalar.cast_fromBool .Usize _ = u
    generalize c.plan.steps.val[a.place.val]!.round = x
    simp [core.num.Usize.saturating_sub, UScalar.saturating_sub]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [idx _ e he, ea, bind_tc_ok, loneForm_eq, unc, earlyRows_eq, lift, idx _ _ p, need_eq, Build.need_growth, idxMut _ e he, larger_eq,
    Build.need_plan, z, word_val (show r < 2 ^ 32 by omega)]
  rw [need_congr c (q := a.kept = false ∧ a.«name» = c.«name».1) (by simp)]
  refine (congrArg (· >>= _) e1).trans ?_
  simp only [bind_tc_ok, unc, plain_eq]
  refine (congrArg (· >>= _) (push_eq _ _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by norm_num) _) k2))).trans ?_
  rw [bind_tc_ok, lateBy, ea, hb]
  rfl
theorem late_eq (W : Words64) (h : Firm c n) (e after : Usize) (he : e.val < c.growth.ahead.val.length)
    (hc : n + dotCost c c.growth.ahead.val[e.val]!.inner + after.val < 2 ^ 31) : runs.Program.late c e after = ok (late e after c) := by
  rw [late_any W h e after he hc, lateBy, spanned_of (fun _ => spans_plain (by exact h.plain) _)
    (keepDot_packs ..), h.plain]
  rfl

end Refine.SeedEngine.Batch.Full.Code

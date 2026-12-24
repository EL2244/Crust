import Refine.SeedEngine.Proof.Full.DotShape
/-! # Dots -/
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
open Build (word_val vec_val snoc_val vec_eq word_eq word_of_val most_le getElem!_snoc getElem!_prefix)
open Build.Code (wiresOf pairs Forms.bind_eq Forms.take_loop Forms.take_mem Forms.empty_eq Forms.toVec_eq Forms.most_snoc Forms.ruled_eq
  Forms.wires_map Forms.wires_length Forms.all_none Forms.all_some Forms.ringNe_eq Forms.isOpen_eq Forms.formClone_eq Forms.multiplies_eq
  Forms.set_last Forms.kept_rule Forms.plan_ext shape_loop0_eq head_linear head_product mod32 mod32_val shl_eq shr_eq bitAt bit_one_iff
  bit_zero_iff bitAt_zero word_wide)

section
variable [M : Mode]
/-- dot_line on the place that masked has just filled. -/
theorem dotLine_masked (h : Firm c n) (s : Step) (d : Dot) (rule : U64) (hr : FormRing s.ring) (hk : s.packed = none)
    (hw : d.left.wire.val < c.plan.nodes.val.length) :
    Program.dot_line (maskedIn s .All 0#u32 0#u32 c).2 (word c.plan.steps.val.length) d none rule =
      ok (addRow ⟨s.ring, s.count, lone none, some (word (c.plan.nodes.val.length + 1)), none, some (wire c d.left.wire).slot, rule, some d,
        vec [], c.«name».1⟩ (need (maskedIn (sent (narrowed c (wire c d.left.wire).slot) { s with dot := some d } (lone none) (wire c d.left.wire).slot) .All 0#u32 0#u32 c).2
          (Lies c (sent (narrowed c (wire c d.left.wire).slot) { s with dot := some d } (lone none) (wire c d.left.wire).slot) ∧ slotOf c s.ring = (wire c d.left.wire).slot))) := by
  obtain ⟨-, l1, -, l3, -⟩ := h.lens
  have e := send_masked h (f := lone none) s (some d) 0#u32 0#u32 (wire c d.left.wire).slot ⟨Build.vec_nil, nofun, hw, rfl⟩ hr hk
  generalize hs' : sent (narrowed c (wire c d.left.wire).slot) { s with dot := some d } (lone none) (wire c d.left.wire).slot = s' at e ⊢
  have e1 : s'.ring = s.ring ∧ s'.count = s.count := by rw [← hs']; exact ⟨rfl, rfl⟩
  obtain ⟨-, -, -, -, -, eo⟩ := maskedIn_nodes h s' .All 0#u32 0#u32
  have e2 : (filled c s' .All 0#u32 0#u32).out = some (word (c.plan.nodes.val.length + 1)) := by rw [filled, eo, listed_zero]; rfl
  have e3 : (filled c s' .All 0#u32 0#u32).ring = s.ring ∧ (filled c s' .All 0#u32 0#u32).count = s.count := e1
  rw [dotLine_eq c.plan.steps _ (maskedIn_steps ..) (by omega) d none rule e (maskedIn_steps ..) (by rw [(maskedIn_fixed ..).2.2.2.2.1]; omega),
    e2, e3.1, e3.2, (maskedIn_fixed ..).2.2.2.2.2.1]
  rfl
/-- dot_line on the place that was just added with its reply. -/
theorem dotLine_told (h : Firm c n) (s : Step) (d : Dot) (a : Option Wire) (rule : U64) (hl : d.left.wire.val < c.plan.nodes.val.length)
    (ha : ∀ w ∈ a, w.val < c.plan.nodes.val.length) (hr : FormRing s.ring) (hk : s.packed = none) (hm : s.mask = none) (ho : s.out = none) :
    Program.dot_line (told s c).2 (told s c).1.1 d a rule = ok (addRow
      ⟨s.ring, s.count, lone a, none, some (told s c).1.2, some (wire c d.left.wire).slot, rule, some d, vec [], c.«name».1⟩
      (need (told (sent (narrowed c (wire c d.left.wire).slot) { s with dot := some d } (lone a) (wire c d.left.wire).slot) c).2
        (Lies c (sent (narrowed c (wire c d.left.wire).slot) { s with dot := some d } (lone a) (wire c d.left.wire).slot)))) := by
  obtain ⟨-, l1, -, l3, -⟩ := h.lens
  refine (dotLine_eq c.plan.steps _ (Build.told_steps ..) (by omega) d a _ (send_told h (f := lone a) s (some d) (wire c d.left.wire).slot
    (by exact ⟨Build.vec_nil, ha, hl, rfl⟩) hr hk hm) (Build.told_steps ..) (by rw [Build.told_lines]; omega)).trans ?_
  generalize narrowed c _ = e
  simp only [sent, ho]
  rfl
theorem keepDot_any (W : Words64) (h : Firm c n) (d : Dot) (U : U32) (after : Usize)
    (hw : d.left.wire.val < c.plan.nodes.val.length ∧ d.right.wire.val < c.plan.nodes.val.length)
    (hr : FormRing (wire c d.left.wire).ring) (hc : after.val + 1 < 2 ^ 32 ∧ n + dotCost c d < 2 ^ 32 - 2 ^ 22) :
    Program.keep_dot c d U after = ok (spanned (wire c d.left.wire).slot (keepDot d U after) c) := by
  have hs := h.small
  obtain ⟨l0, l1, -, l3, -⟩ := h.lens
  replace l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  replace l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by omega
  have hw' : ∀ w ∈ d.left.wire :: d.right.wire :: (none : Option Wire).toList, w.val < c.plan.nodes.val.length := by simpa using hw
  have hy := dotReady_le h d none hw'
  have hc2 := hc.2
  simp only [dotCost] at hc2
  have k1 := lanes_le c d (by omega)
  have k2 := room_mono (wire c d.left.wire).ring k1
  unfold Program.keep_dot
  simp only [dotted_eq W h d none hw', bind_tc_ok, unc, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    round_eq (show dotReady c d none + 1 < _ by omega) after hc.1, fun p => step_eq' (c := need c p) l1 h.forced, Build.need_plan, Build.addStep_fst]
  refine Forms.bind_eq (masked_eq W (h.need _) _ _ hr.wire _ _ _ _ ⟨by omega, by omega⟩ fun _ => .inl rfl) ?_
  simp only [masked]
  refine Forms.bind_eq (dotLine_masked (h.need _) _ d _ hr rfl hw.1) ?_
  generalize hs' : dotPlace (narrowed c (wire c d.left.wire).slot) .Kept d none U after = s
  have e1 (p) : sent (narrowed (need c p) (wire (need c p) d.left.wire).slot) { bare (word (max (dotReady c d none) after.val + 1)) .Kept
    (wire c d.left.wire).ring (lanes c d) U with dot := some d } (lone none) (wire (need c p) d.left.wire).slot = s := hs' ▸ rfl
  have e7 : s.slot = (wire c d.left.wire).slot ∧ s.ring = (wire c d.left.wire).ring ∧ s.count = lanes c d := hs' ▸ ⟨rfl, rfl, rfl⟩
  simp only [e1, spanned, keepDot, hs', e7, maskedIn_need, need_need, Forms.kept_rule, masked, Build.need_name, Build.need_plan, addRow]
  rw [maskedIn_narrowed]
  have e : (maskedIn s .All 0#u32 0#u32 c).2.packs = c.packs := (maskedIn_fixed ..).2.2.1
  generalize maskedIn s .All 0#u32 0#u32 c = M at e
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl e rfl rfl ?_))
  show (need M.2 _).refused = false ↔ (need M.2 (Dotted c d none ∧ Panel c U True ∧ Lies c s)).refused = false
  simp only [Build.need_refused]
  refine and_congr_right fun _ => ?_
  show ((Dotted c d none ∧ Panel c U True) ∧ Lies c _ ∧ slotOf c (wire c d.left.wire).ring = (wire c d.left.wire).slot) ↔ _
  refine ⟨fun ⟨⟨a, b⟩, x, _⟩ => ⟨a, b, x⟩, fun ⟨a, b, x⟩ => ⟨⟨a, b⟩, x, ?_⟩⟩
  have q := (a.2.2.1 d.left.wire (by simp)).2.1
  rcases a.2.1 with r | r <;> simp [r, q]
theorem openDot_any (W : Words64) (h : Firm c n) (d : Dot) (a : Option Wire) (U : U32) (after : Usize)
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length) (hr : FormRing (wire c d.left.wire).ring)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + dotCost c d < 2 ^ 32 - 2 ^ 22) :
    Program.open_dot c d a U after = ok (spanned (wire c d.left.wire).slot (openDot d a U after) c) := by
  have hs := h.small
  have hl := hw d.left.wire (by simp)
  have ha : ∀ w ∈ a, w.val < c.plan.nodes.val.length := fun w e => hw w (by simp [show a = some w from e])
  have hy := dotReady_le h d a hw
  unfold Program.open_dot
  simp only [dotted_eq W h d a hw, bind_tc_ok, unc, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    round_eq (show dotReady c d a + 1 < _ by omega) after hc.1, Forms.ruled_eq rule_open_rows]
  refine (told_code (h.need _) _ _ _ _ _ fun p u e => do
    let self5 ← Program.dot_line e p d a (ruled 1)
    ok (u, self5)).trans (Forms.bind_eq (dotLine_told (h.need _) _ d a _ hl ha hr rfl rfl rfl) ?_)
  generalize hs' : dotPlace (narrowed c (wire c d.left.wire).slot) .Open d a U after = s
  have e1 (p) : sent (narrowed (need c p) (wire (need c p) d.left.wire).slot) { bare (word (max (dotReady c d a) after.val + 1)) .Open
    (wire c d.left.wire).ring (lanes c d) U with dot := some d } (lone a) (wire (need c p) d.left.wire).slot = s := hs' ▸ rfl
  have e7 : s.slot = (wire c d.left.wire).slot ∧ s.ring = (wire c d.left.wire).ring ∧ s.count = lanes c d := hs' ▸ ⟨rfl, rfl, rfl⟩
  simp only [e1, spanned, openDot, hs', e7]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  show (need (told s (need c _)).2 (Lies c s)).refused = false ↔ (told s (need c (Dotted c d a ∧ Panel c U True ∧ Lies c s))).2.refused = false
  simp only [Build.need_refused, Build.told_refused, Build.need_plan]
  tauto
end
theorem spanned_of {α : Type} {s : Usize} {x : Makes α} (h : c.packs = true → Spans c s) (e : (x c).2.packs = c.packs) : spanned s x c = x c := by
  rw [spanned, narrowed_of h, ← e]
  rfl
theorem keepDot_packs (c : Program) (d : Dot) (U : U32) (after : Usize) : (keepDot d U after c).2.packs = c.packs := by
  simp only [keepDot, addRow, masked, fun c s => (maskedIn_fixed (c := c) s .All 0#u32 0#u32).2.2.1, Build.need_packs]
theorem keepDot_eq (W : Words64) (h : Firm c n) (d : Dot) (U : U32) (after : Usize)
    (hw : d.left.wire.val < c.plan.nodes.val.length ∧ d.right.wire.val < c.plan.nodes.val.length)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + dotCost c d < 2 ^ 32 - 2 ^ 22) : Program.keep_dot c d U after = ok (keepDot d U after c) := by
  rw [keepDot_any W h d U after hw (h.wire hw.1).1.served.form hc,
    spanned_of (fun _ => spans_plain h.plain _) (keepDot_packs ..)]
theorem openDot_eq (W : Words64) (h : Firm c n) (d : Dot) (a : Option Wire) (U : U32) (after : Usize)
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + dotCost c d < 2 ^ 32 - 2 ^ 22) : Program.open_dot c d a U after = ok (openDot d a U after c) := by
  rw [openDot_any W h d a U after hw (h.wire (hw _ (by simp))).1.served.form hc, spanned_of (fun _ => spans_plain h.plain _) rfl]

end Refine.SeedEngine.Batch.Full.Code

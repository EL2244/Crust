import Refine.SeedEngineFirm.Proof.BuiltRules.Finish
import Refine.SeedEngineFirm.Proof.BuiltRules.Runs
/-! # The plans of finished drafts -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open seed_engine.program.audit (Taken)
open seed_engine.firm.audit (Draft)
open Proof.Audit (Keeping keeping)
variable {c d : Program} {n : ℕ} {P : Plan} {p : Prop} {t : Taken}

theorem mirror_back {L K : Line} (h : Mirrors t L K) (st : L.form.star = none) {u w} (hw : w ∈ rowWires { K with parts := .new _, «public» := u }) :
    ∃ a b, Img t a b ∧ b.val = w ∧ a.val ∈ rowWires { L with parts := .new _ } := by
  simp only [mem_slotted]
  rcases (mem_slotted (L := { K with «public» := u })).1 hw with o | ⟨b, hb, e⟩ | ⟨e, he, o⟩
  · simp only [reads, starWires, formWires, h.same.2.2.2, st, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      Option.toList_none, false_and, exists_false] at o ⊢
    rcases o with ⟨q, hq, e⟩ | ⟨b, hb, e⟩
    · obtain ⟨x, hx, y⟩ := forall₂_right h.products hq
      exact e.elim (⟨_, _, y.1, ·.symm, .inl (.inl ⟨x, hx, .inl rfl⟩)⟩) (⟨_, _, y.2, ·.symm, .inl (.inl ⟨x, hx, .inr rfl⟩)⟩)
    · obtain ⟨x, hx, y⟩ := forall₂_right h.linear hb
      exact ⟨_, _, y, e, .inl (.inr ⟨x, hx, rfl⟩)⟩
  · obtain ⟨x, hx, y⟩ := forall₂_right h.wire (Option.mem_toList.2 hb)
    exact ⟨_, _, y, e, .inr (.inl ⟨x, Option.mem_toList.1 hx, rfl⟩)⟩
  · obtain ⟨x, hx, _, _, rfl, y⟩ := forall₂_right h.dot (Option.mem_toList.2 he)
    exact o.elim (⟨_, _, y.1, ·, .inr (.inr ⟨x, Option.mem_toList.1 hx, .inl rfl⟩)⟩) (⟨_, _, y.2, ·, .inr (.inr ⟨x, Option.mem_toList.1 hx, .inr rfl⟩)⟩)
/-- No place has a form, and under p the lines lie in their slots. -/
def Copying (p : Prop) (P : Plan) : Prop := (∀ s ∈ P.steps.val, s.form = none) ∧
  (p → ∀ L ∈ P.lines.val, ∀ w ∈ rowWires { L with parts := .new _ }, ∃ s ∈ L.slot, At P s w)
theorem Copying.copy (x : Copying p c.plan) (S : Sound c n) {i : Usize} (hx : (Call.copy P i t).Ok c) (hc : n + (Call.copy P i t).cost c < 2 ^ 31)
    (al : p → Aligned P) : Copying p (importLine P i.val (c, t)).2.1.plan := by
  obtain ⟨-, -, -, -, hi, st, cp⟩ := hx
  simp only [Call.cost, Call.adds] at hc
  have := S.firm.lengths
  have := S.firm.lines_le
  obtain ⟨s, K, a, M, e⟩ := import_parts (P := P) i.val c t ⟨by simp only; omega, by simp only; omega⟩
  have sl (y : p) := (al y).lines _ (line_mem hi)
  generalize line P i.val = L at *
  obtain ⟨N, a1, -⟩ := a.nodes
  obtain ⟨l, a4, -, a5⟩ := a.wires
  have sm : s.1 = { c with plan.nodes := s.1.plan.nodes } := a.same.1
  have old {k w} (h : At c.plan k w) : At s.1.plan k w := ⟨by simp [a1]; have := h.1; omega, by rw [← h.2]; unfold node; rw [a1, get_left _ h.1]⟩
  have row (d : Program) (u) (e1 : d.plan.lines = c.plan.lines) (e2 : d.plan.nodes = s.1.plan.nodes) (e3 : d.plan.steps = c.plan.steps) :
      Copying p (addRow { K with «public» := u } d).plan := by
    refine ⟨e3 ▸ x.1, fun y J hJ w hw => ?_⟩
    unfold At node
    rw [show (addRow _ d).plan.nodes = _ from e2]
    rcases List.mem_append.1 (snoc_val (v := d.plan.lines) _ (by rw [e1]; omega) ▸ hJ) with o | o
    · exact (x.2 y J (e1 ▸ o) w hw).imp fun _ q => ⟨q.1, old q.2⟩
    obtain rfl := List.mem_singleton.1 o
    obtain ⟨a', b, o, rfl, m⟩ := mirror_back M st hw
    unfold Img at o
    refine ⟨_, M.same.2.2.1.trans (sl y _ m), (List.mem_append.1 (a4 ▸ o)).elim (fun o => old ⟨(cp.wires _ o).2.1.1, (cp.wires _ o).2.2.2.2.1⟩) fun o => ?_⟩
    exact ⟨(a5 _ o).2.2.1, (congrArg Node.slot (a5 _ o).2.2.2 :)⟩
  rw [e]
  split
  exacts [row _ _ (by rw [sm]) rfl (by rw [sm]), row _ _ (by rw [sm]; rfl) rfl (by rw [sm]; rfl)]
theorem Copying.settle (x : Copying p c.plan) (h : Firm c n) : Copying p (Full.settle c).plan := by
  have := h.lines_le; have := h.small
  refine ⟨x.1, fun y L hL => ?_⟩
  have e : (Full.settle c).plan.lines.val.map strip = c.plan.lines.val.map strip := Full.later_bare _ _ strip _ (by omega) fun _ => rfl
  obtain ⟨k, hk, e⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := strip) hL)
  have : ∀ w ∈ rowWires { strip k with parts := .new _ }, ∃ s ∈ (strip k).slot, At c.plan s w := x.2 y k hk
  rw [e] at this
  exact this
theorem Copying.tally (x : Copying p c.plan) (h : Firm c n) {u r : Usize} (hs : n + r.val + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) : Copying p (tally u r c).2.plan := by
  have y : Copying p (taking' c u).plan := x.settle h
  obtain ⟨a, -⟩ := neat_tallied (firm_taking h u) (uncovered_fits (Full.settle c) u.val) hs
  obtain ⟨-, z, -⟩ := tallied_same (firm_taking h u) (uncovered_fits (Full.settle c) u.val) hs
  rw [tally_eq]
  generalize (tallied _ _ (taking' c u)).2 = e at *
  exact ⟨fun s hs => (z s hs).elim (y.1 s) id, fun q L hL w hw =>
    (y.2 q L (by simpa only [a.lines, List.append_nil] using hL) w hw).imp fun _ v => ⟨v.1, v.2.up a.up⟩⟩
theorem copying_lines {D : Draft} {l : List Plan} (hQ : FirmOk P ∧ P.run = true ∧ P.terms = D.terms) (al : p → Aligned P) {S : ℕ} (c₀ : Program) (L : List ℕ)
    (hL : ∀ i ∈ L, i < P.lines.val.length ∧ (line P i).form.star = none) : ∀ {n c t T}, Keeping D l n c → Copied P c t →
      let k := (L.map fun i => (Call.copy P (word i) ⟨vec [], vec []⟩).cost c₀).sum
      t.wires.val.length ≤ T → t.publics.val.length ≤ T → T + k ≤ S → 3 * S ≤ n → n + k + 3 * S < 2 ^ 31 → Copying p c.plan →
      Copying p (L.forM (importLine P) (c, t)).2.1.plan := by
  induction L with
  | nil => exact fun _ _ _ _ _ _ _ x => x
  | cons i L ih =>
    intro n c t T h k
    dsimp only
    intro h1 h2 h3 h4 h5 x
    obtain ⟨⟨i1, i2⟩, hL'⟩ := List.forall_mem_cons.1 hL
    obtain ⟨e, c1, c2, c3⟩ := Proof.Audit.cost_eq i1 c c₀ t
    have g := Proof.Audit.adds_line P i (c, t)
    simp only [List.map_cons, List.sum_cons, Proof.Audit.Grows] at g h3 h5
    have ok : (Call.copy P (word i) t).Ok c := ⟨hQ.1, hQ.2.1, hQ.2.2.trans h.kind.1.symm, h.kind.2.2.1, e.symm ▸ i1, e.symm ▸ i2, k⟩
    have y := x.copy h.built.sound ok (by omega) al
    obtain ⟨k1, k2⟩ := Keeping.lines hQ (S := S) c₀ [i] (by simpa using ⟨i1, i2⟩) h k h1 h2 (by simp; omega) h4 (by simp; omega)
    rw [e] at y
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
    exact ih hL' (c := (importLine P i (c, t)).2.1) (t := (importLine P i (c, t)).2.2) (T := T + (Call.copy P (word i) ⟨vec [], vec []⟩).cost c₀) k1 k2 (by omega) (by omega) (by omega) (by omega) (by omega) y
theorem copying_draft {D : Draft} {l : List Plan} (h : Drafted D l n) : Copying (∀ Q ∈ l, Aligned Q) D.program.plan := by
  induction h with
  | new t U position n v a b =>
    simp [Copying, Full.named, Full.settle, Full.later, Build.need, audit, onFirm, among, Build.new]
  | @take D l n m P r a h hP yes h1 h2 ih =>
    have k := (keeping h).1
    unfold SeedEngineFirm.taking at yes ⊢
    dsimp only at yes ⊢
    split_ifs at yes ⊢ with q e
    obtain ⟨-, -, c3, -, -, c6, -⟩ := q
    rw [e]
    exact copying_lines ⟨hP, c6, c3⟩ (fun y => y P (by simp)) D.program (audited P r a) (fun i m => ⟨List.mem_range.1 (List.mem_of_mem_filter m),
      by have := List.mem_takeWhile_imp (e.symm ▸ m :); exact of_decide_eq_true this⟩) (n := n + 3 * copying D.program P r a) (T := 0)
      { k with built := Proof.Audit.built_mono k.built (by omega) (by omega), size := by have := k.size; omega } ⟨by simp, by simp⟩
      (by simp) (by simp) (zero_add _).le (by rw [← copying]; omega) (by rw [← copying]; omega) ⟨ih.1, fun y => ih.2 fun Q hQ => y Q (by simp [hQ])⟩
theorem draft_rules : DraftRules := fun d l n h => by
  intro c room P hP
  have k := (keeping h).1
  have cost : (Call.tally 0#usize 0#usize).cost d.program = 2 ^ 19 := by simp [Call.cost, Call.adds]
  have b : Built c (n + 2 ^ 19) := .call (.tally 0#usize 0#usize) k.built trivial (by rw [cost]) (by omega)
  obtain ⟨s, kinds, al, o⟩ := run_rules c ⟨_, b, trivial, room⟩ P hP
  have nz := Honest.Joins.rules_follow.2 d l n h room P hP
  have x : Copying (∀ Q ∈ l, Aligned Q) c.plan := (copying_draft h).tally k.built.sound.firm (by simp; omega)
  clear_value c
  replace x : Copying (∀ Q ∈ l, Aligned Q) P := by
    rw [← (grow_some hP).1, (grew b.sound.firm).same]
    exact x.settle b.sound.firm
  refine ⟨s, fun L hL => ?_, fun q => al fun L hL _ w hw => ?_,
    fun x e => o x e fun L hL _ j r => absurd r (nz L hL j)⟩
  · rcases kinds L hL with ⟨s, hs, y, -⟩ | ⟨s, hs, _, _, _, _, _, _, -, y, -⟩ | y
    exacts [(nomatch (x.1 s hs).symm.trans y), (nomatch (x.1 s hs).symm.trans y), y]
  · obtain ⟨_, y, -, rfl⟩ := x.2 q L hL w hw
    exact y

end Refine.SeedEngineFirm.Builder.Tidy

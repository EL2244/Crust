import LargeTables.Proof.Join.Blank.Pass.Frame
import LargeTables.Proof.Join.Blank.Forms

/-! # The forms of a pass -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {f f' : F.setting.Func}

theorem Funcs.symm (a : Funcs C' f f') : Funcs C' f' f :=
  ⟨a.ready.symm, a.salts.symm, a.joined.symm, a.passed.symm, fun r => (a.records r).symm, fun ρ l => (a.store ρ l).symm, fun g => (a.made g).symm,
    fun j g ρ x => (a.used j g ρ x).symm, fun l hl g => (a.known l hl g).symm⟩
theorem Funcs.order (a : Funcs C' f f') (i n) : orderOf f i n = orderOf f' i n := by
  unfold Over.orderOf; rw [← a.joined]
  cases f.joined i n with
  | none => rfl
  | some rid =>
    simp only [Option.bind_some]
    cases e : f.records rid with
    | none => have := a.records rid; rw [e] at this; rw [Option.map_eq_none_iff.1 this.symm]
    | some B => obtain ⟨B', e', tw⟩ := a.twin e; rw [e']; simp only [Option.bind_some, (veiled_eq tw).1]

namespace Case
variable (c : Case) (i : c.p.Party) (n : ℕ) (e : List c.F.setting.Pub) (a : c.F.setting.Vals) (y : c.F.setting.Vectors)
/-- The run may pass. -/
def Ready (f : c.F.setting.Func) (rid : c.F.Dg) (B : c.F.setting.Record) : Prop :=
  f.joined i n = some rid ∧ f.records rid = some B ∧ f.passed i n = none ∧ ∀ j ∉ c.C, (B.priv j).isSome
/-- The pass is the first one on its name. -/
def Fresh (f : c.F.setting.Func) (rid : c.F.Dg) (B : c.F.setting.Record) : Prop :=
  c.Ready i n f rid B ∧ B.first = none ∧ f.made (c.chained e 0 rid) = none ∧ B.prog.Within a
/-- The passes after a later or refused pass. -/
def later (f : c.F.setting.Func) : c.p.Party → ℕ → Option c.F.Dg :=
  if h : ∃ rid B, c.Ready i n f rid B ∧ B.first = some (c.chained e 0 rid) then put f.passed i n (some (c.chained e 0 h.choose)) else f.passed
/-- The copy after a first pass. -/
def opening (M : Mode c.F) (f : c.F.setting.Func) (rid : c.F.Dg) (B : c.F.setting.Record) (piece : c.F.setting.Vals) : c.F.setting.Func :=
  let f' := Over.firstAt f i n rid (c.chained e 0 rid) B (B.prog.outs c.C' (valuesOf c.C' f B piece a) y)
  if orderOf f i n = some .first then M.change f' (c.chained e 0 rid) else f'
variable {c i n e a} {f f' : c.F.setting.Func} {M : Mode c.F}
theorem Ready.twin (h : Funcs c.C' f f') {rid B} (r : c.Ready i n f rid B) : ∃ B', veiled c.C' B = veiled c.C' B' ∧ c.Ready i n f' rid B' := by
  obtain ⟨B', e', tw⟩ := h.twin r.2.1
  exact ⟨B', tw, h.joined ▸ r.1, e', h.passed ▸ r.2.2.1, fun j hj => (veiled_eq tw).2.2.2 j ▸ r.2.2.2 j hj⟩
theorem Fresh.twin (h : Funcs c.C' f f') {rid B} (r : c.Fresh i n e a f rid B) : ∃ B', veiled c.C' B = veiled c.C' B' ∧ c.Fresh i n e a f' rid B' := by
  obtain ⟨B', tw, r'⟩ := r.1.twin h
  refine ⟨B', tw, r', (veiled_eq tw).2.2.1 ▸ r.2.1, ?_, (veiled_eq tw).2.1 ▸ r.2.2.2⟩
  have := h.made (c.chained e 0 rid); rw [r.2.2.1] at this; simpa using this
theorem later_eq (h : Funcs c.C' f f') : c.later i n e f = c.later i n e f' := by
  have imp {f f' : c.F.setting.Func} (h : Funcs c.C' f f') : (∃ rid B, c.Ready i n f rid B ∧ B.first = some (c.chained e 0 rid)) →
      ∃ rid B, c.Ready i n f' rid B ∧ B.first = some (c.chained e 0 rid) := fun ⟨rid, B, r, g⟩ =>
    let ⟨B', tw, r'⟩ := r.twin h; ⟨rid, B', r', (veiled_eq tw).2.2.1 ▸ g⟩
  unfold later; split_ifs with h₁ h₂ h₂
  · obtain ⟨_, r, -⟩ := h₁.choose_spec; obtain ⟨_, r', -⟩ := h₂.choose_spec
    rw [h.passed, Option.some.inj (r.1.symm.trans (h.joined ▸ r'.1))]
  exacts [(h₂ (imp h h₁)).elim, (h₁ (imp h.symm h₂)).elim, h.passed]
theorem turn_fresh {u : Right c.F} {rid B} (r : c.Fresh i n e a u.1.2 rid B) : c.turn M (.engine (.pass i n e a y)) u =
    B.prog.pieces.map fun piece => ((), (u.1.1, c.opening i n e a y M u.1.2 rid B piece), u.2) := by
  rw [turn_engine, copy_pass, r.1.1]; simp only [Option.bind_some, r.1.2.1]
  rw [if_pos r.1.2.2, if_neg (by rw [r.2.1]; simp), if_pos r.2, PMF.map_comp, PMF.map_comp]
  congr 1; funext piece
  simp [comp, settled, opening, Over.firstAt, Setting.put, r.2.2.1]
theorem turn_later {u : Right c.F} (hw : Rewrites c.C' M.change) (h : c.Reached M u) (no : ¬ ∃ rid B, c.Fresh i n e a u.1.2 rid B) :
    c.turn M (.engine (.pass i n e a y)) u = .pure ((), (u.1.1, { u.1.2 with passed := c.later i n e u.1.2 }), u.2) := by
  have made {rid B g} (hr : u.1.2.records rid = some B) (hg : B.first = some g) : u.1.2.made g ≠ none := by
    obtain ⟨_, _, e⟩ := h.filled c.ok hw hr hg; rw [e]; simp
  have stay : c.settled M u.1.2 i n u.1.2 = u.1.2 := by
    unfold settled; cases hp : u.1.2.passed i n with
    | none => rfl
    | some g => obtain ⟨rid, B, -, hr, hg⟩ := h.1.passed i n g hp; simp [made hr hg]
  have fall (no' : ¬ ∃ rid B, c.Ready i n u.1.2 rid B ∧ B.first = some (c.chained e 0 rid)) :
      PMF.map (fun r : Unit × c.F.setting.Func => (r.1, (u.1.1, r.2), u.2)) (PMF.map (fun f' => ((), c.settled M u.1.2 i n f')) (.pure u.1.2)) =
        .pure ((), (u.1.1, { u.1.2 with passed := c.later i n e u.1.2 }), u.2) := by
    rw [PMF.pure_map, PMF.pure_map, stay, later, dif_neg no']
  rw [turn_engine, copy_pass]
  cases hj : u.1.2.joined i n with
  | none => exact fall fun ⟨_, _, r, _⟩ => by simp [r.1] at hj
  | some rid =>
    simp only [Option.bind_some]
    have one {rid' B'} (r : c.Ready i n u.1.2 rid' B') : rid' = rid := Option.some.inj (r.1.symm.trans hj)
    cases hr : u.1.2.records rid with
    | none => exact fall fun ⟨_, _, r, _⟩ => by have := r.2.1; rw [one r, hr] at this; cases this
    | some B =>
      have two {rid' B'} (r : c.Ready i n u.1.2 rid' B') : B' = B := Option.some.inj (r.2.1.symm.trans (one r ▸ hr))
      simp only; split_ifs with h₁ h₂ h₃
      · have ex : ∃ rid B, c.Ready i n u.1.2 rid B ∧ B.first = some (c.chained e 0 rid) := ⟨rid, B, ⟨hj, hr, h₁⟩, h₂⟩
        obtain ⟨_, r, -⟩ := ex.choose_spec
        rw [PMF.pure_map, PMF.pure_map, later, dif_pos ex, one r]
        simp [settled, Setting.put, made hr h₂]
      · exact (no ⟨rid, B, ⟨hj, hr, h₁⟩, h₃⟩).elim
      · exact fall fun ⟨_, _, r, g⟩ => h₂ (by rw [← two r, ← one r]; exact g)
      · exact fall fun ⟨_, _, r, _⟩ => h₁ ⟨r.2.2.1, two r ▸ r.2.2.2⟩
end Case

end LargeTables.Run.Blank

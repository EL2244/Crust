import NistP.Cores.A64P384.Recode
import NistP.Cores.P384Adx.BaseTop
/-!
# [k] G: the comb of `Models.P384Adx` in its twin form, with a recoding of its own
-/
set_option exponentiation.threshold 400
namespace NistP.Cores.A64P384
open Isa NistP.Word Isa.Word NistP.Models.P384Adx NistP.Shell NistP.Arith NistP.Arith.Net NistP.Cores.P384Adx

theorem signs_ok (F : Calls) (c : Form) : P384Adx.Recodes c ((signsFn (255#64 <<< (8 * (c.top - 8)))).eval F) := fun x _ lt => by
  obtain ⟨a, b, d⟩ := signs_words F (255#64 <<< (8 * (c.top - 8))) x lt
  refine ⟨a.trans ?_, b, d⟩
  rw [signs, Models.Portable.halved, Nat.shiftRight_eq_div_pow, show 2 ^ 384 = 2 ^ (384 - 1) * 2 ^ 1 from rfl, Nat.add_mul_div_right _ _ (by decide)]
  rfl

variable {q : Parts} {F : Calls} {sel pick core : Fn} {Pa Pb Pd : List W → Prop}

theorem coreBase_small (h : q.check smallForm 5 12 pick core = true)
    (hsel : smallForm.selectOk smallTables sel = true) (hl : sel.outs.length = 636)
    (hr : ∀ x, F.fn q.recode x = (signsFn 0xff0000000000).eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x)
    (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Refines P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) Pa (topChain true).eval)
    (hb : Refines P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) Pb (columnChain true).eval)
    (hd : Refines P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) Pd lastChain.eval) :
    CoreBase P384 fmt384 (core.eval F) := by
  simp only [Parts.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hne⟩, l1⟩, l2⟩, l3⟩, h⟩ := h
  have p := pick_meets (r := q.recode) (s := q.select) (show smallForm.Wf by unfold Form.Wf; decide) (by decide) (by decide)
    small_tables (Form.selects hsel F) hl (funext hr ▸ signs_ok F smallForm) hs true
  have := core_of (n₀ := 5) (m := 12) hne (funext hp ▸ p) (top_meets (ls := smallTables) ha l1) (column_meets hb l2) (last_meets hd l3)
    (small_rows _ _) rfl h
  intro x hx
  obtain ⟨h0, h1⟩ := scalar_range hx
  obtain ⟨X, Y, Z, e, j⟩ := coreBase_shipped true h0 h1
  refine ⟨(this x hx).1, ?_⟩
  have e' := (this x hx).2.trans ((small_model ..).trans e)
  beta_reduce
  rw [e']
  exact j

theorem coreBase_selects (h : q.check largeForm 4 11 pick core = true)
    (hsel : largeForm.Selects largeTables F sel) (hl : sel.outs.length = 576)
    (hr : ∀ x, F.fn q.recode x = (signsFn 0xff000000).eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x)
    (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Refines P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) Pa firstChain.eval)
    (hb : Refines P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) Pb (columnChain true).eval)
    (hd : Refines P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) Pd lastChain.eval) :
    CoreBase P384 fmt384 (core.eval F) := by
  simp only [Parts.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hne⟩, l1⟩, l2⟩, l3⟩, h⟩ := h
  have p := pick_meets (r := q.recode) (s := q.select) (show largeForm.Wf by unfold Form.Wf; decide) (by decide) (by decide)
    large_tables hsel hl (funext hr ▸ signs_ok F largeForm) hs true
  have := core_of (n₀ := 4) (m := 11) hne (funext hp ▸ p) (first_meets (ls := largeTables) (twin := true) ha l1) (column_meets hb l2) (last_meets hd l3)
    (large_rows _ _) rfl h
  intro x hx
  obtain ⟨h0, h1⟩ := scalar_range hx
  obtain ⟨X, Y, Z, e, j⟩ := coreBaseLarge_shipped true h0 h1
  refine ⟨(this x hx).1, ?_⟩
  have e' := (this x hx).2.trans ((large_model ..).trans e)
  beta_reduce
  rw [e']
  exact j

theorem coreBase_large (h : q.check largeForm 4 11 pick core = true) (hsel : largeForm.selectOk largeTables sel = true) (hl : sel.outs.length = 576)
    (hr : ∀ x, F.fn q.recode x = (signsFn 0xff000000).eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x) (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Refines P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) Pa firstChain.eval)
    (hb : Refines P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) Pb (columnChain true).eval)
    (hd : Refines P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) Pd lastChain.eval) : CoreBase P384 fmt384 (core.eval F) :=
  coreBase_selects h (Form.selects hsel F) hl hr hs hp ha hb hd

end NistP.Cores.A64P384

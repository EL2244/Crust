import Stateless.Steps.Proof.Realizes.Cells.Calm
import Stateless.Steps.Proof.Realizes.Ahead
/-! # The host of the tables

Calls of cells commute with all calls of `base`. The chance that a cell has a property, given the cells drawn so far, is even.
So a test on cells that no answer reads may be taken on cells that are not drawn yet (`mean_hidden`). -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
variable {P : Setup} {α : Type} (Cl : Table P → B64 → Inst P → Prop)

/-- The calls of cells. -/
def IsCell : Base P → Prop | .inr (.inr _) => True | _ => False
theorem Hidden.isCell : ∀ z : Base P, Hidden z → IsCell z
  | .inr (.inr _), _ => trivial | .inl _, h | .inr (.inl _), h => h
theorem base_commutes : Commutes (base Cl) IsCell := by
  rintro (_ | _ | z) hz x β φ
  iterate 2 exact hz.elim
  rcases x with x | x | x <;> simp only [base, mean_map]
  iterate 2 exact mean_comm _ _ _
  exact ro_comm (Cell.law P) z x β.C fun r => φ (r.1, { β with C := r.2 })
theorem even_base {F : Table P → Prop → Tab (Cell.Reply P) → ℝ≥0∞} (e : ∀ T b, Even (ro (Cell.law P)) (fun _ => True) (F T b)) :
    Even (base Cl) IsCell fun β => F β.T β.bad β.C := by
  rintro (_ | _ | z) hz β
  iterate 2 exact hz.elim
  simp only [base, mean_map]; exact e _ _ z trivial _

/-- The chance that the cell `z` has the property `E`, given the cells `C`. -/
def chance (z : Cell P) (E : Cell.Reply P z → Prop) (C : Tab (Cell.Reply P)) : ℝ≥0∞ :=
  mean (ro (Cell.law P) z C) fun r => ind (E r.1)
theorem even_chance (z : Cell P) (E : Cell.Reply P z → Prop) : Even (ro (Cell.law P)) (fun _ => True) (chance z E) :=
  fun z' _ C => (ro_comm (Cell.law P) z' z C _).trans (by simp only [mean_const, chance])
section
variable {z : Cell P} {E : Cell.Reply P z → Prop} {C C' : Tab (Cell.Reply P)}
theorem chance_some {v} (h : C z = some v) : chance z E C = ind (E v) := by rw [chance, ro_some _ h, mean_pure]
theorem chance_none (h : C z = none) : chance z E C = mean (Cell.law P z) fun v => ind (E v) := by
  rw [chance, ro_none _ h, mean_map]
theorem chance_congr (h : C z = C' z) : chance z E C = chance z E C' := by
  rcases e : C' z with _ | v
  · rw [chance_none e, chance_none (h.trans e)]
  · rw [chance_some e, chance_some (h.trans e)]
end
theorem mean_B32 (t : B32) : mean (unif B32) (fun v => ind (v = t)) = 1 / 2 ^ 256 := by
  rw [mean_ind_eq, unif_apply, one_div]; congr 1; simp [B32]; norm_num

variable {Cl}
theorem mem_cell {z : Cell P} {β : Tabs P} {r} (h : r ∈ (base Cl (.inr (.inr z)) β).support) :
    r.2 = { β with C := update β.C z (some r.1) } := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [(mem_ro _ hy).1]
theorem mem_other {x : Base P} (hx : ¬ IsCell x) {β : Tabs P} {r} (h : r ∈ (base Cl x β).support) : r.2.C = β.C := by
  rcases x with x | x | x
  iterate 2 obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  exact (hx trivial).elim
/-- A call leaves the other cells as they are. -/
theorem mem_base {x : Base P} {β : Tabs P} {r} (h : r ∈ (base Cl x β).support) {z : Cell P} (hz : x ≠ .inr (.inr z)) :
    r.2.C z = β.C z := by
  by_cases hx : IsCell x
  · rcases x with _ | _ | x
    iterate 2 exact hx.elim
    rw [mem_cell h]; exact update_of_ne (fun e : z = x => hz (by rw [e])) _ _
  · rw [mem_other hx h]

/-- The tables with the hidden cells cleared. -/
def clear (β : Tabs P) : Tabs P := { β with C := fun z => if Hidden (P := P) (.inr (.inr z)) then none else β.C z }
theorem tabs_ext {β β' : Tabs P} (a : β.T = β'.T) (b : β.bad = β'.bad) (c : β.S = β'.S) (d : β.C = β'.C) : β = β' := by
  cases β; cases β'; simp_all
theorem blind_clear {q : OnBase P α} (b : Blind Hidden q) {ψ : α × Tabs P → ℝ≥0∞} (e : ∀ a, Even (base Cl) IsCell fun s => ψ (a, s))
    {β : Tabs P} (hβ : clear β = β) : mean (lawWith (base Cl) q β) ψ = mean (lawWith (base Cl) q β) fun r => ψ (r.1, clear r.2) := by
  refine b.clear ((base_commutes Cl).mono Hidden.isCell) (fun x hx β r hr => ?_) (fun x hx β hβ r hr => ?_)
    (fun a => (e a).mono Hidden.isCell) hβ
  · have c (z) (hz : ¬ Hidden (P := P) (.inr (.inr z))) := mem_base hr (z := z) fun e => hz (e ▸ hx)
    rcases x with _ | _ | x
    iterate 2 exact hx.elim
    refine tabs_ext ?_ ?_ ?_ (funext fun z => ?_)
    iterate 3 rw [mem_cell hr]; rfl
    simp only [clear]; split_ifs with hz
    exacts [rfl, c z hz]
  · refine tabs_ext rfl rfl rfl (funext fun z => ?_)
    simp only [clear]; split_ifs with hz
    · rw [mem_base hr fun e => hx (e ▸ hz), ← hβ]; exact (if_pos hz).symm
    · rfl

/-! ## The whole run as one program -/
variable {Memo τ : Type} (J : Party) (held : Held P) (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ))
/-- The ideal answers and the other operations, as programs on the tables. -/
abbrev both := joint (fun x g => (answer J held x).run g) e
theorem both_blind : ∀ x u, Blind Hidden (both J held e x u)
  | .inl x, u => (answer_reads J held u.1 x).1.map _
  | .inr _, _ => fun _ => trivial
theorem both_cost {p : Code P Memo α} {Q : ℕ} (hp : p.Spent Op.cost Q) (u) : (p.serve (both J held e) u).Calls counted Q := by
  induction p generalizing Q u with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) u
  | ask x k ih =>
    refine Prog.Calls.bind_le (a := Op.cost x) ?_ (fun r => ih r.1 (hp.2 r.1) r.2) (Nat.add_sub_cancel' hp.1).le
    rcases x with x | x
    · exact .map ((answer_reads J held u.1 x).2.1.mono (by cases x <;> rfl))
    · exact .map (.sample _ _)
theorem both_eta (p : Code P Memo α) {u} (hu : EtaOk u.1.1) : Leaves (fun r => EtaOk r.2.1.1) (p.serve (both J held e) u) := by
  induction p generalizing u with
  | ret a => exact hu
  | draw l k ih => exact fun b => ih b hu
  | ask x k ih =>
    refine leaves_bind (A := fun r => EtaOk r.2.1.1) ?_ fun r hr => ih r.1 hr
    rcases x with x | x
    · show Leaves _ (_ >>= _); exact leaves_bind (answer_reads J held u.1 x).2.2 fun r hr => hr hu
    · exact fun _ => hu
/-- **Hidden cells.** An event below a value that is even in the cells is as likely as that value on cells that are not drawn. -/
theorem mean_hidden (p : Code P Memo α) (t : τ) {E : St P → Prop} {F : Log P → Table P → Prop → Tab (Cell.Reply P) → ℝ≥0∞}
    (even : ∀ L T b, Even (ro (Cell.law P)) (fun _ => True) (F L T b)) {B : ℝ≥0∞}
    (below : ∀ r ∈ (lawWith (base Cl) (p.serve (both J held e) (St.init.1, t)) St.init.2).support,
      (E (r.1.2.1, r.2) → 1 ≤ F r.1.2.1.1 r.2.T r.2.bad r.2.C) ∧ F r.1.2.1.1 r.2.T r.2.bad (clear r.2).C ≤ B) :
    mean (lawWith (world (ideal J held Cl) e) p (St.init, t)) (fun r => ind (E r.2.1)) ≤ B := by
  refine (mean_world (base Cl) _ e p St.init.1 St.init.2 t _).le.trans ?_
  refine (mean_mono (g' := fun r => F r.1.2.1.1 r.2.T r.2.bad r.2.C) _ fun r hr => ?_).trans ?_
  · by_cases h : E (r.1.2.1, r.2)
    · exact (ind_le_one _).trans ((below r hr).1 h)
    · exact (ind_neg h).le.trans zero_le
  refine (blind_clear (β := St.init.2) (Blind.serve (both_blind J held e) p _) (fun a => even_base Cl (even a.2.1.1))
    (tabs_ext rfl rfl rfl (funext fun _ => ite_self _))).le.trans ?_
  exact mean_le _ fun r hr => (below r hr).2
end Stateless.Steps.Ops.Cells

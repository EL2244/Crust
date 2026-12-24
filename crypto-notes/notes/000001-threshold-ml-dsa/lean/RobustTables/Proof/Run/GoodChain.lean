import RobustTables.Proof.Run.Plan

/-! # The run for `u`: views in the table of the chain -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
open SeedEngine.Proof.Chain (Leads Tb)

section Tables
variable {N Dg Str Co : Type} {T T' : Tb N Dg Str Co} {x x' : N} {g₀ g g' : Dg} {t t' : List (Str × Co)}
/-- The second table holds all that the first holds. -/
def Extends (T T' : Tb N Dg Str Co) : Prop := ∀ z a, T z = some a → T' z = some a
theorem Extends.refl (T : Tb N Dg Str Co) : Extends T T := fun _ _ h => h
theorem Extends.clean (e : Extends T T') (h : Proof.Chain.Clean T') : Proof.Chain.Clean T :=
  fun z z' a a' h₁ h₂ k => h z z' a a' (e _ _ h₁) (e _ _ h₂) k
/-- A first digest and a transcript fix the last digest. -/
theorem leads_fun (c : Leads T x g₀ g t) (c' : Leads T x' g₀ g' t) : g = g' := by
  induction c generalizing g' with
  | base h => exact (c'.nil rfl).symm
  | @step g₁ g₂ t e k c h ih =>
    generalize ht : t ++ [(e, k)] = s at c'
    cases c' with
    | base => simp at ht
    | step d h' =>
      obtain ⟨rfl, e'⟩ := List.append_inj' ht rfl
      cases e'
      obtain rfl := ih d
      rw [h] at h'; cases h'; rfl
theorem leads_prefix (c : Leads T x g₀ g t') (h : t <+: t') : ∃ g', Leads T x g₀ g' t := by
  induction c with
  | base k => obtain rfl := List.prefix_nil.1 h; exact ⟨_, .base k⟩
  | step c k ih =>
    rcases List.prefix_concat_iff.1 h with rfl | h
    · exact ⟨_, .step c k⟩
    · exact ih h
end Tables

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {P P' : Pub Y C} {b b' : Name} {u u' u'' : Y.Sight}
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem sight_ext (h₁ : u.name = u'.name) (h₂ : u.last = u'.last) (h₃ : u.said = u'.said) : u = u' := by
  cases u; cases u'; simp_all
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Before.refl (u : Y.Sight) : Before u u := ⟨rfl, List.prefix_refl _⟩
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Before.trans (h : Before u u') (h' : Before u' u'') : Before u u'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Before.le (h : Before u u') : u.said.length ≤ u'.said.length := h.2.length_le
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Before.coin (h : Before u u') {i : ℕ} (hi : i + 1 < u.said.length) : u.coin i = u'.coin i := by
  obtain ⟨t, e⟩ := h.2
  simp only [Sight.coin, ← e, List.getElem?_append_left hi]
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Fair.before (f : Fair u' b) (h : Before u u') : Fair u b := fun i hi k => h.coin k ▸ f i hi (k.trans_le h.le)
theorem Reach.mono (r : Reach P b u) (e : Extends P.ch P'.ch) : Reach P' b u := r.imp fun _ c => c.mono e
/-- In a clean table the last digest fixes the batch and the view. -/
theorem Reach.unique (hc : P.Clean) (r : Reach P b u) (r' : Reach P b' u') (e : u.last = u'.last) : b = b' ∧ u = u' := by
  obtain ⟨x, c⟩ := r; obtain ⟨x', c'⟩ := r'
  obtain ⟨e₁, e₂, e₃⟩ := c.unique hc c' e
  exact ⟨(Prod.mk.inj e₁).1, sight_ext e₂ e e₃⟩
/-- In a clean table the name fixes the batch. -/
theorem Reach.batch (hc : P.Clean) (r : Reach P b u) (r' : Reach P b' u') (e : u.name = u'.name) : b = b' := by
  obtain ⟨x, c⟩ := r; obtain ⟨x', c'⟩ := r'
  exact (Prod.mk.inj ((Leads.base c.name).unique hc (.base c'.name) e).1).1
/-- An earlier state of a view that the smaller table holds stands in the smaller table. -/
theorem Reach.back (r : Reach P' b u) (r' : Reach P b' u') (e : Extends P.ch P'.ch) (h : Before u u') : Reach P b' u := by
  obtain ⟨x, c⟩ := r; obtain ⟨x', c'⟩ := r'
  obtain ⟨g, d⟩ := leads_prefix c' h.2
  rw [← h.1] at d
  exact ⟨x', leads_fun c (d.mono e) ▸ d⟩
theorem Reach.eq_of_before (r : Reach P b u) (r' : Reach P b' u') (h : Before u u') (l : u'.said.length ≤ u.said.length) : u = u' := by
  obtain ⟨x, c⟩ := r; obtain ⟨x', c'⟩ := r'
  have e := h.2.eq_of_length_le l
  rw [← h.1, ← e] at c'
  exact sight_ext h.1 (leads_fun c c') e
/-- Each earlier state of a view stands in the table. -/
theorem Reach.cut (r : Reach P b u') {n : ℕ} (h : n ≤ u'.said.length) : ∃ u, Reach P b u ∧ Before u u' ∧ u.said.length = n := by
  obtain ⟨x, c⟩ := r
  obtain ⟨g, d⟩ := leads_prefix c (List.take_prefix n _)
  exact ⟨⟨u'.name, g, u'.said.take n⟩, ⟨x, d⟩, ⟨rfl, List.take_prefix _ _⟩, by simp [h]⟩
theorem Reach.named (r : Reach P b u) : ∃ x, P.ch (.name (b, x)) ≠ none := r.imp fun _ c => by rw [c.name]; exact Option.some_ne_none _
theorem chainRo_extends {z T r} (h : r ∈ (chainRo (Y := Y) z T).support) : Extends T r.2 := Proof.Chain.ro_extends h
theorem chainRo_holds {z T r} (h : r ∈ (chainRo (Y := Y) z T).support) : r.2 z = some r.1 := Proof.Chain.ro_holds h
theorem chainRo_other {z T r} (h : r ∈ (chainRo (Y := Y) z T).support) {z'} (e : z' ≠ z) : r.2 z' = T z' := by
  rw [(mem_ro _ h).1, update_of_ne e]
/-- The view after one more reply. -/
def Sight.grown (u : Y.Sight) (y : Y.Reply) (a : Y.Dg × Y.Coins) : Y.Sight := { u with last := a.1, said := u.said ++ [(y, a.2)] }
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem before_grown (u : Y.Sight) (y a) : Before u (Sight.grown u y a) := ⟨rfl, List.prefix_append _ _⟩
theorem Reach.grown (r : Reach P b u) {y a} (h : P.ch (.step (u.said.length + 1) u.last y) = some a) : Reach P b (Sight.grown u y a) :=
  r.imp fun _ c => .step c h
theorem Reach.start {x g} (h : P.ch (.name (b, x)) = some g) : Reach P b ⟨g, g, []⟩ := ⟨x, .base h⟩

end RobustTables.Run

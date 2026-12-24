import HelpedWhiteout.Statement.Book
/-! # The ledger machine on small types: equality and the tests of a step are decidable -/
noncomputable section
namespace HelpedWhiteout.Book
open Finset Function
variable {n : ℕ}
abbrev Led (n : ℕ) := Ledger n ℕ Unit
abbrev Bat (n : ℕ) := Batch n ℕ Unit
abbrev Req (n : ℕ) := Request n ℕ Unit
abbrev Ev (n : ℕ) := Event n ℕ Unit Unit Unit
abbrev St (n : ℕ) := State n ℕ Unit Unit Unit
abbrev Mv (n : ℕ) := Move n ℕ Unit Unit Unit

instance : DecidableEq (Triple n ℕ) := fun a b =>
  decidable_of_iff (a.rid = b.rid ∧ a.K = b.K ∧ a.S = b.S) (by cases a; cases b; simp; tauto)
instance : DecidableEq (Led n) := fun a b =>
  decidable_of_iff (a.U () = b.U () ∧ a.O = b.O) (by cases a; cases b; simp [funext_iff, Unique.forall_iff])
instance : DecidableEq (Bat n) := fun a b =>
  decidable_of_iff (a.rid = b.rid ∧ a.K = b.K ∧ a.M = b.M ∧ a.S = b.S ∧ a.nonce = b.nonce ∧ a.led = b.led)
    (by obtain ⟨⟨⟩⟩ := a; obtain ⟨⟨⟩⟩ := b; simp; tauto)
instance : DecidableEq (Req n) := fun a b =>
  decidable_of_iff (a.rid = b.rid ∧ a.k = b.k ∧ a.L = b.L) (by cases a; cases b; simp)
def Event.same : Ev n → Ev n → Bool
  | .restore i, .restore j => i = j
  | .hello i x, .hello j y => i = j ∧ x = y
  | .wrote i x, .wrote j y => i = j ∧ x = y
  | .dealt i b x o, .dealt j c y p => i = j ∧ b = c ∧ x = y ∧ o = p
  | .sure i b, .sure j c => i = j ∧ b = c
  | .bound i b _ x, .bound j c _ y => i = j ∧ x = y ∧ b = c
  | .answered i x e, .answered j y f => i = j ∧ x = y ∧ e () = f ()
  | .closed i x e, .closed j y f => i = j ∧ x = y ∧ e () = f ()
  | _, _ => false
instance : DecidableEq (Ev n) := fun a b =>
  decidable_of_iff (a.same b = true) (by cases a <;> cases b <;> simp [Event.same, funext_iff] <;> tauto)
instance {α : Type} (o : Option α) : Decidable (o = none) := decidable_of_iff (o.isNone = true) Option.isNone_iff_eq_none

/-- The Deals of a history. -/
def deals (l : List (Ev n)) : List (Fin n × Bat n × Saved n ℕ Unit × Bool) :=
  l.filterMap fun | .dealt j b sv o => some (j, b, sv, o) | _ => none
theorem mem_deals {l : List (Ev n)} {d} : d ∈ deals l ↔ .dealt d.1 d.2.1 d.2.2.1 d.2.2.2 ∈ l := by
  rw [deals, List.mem_filterMap]
  refine ⟨fun ⟨e, h, he⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases e <;> simp at he
  exact he ▸ h
variable (l : List (Ev n))
instance allDeals (P : Fin n → Bat n → Saved n ℕ Unit → Bool → Prop) [∀ j b sv o, Decidable (P j b sv o)] :
    Decidable (∀ j b sv o, Event.dealt j b sv o ∈ l → P j b sv o) :=
  decidable_of_iff (∀ d ∈ deals l, P d.1 d.2.1 d.2.2.1 d.2.2.2) (by simp [mem_deals])
instance (i sv) : Decidable (∃ b o, Event.dealt i b sv o ∈ l) :=
  decidable_of_iff (∃ d ∈ deals l, d.1 = i ∧ d.2.2.1 = sv) (by simp [mem_deals])
instance (i b) : Decidable (∃ sv o, Event.dealt i b sv o ∈ l) :=
  decidable_of_iff (∃ d ∈ deals l, d.1 = i ∧ d.2.1 = b) (by simp [mem_deals])
instance (i rid) : Decidable (∃ b sv o, Event.dealt i b sv o ∈ l ∧ b.rid = rid) :=
  decidable_of_iff (∃ d ∈ deals l, d.1 = i ∧ d.2.1.rid = rid) (by simp [mem_deals])
instance (b b') : Decidable (InTurn l b b') :=
  decidable_of_iff (∃ d ∈ deals l, d.2.1 = b ∧ ∃ d' ∈ deals l, d'.1 = d.1 ∧ d'.2.1 = b' ∧ d.2.2.1 <:+ d'.2.2.1.tail) (by
    simp only [InTurn, mem_deals]
    exact ⟨fun ⟨d, h, e, d', h', e1, e2, s⟩ => ⟨_, _, _, _, _, e ▸ h, e1 ▸ e2 ▸ h', s⟩,
      fun ⟨j, sv, o, sv', o', h, h', s⟩ => ⟨(j, b, sv, o), h, rfl, (j, b', sv', o'), h', rfl, rfl, s⟩⟩)
instance (P : Fin n → Req n → (Unit → ℕ) → Prop) [∀ i rq e, Decidable (P i rq e)] :
    Decidable (∀ i rq e, Event.answered i rq e ∈ l → P i rq e) :=
  decidable_of_iff (∀ x ∈ l.filterMap fun | .answered i rq e => some (i, rq, e) | _ => none, P x.1 x.2.1 x.2.2) (by
    simp only [List.mem_filterMap]
    refine ⟨fun h i rq e he => h (i, rq, e) ⟨_, he, rfl⟩, fun h x ⟨e, he, hx⟩ => ?_⟩
    cases e <;> simp at hx
    exact hx ▸ h _ _ _ he)
variable (B : Board n) (keeps : Rule → Bool) (s : St n)
instance (b) : Decidable (Dealt B l b) := by unfold Dealt; infer_instance
instance (P : Bat n → Prop) [DecidablePred P] : Decidable (∃ b, Dealt B l b ∧ P b) :=
  decidable_of_iff (∃ d ∈ deals l, P d.2.1 ∧ Dealt B l d.2.1) (by
    refine ⟨fun ⟨d, _, p, h⟩ => ⟨_, h, p⟩, fun ⟨b, h, p⟩ => ?_⟩
    obtain ⟨j, hj⟩ := h.1
    obtain ⟨sv, o, e⟩ := h.2 j hj
    exact ⟨(j, b, sv, o), mem_deals.2 e, p, h⟩)
instance (rq) : Decidable (Complete B l rq) :=
  decidable_of_iff (∃ b ∈ l.filterMap fun | .bound _ b _ _ => some b | _ => none,
      b.rid = rq.rid ∧ (b.S \ B.C).Nonempty ∧ ∀ i ∈ b.S \ B.C, .bound i b () rq ∈ l) (by
    refine ⟨fun ⟨b, _, e, h, g⟩ => ⟨b, e, h, fun i hi => ⟨_, g i hi⟩⟩, fun ⟨b, e, ⟨i, hi⟩, g⟩ => ?_⟩
    exact ⟨b, List.mem_filterMap.2 ⟨_, (g i hi).choose_spec, rfl⟩, e, ⟨i, hi⟩, fun i hi => (g i hi).choose_spec⟩)
instance (g) : Decidable (Steady B l g) :=
  decidable_of_iff (#{j | j ∉ B.C ∧ .restore j ∈ l} ≤ g) (by unfold Steady; congr!)
instance (j) : Decidable (Recovering B l j) :=
  decidable_of_iff (∃ k < l.length, l[k]? = some (.restore j) ∧ ¬ ∃ b, Dealt B l b ∧ j ∈ b.M ∧ .hello j (b.nonce j) ∈ l.take k) (by
    refine ⟨fun ⟨k, hk, e, h⟩ => ⟨l.take k, l.drop (k + 1), ?_, h⟩, fun ⟨l₁, l₂, e, h⟩ => ⟨l₁.length, by simp [e], by simp [e], ?_⟩⟩
    · rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
      rw [← e, List.getElem_cons_drop, List.take_append_drop]
    · rwa [show l.take l₁.length = l₁ by simp [e]])
instance (g) : Decidable (Recovers B l g) :=
  decidable_of_iff ((∀ l' ∈ l.tails, #{j | j ∉ B.C ∧ Recovering B l' j} ≤ g) ∧ ∀ j b sv o, .dealt j b sv o ∈ l → o = false) (by
    unfold Recovers; simp only [List.mem_tails]; congr!)
instance : Decidable B.Sound := by unfold Board.Sound; infer_instance
instance (r : Order n ℕ Unit) : Decidable (B.Shape r) := by unfold Board.Shape; infer_instance
instance (r : Order n ℕ Unit) : Decidable (B.Room r) := by unfold Board.Room; infer_instance
instance (p b) : Decidable (Deals B keeps s p b) := by unfold Deals; infer_instance
instance (x) : Decidable (Ok B keeps s x) := by cases x <;> unfold Ok <;> infer_instance
instance (x) : Decidable (Ideal B keeps s x) := by cases x <;> unfold Ideal <;> infer_instance
end HelpedWhiteout.Book

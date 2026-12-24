import Moulin.Proof.Majority.End.AimFlow
noncomputable section
namespace Moulin.Engine.Maj.End
open Classical Finset
variable {G : Setup} {ρ : Rules G} {w w' w'' : World G}

structure Grows (a b : Run G) : Prop where
  seat : b.seat = a.seat
  task : b.dg.t = a.dg.t
  past : a.dg.past <:+ b.dg.past
  two : 2 ≤ a.dg.past.length → b.own.named = a.own.named ∧ b.own.handed = a.own.handed ∧ b.lo = a.lo
  three : 3 ≤ a.dg.past.length → b.own.off = a.own.off
def Nonced (c : ℕ) (b : Run G) : Prop := ∀ r ∈ b.dg.past.getLast?, r.nonces b.seat = .inl c
structure Later (w w' : World G) : Prop where
  runs : ∀ (c : ℕ) a, w.runs[c]? = some a → ∃ b, w'.runs[c]? = some b ∧ Grows a b
  nonce : (∀ c a, w.runs[c]? = some a → Nonced c a) → ∀ c b, w'.runs[c]? = some b → Nonced c b
  tables : ∀ R, (w.tables.lookup R).isSome → w'.tables.lookup R = w.tables.lookup R
theorem Grows.refl (a : Run G) : Grows a a := ⟨rfl, rfl, List.suffix_rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
theorem Grows.trans {a b c : Run G} (h : Grows a b) (h' : Grows b c) : Grows a c := by
  have hl := h.past.length_le
  refine ⟨h'.seat.trans h.seat, h'.task.trans h.task, h.past.trans h'.past, fun n => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.two n
    obtain ⟨h4, h5, h6⟩ := h'.two (by omega)
    exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩
  · exact (h'.three (by omega)).trans (h.three n)
theorem Later.of_eq (hr : w'.runs = w.runs) (ht : w'.tables = w.tables) : Later w w' :=
  ⟨fun _ a h => ⟨a, hr ▸ h, .refl a⟩, fun h => hr ▸ h, fun _ _ => by rw [ht]⟩
theorem Later.refl (w : World G) : Later w w := .of_eq rfl rfl
theorem Later.trans (h : Later w w') (h' : Later w' w'') : Later w w'' := by
  refine ⟨fun c a ha => ?_, fun n => h'.nonce (h.nonce n), fun R hR => ?_⟩
  · obtain ⟨b, hb, g⟩ := h.runs c a ha
    obtain ⟨b', hb', g'⟩ := h'.runs c b hb
    exact ⟨b', hb', g.trans g'⟩
  · have := h.tables R hR
    rw [← this] at hR ⊢
    exact h'.tables R hR
theorem Later.set {c : ℕ} {a b : Run G} (ha : w.runs[c]? = some a) (g : Grows a b) (n : Nonced c a → Nonced c b)
    (hr : w'.runs = w.runs.set c b) (ht : w'.tables = w.tables) : Later w w' := by
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨fun i x hx => ?_, fun h i x hx => ?_, fun _ _ => by rw [ht]⟩
  · rw [hr]
    by_cases e : c = i
    · subst e
      obtain rfl : a = x := Option.some.inj (ha.symm.trans hx)
      exact ⟨b, List.getElem?_set_self hc, g⟩
    · exact ⟨x, (List.getElem?_set_ne e).trans hx, .refl x⟩
  · rw [hr] at hx
    by_cases e : c = i
    · subst e
      obtain rfl : b = x := Option.some.inj ((List.getElem?_set_self hc).symm.trans hx)
      exact n (h c a ha)
    · exact h i x ((List.getElem?_set_ne e).symm.trans hx)
theorem later_settle {c : ℕ} {a b : Run G} (ha : w.runs[c]? = some a) (g : Grows a b) (n : Nonced c a → Nonced c b)
    (p : Flow G (Kept G)) : Later w (w.settle ρ c b p).2 := by
  cases p <;> refine .set ha ?_ ?_ rfl rfl <;> first | exact ⟨g.seat, g.task, g.past, g.two, g.three⟩ | exact n
end Moulin.Engine.Maj.End

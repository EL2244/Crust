import LargeRobust.Statement.Blame

/-! # The gate, the locks and decoding: the premises are met, and each claim falls with a condition -/
noncomputable section
namespace LargeRobust.Witness
open SeedEngine Finset Function
open scoped Polynomial

/-- Two holders, with marks and prints that are the keys. The key of j toward l is k j. -/
def plain (k : Bool → Bool) : Run Bool Unit Bool Bool := ⟨fun j _ => k j, fun _ _ => id, fun _ => id⟩
/-- **The gate is met and names a cheater:** the corrupt end shows and signs another mark, the honest end shows its key, and the cheater alone is named. -/
theorem gate_met : let r := plain fun _ => true; let x : Run.Case Bool Bool := ⟨id, id, fun b => if b then some true else none⟩
    r.Follows {false} true false () x ∧ r.Shows {false} true false ∧ r.Names true false () true x false ∧ ¬ r.Names true false () true x true := by
  refine ⟨by rintro (_ | _) <;> simp [Run.pair, Run.own, plain], ⟨(), false, .inl rfl, by simp [Run.own, plain]⟩, .inr ⟨by simp, true, true, rfl, rfl, by simp [plain]⟩, ?_⟩
  rintro (z | ⟨-, (_ | _), k, hk, -, z⟩) <;> simp_all [plain]
/-- **Honest ends need one key.** If they hold two, the gate shows a key of an honest pair. -/
theorem gate_needs_key : (plain id).Shows ∅ true false := ⟨(), false, .inr rfl, by simp [Run.own, plain]⟩
/-- **The print must fix the key.** With one print for all keys, a cheater shows a second key, and the honest end is named. -/
theorem gate_needs_print : let r : Run Bool Unit Bool Bool := ⟨fun _ _ => true, fun _ _ => id, fun _ _ => true⟩; let x : Run.Case Bool Bool := ⟨id, id, some⟩
    r.Follows {false} true false () x ∧ r.Names true false () true x true :=
  ⟨by rintro (_ | _) <;> simp [Run.pair, Run.own], .inr ⟨by simp, false, false, rfl, rfl, by simp⟩⟩

/-- **The locks are met:** one preparer locks twice and is ready, or opens the part x after it is set. -/
theorem locks_met : (∃ s : Locks Unit, Relation.ReflTransGen (Locks.Step Set.univ) {} s ∧ s.ready.Nonempty) ∧
    ∃ s : Locks Unit, Relation.ReflTransGen (Locks.Step Set.univ) {} s ∧ s.set.Nonempty ∧ s.openX.Nonempty := by
  have all : (Set.univ : Set Unit) ⊆ insert () ∅ := fun _ _ => .inl rfl
  have one : Relation.ReflTransGen (Locks.Step (Set.univ : Set Unit)) {} { first := insert () ∅ } := .single (.first trivial id)
  have two := one.tail (.set (j := ()) (Or.inl rfl) all)
  have three := two.tail (.second (j := ()) (Or.inl rfl) id)
  exact ⟨⟨_, three.tail (.ready (j := ()) (Or.inl rfl) all), (), Or.inl rfl⟩, _, two.tail (.open (j := ()) trivial id), ⟨(), Or.inl rfl⟩, (), Or.inl rfl⟩
/-- The steps, where a party is set on its own lock alone, or locks after it has opened. -/
inductive Loose {H : Type} (wait : Bool) (L : Set H) (s : Locks H) : Locks H → Prop
  | step {s'} : Locks.Step L s s' → Loose wait L s s'
  | set {j} : wait = false → j ∈ s.first → Loose wait L s { s with set := insert j s.set }
  | first {j} : wait = true → j ∈ L → Loose wait L s { s with first := insert j s.first }
/-- **Both rules are needed.** In each case a party is set while the part a has been opened. -/
theorem locks_needed (wait : Bool) : ∃ s : Locks Bool, Relation.ReflTransGen (Loose wait Set.univ) {} s ∧ s.set.Nonempty ∧ s.openA.Nonempty := by
  have start : Relation.ReflTransGen (Loose wait (Set.univ : Set Bool)) {} { first := insert true ∅, openA := insert false ∅, openX := insert false ∅ } := by
    have := (Relation.ReflTransGen.single (Loose.step (wait := wait) (.open (L := Set.univ) (s := {}) (j := false) trivial id))).tail
      (.step (.first (j := true) trivial (by simp)))
    simpa using this
  cases wait
  · exact ⟨_, start.tail (.set (j := true) rfl (Or.inl rfl)), ⟨true, Or.inl rfl⟩, false, Or.inl rfl⟩
  · exact ⟨_, (start.tail (.first (j := false) rfl trivial)).tail (.step (.set (j := true) (Or.inr (Or.inl rfl)) (by rintro (_ | _) - <;> simp))),
      ⟨true, Or.inl rfl⟩, false, Or.inl rfl⟩

/-- The points 1, 2, ... over the rationals. -/
def counting (N : ℕ) : Points (Fin N) ℚ := ⟨fun j => j.val + 1, fun j l ne => (by simpa [sub_eq_zero, Fin.val_inj] using ne : (j.val + 1 - (l.val + 1) : ℚ) ≠ 0).isUnit⟩
/-- **Decoding is met,** with one false point among four at f = 1, **and needs 2f + 1 points:** a false polynomial meets one honest and one corrupt point. -/
theorem decodes_met : let y : Fin 4 → ℚ := fun j => if j = 1 then 1 else 0
    (∀ j ∉ ({1} : Finset (Fin 4)), y j = (0 : ℚ[X]).eval ((counting 4).x j)) ∧ (∀ j ∈ ({0, 2, 3} : Finset (Fin 4)), y j = (0 : ℚ[X]).eval ((counting 4).x j)) ∧
    y 1 ≠ (0 : ℚ[X]).eval ((counting 4).x 1) ∧
    ∃ P : ℚ[X], P.natDegree ≤ 1 ∧ P ≠ 0 ∧ ∀ j ∈ ({0, 1} : Finset (Fin 4)), y j = P.eval ((counting 4).x j) := by
  refine ⟨fun j hj => by simpa using hj, by simp, by simp, ⟨.X - .C 1, ?_, ?_, ?_⟩⟩
  · rw [Polynomial.natDegree_X_sub_C]
  · exact Polynomial.X_sub_C_ne_zero _
  · simp [counting]

end LargeRobust.Witness

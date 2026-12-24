import Common.OracleGames.Proof.Nest
import Common.OracleGames.Proof.NestLaw
import Common.Prog
import Common.Oracle
/-! # Witnesses and controls for hosts and their counts, for both kinds of programs -/
noncomputable section
namespace Common
/-- The call true is a call of the oracle, and false is a message. The host answers the first by two calls below, and
the second by one. -/
def doubles : (x : Bool) → Unit → Coin.Prog Unit (fun _ => Bool) (Bool × Unit)
  | true, s => (·, s) <$> .ask () fun a => .ask () fun b => .ret (xor a b)
  | false, s => .ask () fun a => .ret (a, s)
def both : Coin.Prog Bool (fun _ => Bool) Bool := .ask true fun _ => .ask false .ret
/-- The premises hold with k = 2, n = 1 and n0 = 1. The count 3 is reached, so neither k nor n0 can be smaller. -/
def ServedWitness : Prop := Pointwise id (fun _ => true) 2 doubles ∧ Own id (fun _ => true) doubles both () 1 ∧
  Coin.Prog.Calls id both 1 ∧ ¬ Coin.Prog.Calls (fun _ => true) (both.serve doubles ()) 2 ∧
  ¬ Pointwise id (fun _ => true) 1 doubles ∧ ¬ Own id (fun _ => true) doubles both () 0
theorem servedWitness : ServedWitness := by
  have a : Pointwise id (fun _ => true) 2 doubles := by
    rintro (_ | _) s h
    · cases h
    · exact ⟨.ask () fun a => .ask () fun b => .ret (xor a b),
        ⟨rfl, by decide, fun _ => ⟨rfl, by decide, fun _ => trivial⟩⟩, rfl⟩
  have b : Own id (fun _ => true) doubles both () 1 := fun _ => ⟨le_rfl, fun _ => trivial⟩
  have c : Coin.Prog.Calls id both 1 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have d : ¬ Coin.Prog.Calls (fun _ => true) (both.serve doubles ()) 2 := fun h => absurd ((h.2 true).2 true).1 (by decide)
  exact ⟨a, b, c, d, fun a' => d (served_calls a' b c), fun b' => d (served_calls a b' c)⟩
/-- A host that changes its state at a call. -/
def turns (_ : Bool) (s : Bool) : Coin.Prog Unit (fun _ => Bool) (Bool × Bool) := .ret (false, !s)
/-- A host that draws its answer to a call. -/
def draws (_ : Bool) (s : Unit) : Coin.Prog Unit (fun _ => Bool) (Bool × Unit) :=
  .coin 1 fun i => .ret (decide (i = 0), s)
/-- The host answers the oracle by false and passes a message on. -/
def deaf : (x : Bool) → Unit → Coin.Prog Unit (fun _ => Bool) (Bool × Unit)
  | true, s => .ret (false, s)
  | false, s => .ask () fun a => .ret (a, s)
/-- The program sends a message only if the oracle answers true. -/
def wary : Coin.Prog Bool (fun _ => Bool) Bool := .ask true fun a => if a then .ask false .ret else .ret false
/-- The host answers each message by one call below. -/
def relay (_ : Unit) (s : Unit) : Coin.Prog Unit (fun _ => Bool) (Bool × Unit) := .ask () fun a => .ret (a, s)
/-- Neither turns nor draws is pointwise. The count of the lower host on the served program alone does not bound the
count of the nested host. -/
def HostControls : Prop := (∀ k, ¬ Pointwise id (fun _ => true) k turns) ∧ (∀ k, ¬ Pointwise id (fun _ => true) k draws) ∧
  Pointwise id (fun _ => false) 0 deaf ∧ Pointwise (fun _ => false) (fun _ => true) 0 relay ∧
  Own id (fun _ => false) deaf wary () 0 ∧ Own (fun _ => false) (fun _ => true) relay (wary.serve deaf ()) () 0 ∧
  ¬ Own id (fun _ => true) (nest deaf relay) wary ((), ()) 0
theorem hostControls : HostControls := by
  refine ⟨fun k h => ?_, fun k h => ?_, ?_, (fun _ _ h => nomatch h), ?_, trivial, fun h => ?_⟩
  · obtain ⟨f, -, e⟩ := h true true rfl
    cases f <;> cases e
  · obtain ⟨f, pl, e⟩ := h true () rfl
    cases f
    · cases e
    · exact pl
    · cases e
  · rintro (_ | _) s h
    · cases h
    · exact ⟨.ret false, trivial, rfl⟩
  · rintro (_ | _)
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  · exact absurd (h true).1 (by decide)
namespace Law
/-- The call true is a call of the oracle, and false is a message. The host answers the first by two calls below, and
the second by one. -/
def doubles : (x : Bool) → Unit → Prog Unit (fun _ => Bool) (Bool × Unit)
  | true, s => (·, s) <$> .ask () fun a => .ask () fun b => .ret (xor a b)
  | false, s => .ask () fun a => .ret (a, s)
def both : Prog Bool (fun _ => Bool) Bool := .ask true fun _ => .ask false .ret
/-- The premises hold with k = 2, n = 1 and n0 = 1. The count 3 is reached, so neither k nor n0 can be smaller. -/
def ServedWitness : Prop := Pointwise id (fun _ => true) 2 doubles ∧ Own id (fun _ => true) doubles both () 1 ∧
  Calls id both 1 ∧ ¬ Calls (fun _ => true) (both.serve doubles ()) 2 ∧
  ¬ Pointwise id (fun _ => true) 1 doubles ∧ ¬ Own id (fun _ => true) doubles both () 0
theorem servedWitness : ServedWitness := by
  have a : Pointwise id (fun _ => true) 2 doubles := by
    rintro (_ | _) s h
    · cases h
    · exact ⟨.ask () fun a => .ask () fun b => .ret (xor a b),
        ⟨rfl, by decide, fun _ => ⟨rfl, by decide, fun _ => trivial⟩⟩, rfl⟩
  have b : Own id (fun _ => true) doubles both () 1 := fun _ => ⟨le_rfl, fun _ => trivial⟩
  have c : Calls id both 1 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have d : ¬ Calls (fun _ => true) (both.serve doubles ()) 2 := fun h => absurd ((h.2 true).2 true).1 (by decide)
  exact ⟨a, b, c, d, fun a' => d (served_calls a' b c), fun b' => d (served_calls a b' c)⟩
/-- A host that changes its state at a call. -/
def turns (_ : Bool) (s : Bool) : Prog Unit (fun _ => Bool) (Bool × Bool) := .ret (false, !s)
/-- A host that draws its answer to a call. -/
def draws (_ : Bool) (s : Unit) : Prog Unit (fun _ => Bool) (Bool × Unit) :=
  .draw (unif (Fin 2)) fun i => .ret (decide (i = 0), s)
/-- The host answers the oracle by false and passes a message on. -/
def deaf : (x : Bool) → Unit → Prog Unit (fun _ => Bool) (Bool × Unit)
  | true, s => .ret (false, s)
  | false, s => .ask () fun a => .ret (a, s)
/-- The program sends a message only if the oracle answers true. -/
def wary : Prog Bool (fun _ => Bool) Bool := .ask true fun a => if a then .ask false .ret else .ret false
/-- The host answers each message by one call below. -/
def relay (_ : Unit) (s : Unit) : Prog Unit (fun _ => Bool) (Bool × Unit) := .ask () fun a => .ret (a, s)
/-- Neither turns nor draws is pointwise. The count of the lower host on the served program alone does not bound the
count of the nested host. -/
def HostControls : Prop := (∀ k, ¬ Pointwise id (fun _ => true) k turns) ∧ (∀ k, ¬ Pointwise id (fun _ => true) k draws) ∧
  Pointwise id (fun _ => false) 0 deaf ∧ Pointwise (fun _ => false) (fun _ => true) 0 relay ∧
  Own id (fun _ => false) deaf wary () 0 ∧ Own (fun _ => false) (fun _ => true) relay (wary.serve deaf ()) () 0 ∧
  ¬ Own id (fun _ => true) (nest deaf relay) wary ((), ()) 0
theorem hostControls : HostControls := by
  refine ⟨fun k h => ?_, fun k h => ?_, ?_, (fun _ _ h => nomatch h), ?_, trivial, fun h => ?_⟩
  · obtain ⟨f, -, e⟩ := h true true rfl
    cases f <;> cases e
  · obtain ⟨f, pl, e⟩ := h true () rfl
    cases f
    · cases e
    · exact pl
    · cases e
  · rintro (_ | _) s h
    · cases h
    · exact ⟨.ret false, trivial, rfl⟩
  · rintro (_ | _)
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  · exact absurd (h true).1 (by decide)
end Law
theorem hosts : Served ∧ Nested ∧ Law.Served ∧ Law.Nested := ⟨served, nested, Law.served, Law.nested⟩
theorem hosts_witnesses : ServedWitness ∧ HostControls ∧ Law.ServedWitness ∧ Law.HostControls :=
  ⟨servedWitness, hostControls, Law.servedWitness, Law.hostControls⟩
end Common

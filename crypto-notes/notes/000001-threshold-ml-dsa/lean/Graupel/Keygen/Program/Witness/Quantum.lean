import Graupel.Keygen.Program.Statement.Quantum
import Common.Hops.Proof.Basic
/-! # A witness and two controls for the quantum form of Game 3 -/
noncomputable section
namespace Graupel.Keygen.Program.Quantum.Witness
open Classical Common Whole _root_.Quantum
open Moulin.Engine (Crs Move)
variable {T N R : ℕ} {C : Finset Party}

/-- A later protocol with one random oracle from bits to bits. The call some z reads the oracle, and the call none shows whether
rows have come. The adversary wins if rows have come and it names the sum of both values of the oracle. If notes holds, the
protocol also writes down that the oracle was read. -/
@[reducible] def later (notes : Bool) : Host (ZMod 2) where
  S := Bool × Bool
  Z := Bool
  Q := Option Bool
  I := Unit
  V _ := ZMod 2
  R _ := ZMod 2
  ν _ := unif _
  init := pure ((), false, false)
  answer
    | some z, s => (·, s.1, notes || s.2) <$> call z
    | none, s => pure (if s.1 then 1 else 0, s)
  enter _ s := pure (true, s.2)
  last a s := do pure (s.1 ∧ a = (← call false) + (← call true))
abbrev one : Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- Both inputs in superposition. -/
def superposed : one.Basis → ℂ := fun z => if z.2.1 = 0 then ((√2)⁻¹ : ℝ) else 0
/-- One quantum call on both inputs, one classical call of the oracle, one look at the runs, and a fixed output. -/
def peek : Adversary (later false) T N C R := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.base (.inl (some z))) fun r => .ret (r.getD 0))
    (.ask (.base (.inl (some true))) fun _ => .ask .look fun _ => .ret 0)⟩
def code : (x : Move (rest (later false) T N C R).face) → x.Reply → ZMod 2 | .base (.inl _), r => r.getD 0 | _, _ => 0
/-- **The premises can be met**, by an adversary of the usual model that makes one quantum call and cannot keep its caps with none. -/
def Met : Prop := Suits (later false) Option.isSome 2 ∧ ∀ T N C R, let 𝒜 : Adversary (later false) T N C R := peek
  Counts 𝒜 (mark Option.isSome) 1 1 1 1 ∧ 𝒜.Usual (mark Option.isSome) code 1 1 1 ∧ ∀ d h, ¬ 𝒜.Caps (mark Option.isSome) 1 0 d h
theorem mass_superposed : mass superposed = 1 := by
  simp [mass, superposed, apply_ite (‖·‖ ^ 2 : ℂ → ℝ), Fintype.sum_prod_type]
theorem suits : Suits (later false) Option.isSome 2 := by
  refine ⟨?_, trivial, ?_, fun _ _ => trivial, fun _ _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩ <;> rintro (_ | z) s hx
  · exact absurd hx nofun
  · exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · trivial
  · exact absurd rfl hx
theorem met : Met := by
  refine ⟨suits, fun T N C R => ⟨⟨⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun i => ?_⟩, ⟨mass_superposed, fun _ => ⟨fun z => ⟨_, rfl, rfl⟩, le_rfl, le_rfl, le_rfl,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun d h u => Nat.not_succ_le_zero 0 (u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).2.1⟩⟩
  refine Hop.calls_le (n := 0) (m := 1) (Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 0) fun _ => ?_) (Nat.mul_zero _).le))
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
  exact ⟨le_rfl, fun _ => trivial⟩

/-- **Control.** A protocol that writes down a read of its oracle does not meet the premise. -/
theorem not_answers : ¬ Answers (later true) Option.isSome := fun a => by
  obtain ⟨f, -, e⟩ := a (some true) (false, false) rfl
  rcases f with b | _ | ⟨x, k⟩ <;> first | cases e | skip
  have e' : (Prog.ask true fun r => .ret (r, false, true) : Prog Bool (fun _ => ZMod 2) _) =
    .ask x fun r => (·, false, false) <$> k r := e
  obtain ⟨rfl, e''⟩ := Prog.ask.inj e'
  have := congrFun (eq_of_heq e'') 0
  generalize k 0 = p at this
  cases p <;> cases this
def junk : (x : Move (rest (later false) T N C R).face) → x.Reply
  | .base _ => none | .start .. => none | .reply .. => none | .audit _ => none | .coin .. => none | .pass .. => none | .look => []
/-- A solver that counts the calls of the oracle, as an extractor that records queries would, and accepts if it saw one. -/
def noting : Layer (Unit × Crs (setup T N C R)) (Move.Reply (F := (rest (later false) T N C R).face)) (ZMod 2) Unit Nothing Bool :=
  ⟨ℕ, Empty, Nothing, fun _ => .pure (), fun _ => pure (((), ⟨0, 0, 0, 0, 0, 0, 0⟩), 0),
    fun x s => pure (junk x, s + (mark Option.isSome x).toNat), fun _ s => pure (s == 1)⟩
/-- **Control.** A solver that records calls is no quantum program in the sense of Runs. -/
theorem not_runs (k) : ¬ Runs (peek : Adversary (later false) T N C R) noting 1 1 k := fun u => by
  have := u.1 () Unit (fun x => x.elim) ()
  change PMF.pure (false, ()) = PMF.pure (true, ()) at this
  have e := congrArg (fun p : PMF (Bool × Unit) => p (true, ())) this
  simp [PMF.pure_apply] at e
/-- Both controls. -/
def Refused : Prop := ¬ Answers (later true) Option.isSome ∧ ∀ T N C R k, ¬ Runs (peek : Adversary (later false) T N C R) noting 1 1 k
theorem refused : Refused := ⟨not_answers, fun _ _ _ _ => not_runs⟩
end Graupel.Keygen.Program.Quantum.Witness

import Graupel.Keygen.Quantum.Proof.Late.Many
/-! # A witness and two controls for rounds 23 to 32 against quantum adversaries -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late.Witness
open Classical Finset Function Common Common.Threshold Whole Links _root_.Quantum
open Program.Quantum (Counts)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

abbrev one : Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- Both inputs in superposition. -/
def superposed : one.Basis → ℂ := fun z => if z.2.1 = 0 then ((√2)⁻¹ : ℝ) else 0
/-- Two openings under one label, and one bit of the answer. -/
def point (z : Bool) : Digest × Party × Digest := (0, 0, if z then 1 else 0)
def bit (y : Vow) : ZMod 2 := if y.1 = 0 then 0 else 1
def nothing : Forgery types := ⟨⟨View.start.table.pk, committee 0 0⟩, [], ⟨[], 0, 0⟩⟩
variable (Λ T N F) in
/-- One call of G on two points in superposition, the naming of shares, and a fixed output. -/
def peek : Attacker Unit (Links.Call Λ T N F ⊕ Names) (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types) := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.inl (.inr (.inr (.inl (point z))))) fun r => .ret (bit r)) (.ask (.inr 0) fun _ => .ret nothing)⟩
variable (Λ T N F) in
/-- The same in the game with many sessions. -/
def peekAmong : Attacker Unit (Among Λ T N F ⊕ Names) (Tamper.Named (Among.Ans Λ T N F) Names) (Forgery types) := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.inl (.pub (.inr (point z)))) fun r => .ret (bit r)) (.ask (.inr 0) fun _ => .ret nothing)⟩
/-- **The premises can be met**, by adversaries with one call of G in superposition that keep no caps without it. They are not shown to win. -/
def Met : Prop := ∀ Λ T N (E : Evaluator) (F : Primitives E),
  (Acts mark 1 1 0 (peek Λ T N F).shadow ∧ Sends mark (peek Λ T N F).shadow 1 ∧ ∀ d h, ¬ (peek Λ T N F).Caps mark 1 0 d h) ∧
  Acts shared 1 1 0 (peekAmong Λ T N F).shadow ∧ Law.Calls moves ((peekAmong Λ T N F).shadow ()) 1 ∧
    ∀ d h, ¬ (peekAmong Λ T N F).Caps shared 1 0 d h
theorem mass_superposed : mass superposed = 1 := by
  simp [mass, superposed, apply_ite (‖·‖ ^ 2 : ℂ → ℝ), Fintype.sum_prod_type]
theorem met : Met := fun Λ T N E F => by
  refine ⟨⟨.of_caps ⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun _ => ?_, fun d h u => Nat.not_succ_le_zero 0 (u.2 ()).2.1⟩,
    .of_caps ⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    ?_, fun d h u => Nat.not_succ_le_zero 0 (u.2 ()).2.1⟩
  all_goals
    refine Hop.calls_le (n := 0) (m := 1) (Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 0) fun _ => ?_) (Nat.mul_zero _).le))
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
    exact ⟨le_rfl, fun _ => trivial⟩

/-- **Control.** The simulator for classical calls fills its tables at a call of G, so it does not answer each marked call with its state kept. -/
def Writes : Prop := ∀ Λ T N C (E : Evaluator) (F : Primitives E) k,
  ¬ Law.Pointwise mark (Whole.isOracle T N F) k (simulated (Λ := Λ) T N C F)
theorem writes : Writes := fun Λ T N C E F k u => by
  obtain ⟨f, v, e⟩ := u (.inl (.inr (.inr (.inl (point true))))) (false, Seat.blank,
    ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, 0, fun _ _ => none⟩) rfl
  simp only [simulated, Tables.answer] at e
  rcases f with _ | _ | _
  · split at e <;> cases e
  · exact v
  · split at e <;> cases e
/-- **Control.** Let two openings r and r' of a corrupt party have one first part. Then G gives one value at both, so both open one
commitment. The log clashes, and two parties that get r and r' hash two inputs for their digests after round 31. No chance is stated. -/
def TwoOpenings : Prop := ∀ Λ N C (t : Tables Λ) (g : (c : Cell) → c.Ans) (b : Seat Λ) s j r r' (rest : Party → Digest) sealed v,
  j ∈ C → j.val < N → r ≠ r' → g (.print (s, j, r)) = g (.print (s, j, r')) →
  let after (x : Digest) := (b.after (Part.cut N (.openings (update rest j x))) sealed v).hist
  Common.fixed g (look C t (s, j, r)) = Common.fixed g (look C t (s, j, r')) ∧ Clash [((s, j, r), g (.print (s, j, r))), ((s, j, r'), g (.print (s, j, r')))] ∧
  ∃ y y', y ≠ y' ∧ Λ.digest (after r) = Λ.hash (.inr (Λ.digest b.hist, y)) ∧ Λ.digest (after r') = Λ.hash (.inr (Λ.digest b.hist, y'))
theorem twoOpenings : TwoOpenings := fun Λ N C t g b s j r r' rest sealed v c l ne e => by
  refine ⟨by simp only [look, if_pos c, Common.fixed]; exact congrArg (fun a : Digest => PMF.pure (a, (g (.pad (s, j, a)) : MoulinUnaided.Bits))) e, ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, ne, e⟩, _, _, fun x => ne ?_, rfl, rfl⟩
  have := congrFun (Part.openings.inj (Sum.inr.inj x)) j
  simpa [l] using this
end Graupel.Keygen.Quantum.Late.Witness

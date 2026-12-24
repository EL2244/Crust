import Graupel.Witness.Delivery.CircuitSpec
import Graupel.Witness.Correct
/-! Evaluators that run the circuit, with and without a test that reads the rows alone. -/
noncomputable section
namespace Graupel.Luck
open Common Classical
section
open Graupel.Proof.Noise (Bits)
/-- E, but it refuses each block unless the seed of A is 0. -/
def byRho (E : Evaluator) : Evaluator where
  Block := E.Block × Key
  eval T α := (E.eval T α, T.ρ)
  passes b := E.passes b.1 ∧ b.2 = 0
  ctNonce b := E.ctNonce b.1
  ctValue T b := E.ctValue T b.1
  ctReject T b := E.ctReject T b.1
  scaled := E.scaled
  scaled_near := E.scaled_near
def tooLarge : Fin 7 → Bits := fun _ => ⟨2 ^ 64, 0, 0, fun _ => 0⟩
theorem tooLarge_fails : ¬ ∀ k, (tooLarge k).Pass := fun h => absurd (h 0).1 (by norm_num [tooLarge])
/-- Running the circuit does not give the premise ReadsRows. -/
theorem runsNotRows : RunsNotRows := by
  obtain ⟨E, ⟨value, hv, C, bounds, fits, pass, made⟩, -, passes, -⟩ := Evaluator.met
  have runs : (byRho E).RunsCircuit := by
    refine ⟨fun T b => value T b.1, fun T b k c g => hv T b.1 k c g, C,
      fun b => if b.2 = 0 then bounds b.1 else tooLarge, fits, fun b => ?_, fun T α p => ?_⟩
    · by_cases z : b.2 = 0
      · simp only [if_pos z]
        exact ⟨fun h => (pass b.1).1 h.1, fun h => ⟨(pass b.1).2 h, z⟩⟩
      · simp only [if_neg z]
        exact ⟨fun h => (z h.2).elim, fun h => (tooLarge_fails h).elim⟩
    · obtain ⟨G, ws, sw, l, m⟩ := made T α p.1
      refine ⟨G, ws, sw, l, ?_⟩
      have z := p.2
      dsimp only
      rw [if_pos z]
      exact m
  refine ⟨byRho E, runs, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, Evaluator.circuit _ runs ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  let T : Table := { anyTable with ρ := 0 }
  let T' : Table := { anyTable with ρ := 1 }
  obtain ⟨α, p⟩ := passes T
  have : (1 : Key) = 0 := (h T T' α rfl ⟨p, rfl⟩).2
  exact absurd (congrFun this 0) (by decide)
end
open Graupel.Evaluator Graupel.Proof Graupel.Rejection Graupel.Proof.Noise Graupel.Proof.Noise.Slots
set_option maxRecDepth 100000
/-- Each evaluator that runs the circuit has a twin (no program) that also runs it, reads the rows alone, and passes
at least the same blocks. -/
theorem twin (E : Evaluator) (h : E.RunsCircuit) :
    ∃ E' : Evaluator, E'.RunsCircuit ∧ E'.Alike ∧ ReadsRows E' ∧ ∀ T α, E.passes (E.eval T α) → E'.passes (E'.eval T α) := by
  obtain ⟨value, hv, C, bounds₀, fits, pass, made₀⟩ := h
  let Run (y : Table × Streams) A bits := ∃ G ws sw, Lifts (Z := lowBand) (dS := bandDamping) y.1.below G ∧
    Made (program C y.2) outputs A G ws sw bits
  have all (y : Table × Streams) : ∃ A bits, ((∀ k, (bits k).Pass) → Run y A bits) ∧
      ((∃ A bits, Run y A bits ∧ ∀ k, (bits k).Pass) → ∀ k, (bits k).Pass) := by
    by_cases h : ∃ A bits, Run y A bits ∧ ∀ k, (bits k).Pass
    · exact let ⟨A, bits, run, p⟩ := h; ⟨A, bits, fun _ => run, fun _ => p⟩
    · exact ⟨⟨0, 0, 0⟩, failing, fun p => (fails p).elim, fun p => (h p).elim⟩
  choose A bounds made best using all
  have runs : (answering A bounds).RunsCircuit :=
    ⟨_, fun _ _ _ _ _ => rfl, C, bounds, fits, fun _ => .rfl, fun T α p => made (.above T, α) p⟩
  refine ⟨_, runs, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun T T' α same p => ?_, fun T α p => ?_⟩
  · obtain ⟨G, ws, sw, l, m⟩ := made (T, α) p
    refine best (T', α) ⟨_, _, ⟨G, ws, sw, ?_, m⟩, p⟩
    have a : T.halvesSk = T'.halvesSk := congrArg (·.1.1) same
    have b : T.bodiesSk = T'.bodiesSk := congrArg (·.1.2) same
    have c : T.halvesOk = T'.halvesOk := congrArg (·.2.1) same
    have d : T.bodiesOk = T'.bodiesOk := congrArg (·.2.2) same
    unfold Lifts Table.below at l ⊢
    dsimp only at l ⊢
    rw [← a, ← b, ← c, ← d]
    exact l
  · obtain ⟨G, ws, sw, l, m⟩ := made₀ T.below α p
    exact best (T, α) ⟨_, _, ⟨G, ws, sw, l, m⟩, (pass _).1 p⟩
/-- So the circuit, ReadsRows and Correct can hold together for an evaluator that passes a block on each table. -/
theorem runsOnRows : RunsOnRows := by
  obtain ⟨E, runs, -, passes, -⟩ := Evaluator.met
  obtain ⟨E', r, alike, rows, more⟩ := twin E runs
  exact ⟨E', r, alike, rows, fun T => (passes T).imp (more T), circuit _ r alike⟩
end Graupel.Luck

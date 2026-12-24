import Graupel.Keygen.Program.Statement.QuantumWire
import MoulinUnaided.Bytes.Tested.Statement
/-! # Rounds 0 to 22 on real messages: the term for collisions at single calls of the hash

The bounds on real messages in Fixed, Dealerless, Dealerless/Refused and QuantumWire hold the term onWhole once, as a summand: a collision of the hash on whole
tasks and replies of the model. The specified digest skips fields that a round does not use, so for it this term is 1 at an adversary that varies one (Needed in
Witness, for the count of a batch). Here the digest has the build of the specified one (Format), and each task, list of nonces and reply has the form of its
place, as it has behind a test of forms at the parties. Then the term is at most onCalls, a collision between two inputs of single calls of h. Its solver runs the game
as that of onWhole does, and differs in the last step alone. The hash of the committee stands where Format has the name of the task.

*At the specification.* It has one task for a committee, the one that deals nothing, and its bytes hold no number for pair keys. So the test admits one number, and all
sessions behind it share one key for each pair. Bytes that depend on the place have a format only if a reply in form carries its place in the field y and repeats
the nonces (ByPlace). That this task reads no y is by reading: each step of its program has say false. No run is shown to pass under a format by place.

*Left out:* the bytes of each field and tasks that move a key. Joined.OnWire
runs only tasks that deal, and no claim bounds its term. The test of forms is not written around a quantum adversary, so there the form is a premise. Links/Bytes and Quantum/Bytes
treat the games on all rounds. MoulinUnaided/Bytes/Tested/Statement has the definitions and their limits. -/
noncomputable section
namespace Graupel.Keygen.Program.OnCalls
open Classical Common Common.Channels MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Bytes (Format Formatted moves onCalls toCalls behindParts)
open Graupel.Keygen.Program.Quantum (Answers Suits)
open Graupel.Keygen.Program.QuantumWire (Caller opened drawing compiled lifted mark Counts Solves)
open Moulin.Engine (Setup Face After Rules Piece soundnessError factor)
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms)

section
variable {G : Setup} {α X B : Type} {F : Face G} {Γ : Suite G} (V : Format G X B) (h : B → Piece) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α)
/-- Fixed.wholeCost, with the term at single calls. -/
def fixedCost (A : Asker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (Fixed.wholeGame Φ ρ L K A) +
  onCalls K V h (Fixed.openParts ρ L K (drawingParts Φ A)) + guesses Γ n q
/-- The last step of toCalls. -/
def picked (T : Handle G × MoulinUnaided.EngineWire.Input G (Moulin.Engine.Digest G) (Name G) → Option (Γ.Tag × Moulin.Engine.Dealt)) : B × B :=
  let Met b := ∃ y x, T x ≠ none ∧ Γ.Hashes y x.2 ∧ V.Calls h y b
  let b₀ := V.whole ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
  if e : ∃ p : B × B, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ h p.1 = h p.2 then e.choose else (b₀, b₀)
/-- The quantum finder: the steps of QuantumWire.toCollision, with this last step. -/
def finder (𝒜 : Caller F Γ α) : _root_.Quantum.Attacker Unit K.Z K.V (B × B) :=
  ⟨𝒜.S, 𝒜.start, fun _ => (opened ρ L K (drawing Φ 𝒜)).serve (keeps fun _ => unif _) (fun _ T => pure (picked V h T)) fun _ => none⟩
end

/-- **What real messages cost**, for each adversary in form. Each adversary behind the test is in form and keeps its counts. -/
def Cost : Prop := Formatted fun G Γ _ _ V h => ∀ α (F : Face G) (Φ : Wider Γ) ρ L (K : After F α) (A : Asker F Γ α) n q,
  ((∀ x, (moves V.writing).beside.InForm (A x)) → Fixed.wholeCost Φ ρ L K A n q ≤ fixedCost V h Φ ρ L K A n q) ∧
  (∀ x, (moves V.writing).beside.InForm (behindParts V.writing A x)) ∧ (Asks A n q → Asks (behindParts V.writing A) n q)
/-- **Fixed.OnWire behind the test of forms**, for every adversary. -/
def OnWire : Prop := ∀ (α : Type) (H : Whole.Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A₀ : Asker (rest H T N C R).face Γ α) m q (X B : Type) (V : Format _ X B) h, Γ.hash = h ∘ V.outer h → Sized T N C → Asks A₀ m q →
  let A := behindParts V.writing A₀
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := Fixed.compileParts L (drawingParts Φ A)
  Fixed.wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + everyChance H N C (Fixed.reduce H T N C R n Φ L A)) + fixedCost V h Φ ρ L K A m q
/-- **QuantumWire.Bound at single calls**, for an adversary whose moves are in form on each branch. -/
def Bound : Prop := ∀ (α : Type) (H : Whole.Host α) o T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d c m g (X B : Type) (V : Format _ X B) h, Γ.hash = h ∘ V.outer h →
  (∀ x, (moves V.writing).beside.InForm (𝒜.shadow x)) → Sized T N C → Answers H o → 𝒜.Caps (mark o) 1 q d c → Asks 𝒜.shadow m g →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := (compiled Φ L 𝒜).shadow
  Fixed.wholeChance Φ ρ L K 𝒜.shadow ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + everyChance H N C (lifted n Φ L 𝒜).shadow) + (prfMany (.random H.ν) Φ.F ((QuantumWire.toPrf Φ ρ L K 𝒜).shadow ()) +
    Common.collision (.random H.ν) (fun b => pure (h b)) ((finder V h Φ ρ L K 𝒜).shadow ()) + guesses Γ m g)
/-- **The finder is a quantum program** with the counts of the finder in QuantumWire.Solvers. -/
def Solver : Prop := ∀ (α : Type) (H : Whole.Host α) o w T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) L
  (𝒜 : Caller (rest H T N C R).face Γ α) q d c M (X B : Type) (V : Format _ X B) h, Suits H o w → Counts o 𝒜 q d c M →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout
  Solves (finder V h Φ ρ L K 𝒜) (toCalls K V h (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) (fun _ => true) q d (c + w * (2 * M + 2))
end Graupel.Keygen.Program.OnCalls

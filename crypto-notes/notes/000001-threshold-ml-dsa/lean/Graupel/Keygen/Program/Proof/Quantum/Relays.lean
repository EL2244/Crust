import Graupel.Keygen.Program.Statement.QuantumWire
import Graupel.Keygen.Program.Proof.Quantum.Engine
import Graupel.Keygen.Program.Proof.Wire.Calls
/-! # The pads, the channel code and the compiler pass marked calls on -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire
open Classical Common _root_.Quantum MoulinUnaided.EngineWire
open Graupel.Keygen.Program.Quantum (Relays Plays Fit relays_keeps)
open Moulin.Engine (Setup Face)
open MoulinUnaided.EngineWire.Join (weight calls_move calls_compiling)
open MoulinUnaided.JoinedWhole (calls_wiring)
variable {G : Setup} {F : Face G} {Γ : Suite G} {α V : Type} [Zero V] {c : F.Q → Bool} {t : Bool} (Φ : Wider Γ) (L : Limits)

/-- Marks calls of the later game by c, and replies and passes by t. -/
def wireMark (c : F.Q → Bool) (t : Bool) : Move F Γ ⊕ Small Γ → Bool
  | .inl (.base y) => c y | .inl (.reply ..) | .inl (.pass ..) => t | _ => false
abbrev opMark (c : F.Q → Bool) (t : Bool) : (Op F ⊕ Prim Γ) ⊕ Small Γ → Bool := onBelow (Join.mark c t)
def leftCode {Q Z : Type} {R : Q → Type} {W : Z → Type} (code : (y : Q) → R y → V) : (x : Q ⊕ Z) → Two R W x → V
  | .inl y, r => code y r | .inr _, _ => 0
def opCode (e : (y : F.Q) → Option (F.R y) → V) : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Asked F Γ x → V
  | .inl (.inl (.base y)), r => e y r | _, _ => 0
def netCode (e : (y : F.Q) → Option (F.R y) → V) : (x : Moulin.Engine.Move F) → x.Reply → V | .base y, r => e y r | _, _ => 0
theorem wire_of {x : Move F Γ ⊕ Small Γ} (hx : wireMark c false x) : ∃ y, c y ∧ x = .inl (.base y) := by
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨_, hx, rfl⟩ | cases hx
theorem op_of {x : (Op F ⊕ Prim Γ) ⊕ Small Γ} (hx : opMark c false x) : ∃ y, c y ∧ x = .inl (.inl (.base y)) := by
  rcases x with ((_ | _ | _ | _ | _) | _ | _ | _ | _ | (_ | _ | _ | _) | _) | _ <;> first | exact ⟨_, hx, rfl⟩ | cases hx
theorem wiring_le (W) (x : Move F Γ ⊕ Small Γ) (w) : (wiring L W x w).Calls (opMark c t) (2 * (wireMark c t x).toNat) :=
  (calls_wiring L W x w).mono (by
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact Nat.le_mul_of_pos_left _ two_pos)
theorem zero_of {b : Bool} (h : ¬ b) (k : ℕ) : k * b.toNat = 0 := by simp [h]

omit [Zero V] in
theorem relays_padding [Zero V] (enc : (x : Move F Γ ⊕ Small Γ) → Asking F Γ x → V) :
    Relays (wireMark c false) (onBelow (wireMark c false)) enc (leftCode enc) (paddingParts Φ) := by
  refine ⟨fun x s hx => ?_, fun x s hx => zero_of hx 1 ▸ (calls_paddingParts Φ (fun _ _ _ _ _ _ => rfl) x s).law⟩
  obtain ⟨y, hy, rfl⟩ := wire_of hx
  exact ⟨.inl (.inl (.base y)), id, hy, rfl, fun _ => rfl⟩
theorem relays_wiring (enc : (x : Move F Γ ⊕ Small Γ) → Asking F Γ x → V) (W) :
    Relays (wireMark c false) (opMark c false) enc (opCode fun y => enc (.inl (.base y))) (wiring L W) := by
  refine ⟨fun x s hx => ?_, fun x s hx => zero_of hx 2 ▸ (wiring_le L W x s).law⟩
  obtain ⟨y, hy, rfl⟩ := wire_of hx
  exact ⟨.inl (.inl (.base y)), id, hy, rfl, fun _ => rfl⟩
theorem calls_compilingParts (S) (y : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z) :
    (compilingParts L S y z).Calls (onBelow (MoulinUnaided.EngineWire.Join.netMark c t)) (opMark c t y).toNat := by
  have base {γ : Type} {p : Net F γ} {m} (h : p.Calls (MoulinUnaided.EngineWire.Join.netMark c t) m) : (toBase (Γ := Γ) p).Calls (onBelow (MoulinUnaided.EngineWire.Join.netMark c t)) m := by
    unfold toBase; exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have tabs {γ : Type} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) γ) (m) :
      (toTables (R := Moulin.Engine.Move.Reply (F := F)) p).Calls (onBelow (MoulinUnaided.EngineWire.Join.netMark c t)) m := by
    unfold toTables
    exact (Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
  have away (y : Op F ⊕ Prim Γ) := base ((calls_compiling (b := c) (t := t) L S y z).mono (one_mul _).le)
  rcases y with (y | y) | y
  · exact away (.inl y)
  · cases y with
    | toss y =>
      refine Prog.Calls.map ?_
      rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact tabs _ _
      rw [tossingParts]
      split
      · exact (base (calls_move _ (n := t.toNat) le_rfl)).bind_le (b := 0) (fun _ => (base (calls_move .look le_rfl)).bind_le
          (b := 0) (fun _ _ _ => tabs _ _) le_rfl) le_rfl
      · exact tabs _ _
    | _ => exact away (.inr _)
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem relays_compiling (e : (y : F.Q) → Option (F.R y) → V) (S) : Relays (opMark (Γ := Γ) c false) (onBelow (MoulinUnaided.EngineWire.Join.netMark c false))
    (opCode e) (leftCode (netCode e)) (compilingParts L S) := by
  refine ⟨fun x s hx => ?_, fun x s hx => Law.calls_mono (calls_compilingParts L S x s).law (by simpa using hx)⟩
  obtain ⟨y, hy, rfl⟩ := op_of hx
  exact ⟨.inl (.base y), id, hy, rfl, fun _ => rfl⟩
theorem relays_keeping {Q : Type} {R : Q → Type} {a : Q → Bool} (code : (y : Q) → R y → V) :
    Relays (onBelow a) a (leftCode code) code (keeping (Γ := Γ) Parts.byParts) := by
  refine ⟨?_, ?_⟩ <;> rintro (y | z) T hx
  · exact ⟨y, id, hx, rfl, fun _ => rfl⟩
  · cases hx
  · exact ⟨by simpa using hx, fun _ => trivial⟩
  · exact fun _ _ => trivial

variable {𝒜 : Caller F Γ α} {A : Asker F Γ α} {b : Prop} {enc : (x : Move F Γ ⊕ Small Γ) → Asking F Γ x → 𝒜.S.V} {q d h : ℕ}
  (u : ∀ i, Plays (wireMark c false) (Fit b (wireMark c false) enc) 𝒜.start q d h (A i) (𝒜.tree i))
include u
theorem plays_drawing (x) : Plays (wireMark c false) (Fit b (wireMark c false) enc) 𝒜.start q d h (drawingParts Φ A x)
    ((drawing Φ 𝒜).tree x) := ((u x).under (relays_padding Φ enc) _).under (relays_keeps _ fun _ _ => rfl) _
theorem plays_wired (x) : Plays (opMark c false) (Fit b (opMark c false) (opCode fun y => enc (.inl (.base y)))) 𝒜.start q d h
    (Fixed.wiredParts L A x) (wired L 𝒜 x) := (u x).under (relays_wiring L enc _) _
theorem plays_compiled (x) : Plays (MoulinUnaided.EngineWire.Join.netMark c false) (Fit b (MoulinUnaided.EngineWire.Join.netMark c false) (netCode fun y => enc (.inl (.base y)))) 𝒜.start q d h
    (Fixed.compileParts L (drawingParts Φ A) x) ((compiled Φ L 𝒜).tree x) :=
  ((plays_wired L (𝒜 := drawing Φ 𝒜) (plays_drawing Φ u) _).under (relays_compiling L _ _) _).under (relays_keeping _) _
end Graupel.Keygen.Program.QuantumWire

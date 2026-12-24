import Graupel.Keygen.Program.OnCalls.Statement
import Graupel.Keygen.Program.Fixed.Main
import Graupel.Keygen.Program.Proof.QuantumWire
import MoulinUnaided.Bytes.Tested.Main
/-! # The term for collisions at single calls of the hash: the theorems -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.OnCalls.Main
open Classical Common _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Bytes
open Graupel.Keygen.Program.Quantum hiding mark lifted Played Covers Lifted Solvers Bound Counts
open Graupel.Keygen.Program.QuantumWire hiding Bound Hashed toPrf found

section
variable {G α} {F : Moulin.Engine.Face G} {Γ : Suite G} (ρ L) (K : Moulin.Engine.After F α)
theorem fixedGame (A : Asker F Γ α) : Fixed.openParts ρ L K A = partsFrom ρ L (fun s => Fixed.desk L s.W) K A := by
  unfold Fixed.openParts partsFrom Fixed.wiredParts; rfl
variable {X B} (V : Format G X B) (h) (Φ : Wider Γ) {𝒜 : Caller F Γ α} {c : F.Q → Bool} {q d n w M : ℕ}
attribute [local irreducible] constants Fixed.openParts QuantumWire.opened
theorem plays_finder (pw : Law.Pointwise c (fun _ => true) 1 K.answer) (out : ∀ y, c y → F.outer y)
    (u : 𝒜.Caps (QuantumWire.wireMark c false) 1 q d n) : Plays (fun _ => false) (Law.Plain (fun _ => true) · 1) 𝒜.start q d 0
      (toCalls K V h (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) ((finder V h Φ ρ L K 𝒜).tree ()) :=
  (plays_opened (𝒜 := drawing Φ 𝒜) ρ L (plays_drawing Φ (Quantum.plays_caps u _)) pw out).loose
    (relays_keeps (V := Unit) (enc := fun _ _ => ()) (code := fun _ _ => ()) _ fun _ _ => rfl).pointwise (fun _ T => pure (picked V h T)) _
theorem solves_finder (k : Cheap K c w) (u : 𝒜.Caps (QuantumWire.wireMark c false) 1 q d n)
    (hm : ∀ i, Law.Calls (QuantumWire.wireMark (!c ·) true) (𝒜.shadow i) M) :
    Solves (finder V h Φ ρ L K 𝒜) (toCalls K V h (Fixed.openParts ρ L K (drawingParts Φ 𝒜.shadow))) (fun _ => true) q d (n + w * (2 * M + 2)) := by
  have p := plays_finder ρ L K V h Φ k.marked k.outer u
  have v := plays_drawing Φ (Quantum.plays_caps u fun _ _ => 0)
  exact ⟨same_of_alike p.alike, ⟨u.1, fun _ => p.caps⟩, fun _ => live_relay
    (relays_keeps (V := Unit) (enc := fun _ _ => ()) (code := fun _ _ => ()) _ fun _ _ => rfl) (fun _ _ => by trivial)
    (plays_opened (𝒜 := drawing Φ 𝒜) ρ L v k.marked k.outer).caps
    (live_opened (𝒜 := drawing Φ 𝒜) ρ L v k (calls_drawing Φ (fun _ _ _ _ _ _ => rfl) hm)) _⟩
end

theorem cost : Cost := fun G Γ X B V h bytes α F Φ ρ L K A n q => by
  refine ⟨fun a => ?_, behindParts_inForm _ _, fun a => ?_⟩
  · have form (x) := Tested.padded _ _ _ _ _ _ Φ A x (a x)
    have f := parts_le (ρ := ρ) (L := L) (K := K) (w₀ := fun s => Fixed.desk L s.W) bytes (fun _ => rfl) form
    rw [← fixedGame] at f
    exact add_le_add_left (add_le_add_right f _) _
  · have t (x) := ((Tested.tests G F Γ α _ V.writing).2 A x).2.2
    exact ⟨fun x => (t x _ _).1 (a.messages x), fun x => (t x _ _).1 (a.hashes x), a.tosses⟩
theorem on_wire : OnWire := fun α H T N C R n Γ Φ L A m q X B V h bytes z a =>
  have c := cost _ Γ X B V h bytes α _ Φ (rules T N C R n) L ((rest H T N C R).after layout)
  (Fixed.Main.on_wire α H T N C R n Γ Φ L _ m q z ((c A m q).2.2 a)).trans (add_le_add_right ((c _ m q).1 (c A m q).2.1) _)
theorem quantum : Bound := fun α H o T N C R n Γ Φ L 𝒜 q d c m g X B V h bytes form z a u k => by
  have b := QuantumWire.bound Fixed.Main.on_wire α H o T N C R n Γ Φ L 𝒜 q d c m g z a u k
  have v := mark_wire (o := o) ▸ u
  have f := parts_le (ρ := rules T N C R n) (L := L) (K := (rest H T N C R).after layout) (w₀ := fun s => Fixed.desk L s.W) bytes (fun _ => rfl)
    (A := drawingParts Φ 𝒜.shadow) fun x => Tested.padded _ _ _ _ _ _ Φ _ x (form x)
  rw [← fixedGame, onWhole, Bytes.onCalls, collision_alike _ _ (plays_toCollision Φ _ L (functionality_pointwise a) (fun _ => outer_of) v).alike,
    collision_alike _ _ (plays_finder _ L _ V h Φ (functionality_pointwise a) (fun _ => outer_of) v).alike] at f
  exact b.trans (add_le_add_right (add_le_add_left (add_le_add_right f _) _) _)
theorem solver : Solver := fun _ _ o _ _ _ _ _ _ _ Φ L _ _ _ _ _ _ _ V h s u =>
  solves_finder _ L _ V h Φ (cheap_rest s) (mark_wire (o := o) ▸ u.1) (loud u)
end Graupel.Keygen.Program.OnCalls.Main

import Graupel.Keygen.Quantum.Proof.Acts
import Quantum.Lift.Proof.Mixture
import Quantum.Lift.Proof.Layers
/-! # Named layers, by Born's rule -/
namespace Graupel.Keygen.Quantum
theorem programs : Programs := fun _ _ _ _ _ _ _ _ L _ _ _ k _ _ 𝒜 q d _ _ u c =>
  have r := u.2.runs c
  ⟨r, fun i => u.1 _ ▸ r.1 i, fun E T i φ => _root_.Quantum.Lifting.born _ _ _ _ E _ T (𝒜.through L) (fun _ => false) (k + 1) q d 0 i φ
    ⟨r.2.1.1, fun j => (r.2.1.2 j).mono (fun _ v => v.plain) le_rfl le_rfl le_rfl⟩⟩
theorem usual : Usual := fun _ _ _ _ _ _ _ _ _ _ _ L o' 𝒜 k q d n b enc r inj => by
  have w : (𝒜.through L).Within (Sum.elim o' fun _ => true) (Common.Law.Plain (Sum.elim o' fun _ => true) · (k + 1)) q d n :=
    ⟨⟨r.2.1.1, fun j => (r.2.1.2 j).mono (fun _ v => v.plain) le_rfl le_rfl le_rfl⟩, r.2.2⟩
  have t := _root_.Quantum.Lifting.trims _ _ _ _ (𝒜.through L) _ _ q d n b w
  have u := _root_.Quantum.Lifting.unrolls _ _ _ _ _ ((𝒜.through L).trimmed _ b n) _ _ enc (k + 1) q d n inj t.1
  exact ⟨u.1, fun i σ h s st => (t.2 i σ h s).trans (u.2 i σ h s st)⟩
end Graupel.Keygen.Quantum

import Aggregate.Kernel.Proof.AnyJoin
import Aggregate.Kernel.Proof.Dump
import Aggregate.Kernel.Statement.Lists
/-! # The claims at a dump, from the tests on packed data that equal its files -/

namespace Aggregate.Iop.Fidelity.Kernel.Files

open Aggregate.Kernel

variable {d : Dump} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert}

/-- At each of these bytes, the list and the placement are those of the dump. -/
def Same (d : Dump) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (bytes : List ℕ) : Prop :=
  ∀ b ∈ bytes, file b = d.listOf b ∧ P b = d.placementOf b

theorem module_of (h : Mod.Fidelity.End.Passed file P) (e : Same d file P Mod.Fidelity.End.bytes) : d.PassesModule :=
  have p : Mod.Fidelity.End.Passed d.listOf d.placementOf := fun b hb => (e b hb).1 ▸ (e b hb).2 ▸ h b hb
  ⟨p, fun _ keys reg => ⟨p, keys, reg⟩⟩

theorem ring_of (h : RingForm.Pinned.Passed file P) (e : Same d file P RingForm.Rec.bytes)
    (h' : ∀ F₀, Set.InjOn (High.names F₀) {b | b ∈ High.bytes} → High.Premises F₀ file P) (e' : Same d file P High.bytes) : d.PassesRing :=
  have p : RingForm.Pinned.Passed d.listOf d.placementOf := fun b hb => (e b hb).1 ▸ (e b hb).2 ▸ h b hb
  ⟨p, fun _ keys => ⟨⟨fun b hb => (p b hb).2.1, keys⟩, fun reg => ⟨p, keys, reg⟩⟩, fun F₀ keys =>
    ⟨⟨fun b hb => (e' b hb).1 ▸ (h' F₀ keys).1.1 b hb, keys⟩, fun b hb => (e' b hb).1 ▸ (e' b hb).2 ▸ (h' F₀ keys).2 b hb⟩⟩

theorem any_of (h : ∀ key, Set.InjOn (Unregistered.names key) {b | b ∈ Pinned.Any.bytes} → Unregistered.Premises builtSalt key file P)
    (e : Same d file P Pinned.Any.bytes) : d.PassesUnregistered := fun key keys =>
  let ⟨s, p, r⟩ := h key keys
  ⟨s, fun b hb => (e b hb).1 ▸ (e b hb).2 ▸ p b hb, r⟩

theorem tree_of (h : Tree.Files.Tested ⟨fun c => file (300 + c.lc), fun c k => P (300 + 100 * k + c.lc), file, P⟩)
    (m : ∀ c ∈ Tree.Rec.sizes, file (300 + c.lc) = d.list (300 + c.lc) ∧
      P (300 + 100 * 0 + c.lc) = d.placement (300 + 100 * 0 + c.lc) ∧ P (300 + 100 * 1 + c.lc) = d.placement (300 + 100 * 1 + c.lc))
    (o : ∀ x ∈ Tree.Rec.outers, file x.1 = d.list x.1 ∧ P x.1 = d.placement x.1) : d.PassesTree := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨e₁, e₂, e₃⟩ := m c hc
    have := h.1 c hc
    dsimp only at this ⊢
    rwa [e₁, e₂, e₃] at this
  · obtain ⟨e₁, e₂⟩ := o x hx
    have := h.2 x hx
    dsimp only at this ⊢
    rwa [e₁, e₂] at this

end Aggregate.Iop.Fidelity.Kernel.Files

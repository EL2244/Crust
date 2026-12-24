import Rust.Proof.Code.Methods

/-! A key that the methods returned holds what is computed from its bytes. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

theorem of_ok {α : Type} {m : Result α} {p : α → Prop} {x : α} (h : m ⦃ p ⦄) (e : m = ok x) : p x := by
  rw [e] at h; exact (WP.spec_ok _).1 h

theorem OkIff.mono {α ε : Type} {c : Prop} {p q : α → Prop} (h : ∀ x, p x → q x) {r : core.result.Result α ε} :
    OkIff c p r → OkIff c q r := by
  cases r
  · exact fun ⟨a, b⟩ => ⟨a, h _ b⟩
  · exact id

variable [Unspecified]

namespace Standard

theorem Private.holds {key seed} (h : Private key seed) :
    ∃ (_ : Outside) (_ : Contracts), Holds (paramSet key.alg) key.key seed := by
  cases h with
  | generate h => obtain ⟨-, _, rfl, b⟩ := of_ok (Standard.generate _ _) h; exact ⟨_, ‹_›, b⟩
  | from_seed h => obtain ⟨_, rfl, b⟩ := of_ok (Standard.from_seed _ _) h; exact ⟨_, ‹_›, b⟩
  | from_bytes h => obtain ⟨_, rfl, b, _⟩ := of_ok (Standard.from_bytes _ _) h; exact ⟨_, ‹_›, b⟩

theorem encapsulation_key [Outside] [Contracts] {key : fastfrodo.frodo.DecapsulationKey} {seed} (h : Holds (paramSet key.alg) key.key seed) :
    key.encapsulation_key ⦃ r => r.alg = key.alg ∧ HoldsPublic (paramSet key.alg) r.key ∧ pkOf r.key = pkOf key.key.public ⦄ := by
  unfold fastfrodo.frodo.DecapsulationKey.encapsulation_key
  step as ⟨pk, hp⟩
  have hw : PublicKey.wf pk := hp ▸ h.pair.1.1
  step as ⟨r, a, b, c⟩
  subst hp
  exact ⟨⟨a, b.trans h.2.1⟩, c⟩

theorem clone [Outside] [Contracts] {key : fastfrodo.frodo.EncapsulationKey} (h : HoldsPublic (paramSet key.alg) key.key) :
    fastfrodo.frodo.EncapsulationKey.Insts.CoreCloneClone.clone key ⦃ r =>
      r.alg = key.alg ∧ HoldsPublic (paramSet key.alg) r.key ∧ pkOf r.key = pkOf key.key ⦄ := by
  unfold fastfrodo.frodo.EncapsulationKey.Insts.CoreCloneClone.clone
  have hw := h.1
  step as ⟨r, a, b, c⟩
  exact ⟨⟨a, b.trans h.2⟩, c⟩

theorem Public.holds {key} (h : Public key) :
    ∃ (_ : Outside) (_ : Contracts), HoldsPublic (paramSet key.alg) key.key := by
  induction h with
  | from_bytes h => obtain ⟨_, rfl, b, _⟩ := of_ok (public_from_bytes _ _) h; exact ⟨_, ‹_›, b⟩
  | of_private p h =>
    obtain ⟨_, _, p⟩ := p.holds
    obtain ⟨a, b, _⟩ := of_ok (encapsulation_key p) h
    exact ⟨_, ‹_›, a ▸ b⟩
  | clone _ h ih =>
    obtain ⟨_, _, p⟩ := ih
    obtain ⟨a, b, _⟩ := of_ok (Standard.clone p) h
    exact ⟨_, ‹_›, a ▸ b⟩

end Standard

namespace Ephemeral

theorem Private.holds {key seed} (h : Private key seed) :
    ∃ (_ : Outside) (_ : Contracts), Holds (paramSet key.alg) key.key seed := by
  cases h with
  | generate h => obtain ⟨-, _, rfl, b⟩ := of_ok (Ephemeral.generate _ _) h; exact ⟨_, ‹_›, b⟩
  | from_bytes h => obtain ⟨_, rfl, b, _⟩ := of_ok (Ephemeral.from_bytes _ _) h; exact ⟨_, ‹_›, b⟩

theorem Public.holds {key} (h : Public key) :
    ∃ (_ : Outside) (_ : Contracts), HoldsPublic (paramSet key.alg) key.key := by
  induction h with
  | from_bytes h => obtain ⟨_, rfl, b, _⟩ := of_ok (public_from_bytes _ _) h; exact ⟨_, ‹_›, b⟩

end Ephemeral

end FrodoAsm.Verus.Kem

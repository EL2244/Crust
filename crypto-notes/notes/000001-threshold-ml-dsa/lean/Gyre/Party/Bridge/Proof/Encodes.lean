import Gyre.Party.Statement.Claim
import Gyre.Party.Proof.AlgebraLists
/-! # The texts below have a one-to-one encoding, and so does the translator's own

Every type inside a text of `Gyre.Keyed` is countable, so texts have a one-to-one map to bytes. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical

section
variable {p : Setup}
deriving instance Countable for Gyre.Engine.Header
deriving instance Countable for Gyre.Engine.Event
end
section
variable {p : Setup} {π : Gyre.Keyed.Primitives} [Countable π.kem.CT] [Countable π.kem.EK]
instance : Countable (Gyre.Keyed.Wire p π) :=
  Function.Injective.countable (f := fun w : Gyre.Keyed.Wire p π => (w.spare, w.ct, w.c, w.kappa, w.item))
    fun a b h => by cases a; cases b; simp_all
instance : Countable (Gyre.Keyed.Head p π) :=
  Function.Injective.countable (f := fun w : Gyre.Keyed.Head p π => (w.wires, w.sigma, w.gamma))
    fun a b h => by cases a; cases b; simp_all
instance : Countable (Gyre.Keyed.Script p π) :=
  Function.Injective.countable (f := fun w : Gyre.Keyed.Script p π => (w.D, w.heads, w.rest))
    fun a b h => by cases a; cases b; simp_all
instance : Countable (Gyre.Keyed.Label p π) :=
  Function.Injective.countable (f := fun w : Gyre.Keyed.Label p π => (w.members, w.script, w.rho, w.t))
    fun a b h => by cases a; cases b; simp_all
instance : Countable (Gyre.Keyed.Job p π) :=
  Function.Injective.countable (f := fun j : Gyre.Keyed.Job p π => match j with | .keygen => none | .sign a w B => some (a, w, B))
    fun a b h => by cases a <;> cases b <;> simp_all
instance : Countable (Gyre.Keyed.Claim p π) :=
  Function.Injective.countable (f := fun j : Gyre.Keyed.Claim p π => match j with
    | .vote => (none : Option (Gyre.Keyed.Script p π × Option (List Fq))) | .vouch V => some (V, none) | .shares V v => some (V, some v))
    fun a b h => by cases a <;> cases b <;> simp_all
instance : Countable (Gyre.Keyed.Text p π) :=
  Function.Injective.countable (f := fun j : Gyre.Keyed.Text p π => match j with
    | .hello n job ek => (Sum.inl (n, job, ek) : (ℕ × Gyre.Keyed.Job p π × π.kem.EK) ⊕ (Gyre.Keyed.Batch p π × Gyre.Keyed.Head p π) ⊕
        Party p ⊕ (Gyre.Keyed.Batch p π × Gyre.Keyed.Claim p π))
    | .head sid h => .inr (.inl (sid, h)) | .objection i => .inr (.inr (.inl i)) | .claim sid y => .inr (.inr (.inr (sid, y))))
    fun a b h => by cases a <;> cases b <;> simp_all
end
instance (κ : Fixed) : Countable (prims κ).bare.kem.CT := inferInstanceAs (Countable Bytes)
instance (κ : Fixed) : Countable (prims κ).bare.kem.EK := inferInstanceAs (Countable Bytes)
/-- Bytes hold every natural number, one to one. -/
theorem bytes_nat : Function.Injective fun n : ℕ => (List.replicate n (0 : Fin 256) : Bytes) := fun a b h => by
  simpa using congrArg List.length h
theorem encodes : Encodes := fun p κ => by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Gyre.Keyed.Text p (prims κ).bare)
  exact ⟨fun x => List.replicate (f x) 0, bytes_nat.comp hf⟩
theorem digestBytes_injective : Function.Injective digestBytes := fun _ _ h => List.ofFn_injective h
theorem text_useText_injective : Function.Injective fun u => text (useText u) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; simp [useText, text] at h; done) |
    (exfalso; simp [useText, text] at h; exact absurd h.1 (by decide))
theorem enc_injective : Function.Injective enc := by
  rintro ⟨u, d⟩ ⟨u', d'⟩ h
  have h' : (0 : Fin 256) :: byte (text (useText u)).length :: (text (useText u) ++ digestBytes d) =
      0 :: byte (text (useText u')).length :: (text (useText u') ++ digestBytes d') := h
  obtain ⟨-, h'⟩ := List.cons.inj h'
  obtain ⟨hl, h''⟩ := List.cons.inj h'
  have lt : ∀ v, (text (useText v)).length < 256 := fun v => by cases v <;> simp [useText, text]
  have hlen : (text (useText u)).length = (text (useText u')).length := by
    have := congrArg Fin.val hl
    rwa [val_byte (lt u), val_byte (lt u')] at this
  obtain ⟨h1, h2⟩ := List.append_inj h'' hlen
  rw [text_useText_injective h1, digestBytes_injective h2]
end Gyre.Party.Bridge

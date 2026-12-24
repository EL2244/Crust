import Gyre.Prf.Words.Statement.Code
/-! # The written code is free of prefixes -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party)

class Parts (α : Type) [Writes α] : Prop where apart : Apart α
variable {α β : Type} [Writes α] [Writes β] {n : ℕ} {p : Setup} {π : Primitives}
theorem same [Parts α] {a b : α} {s t : Bytes} (h : write a ++ s = write b ++ t) : a = b := Parts.apart a b s t h
theorem Apart.injective (h : Apart α) : Function.Injective (write (α := α)) := fun a b e => h a b [] [] (by rw [e])
theorem through [Parts β] (f : α → β) (hf : Function.Injective f) (w : ∀ a, write a = write (f a) := by intro; rfl) : Parts α :=
  ⟨fun a b _ _ h => hf (same (by rwa [w a, w b] at h))⟩
theorem low {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : Fin.ofNat 256 a = Fin.ofNat 256 b) : a = b := by
  have := congrArg Fin.val h; simp only [Fin.val_ofNat] at this; omega
theorem number_apart (a b : ℕ) (s t : Bytes) (h : number a ++ s = number b ++ t) : a = b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rw [number.eq_1 a, number.eq_1 b] at h
    split_ifs at h with x y y <;> obtain ⟨u, v⟩ := List.cons.inj h <;> have := low (by omega) (by omega) u
    · exact this
    · omega
    · omega
    · have := ih (a / 128) (by omega) _ v; omega
theorem brief (b : Bytes) : (write b).length ≤ 3 * b.length + 1 := by
  induction b with
  | nil => exact le_rfl
  | cons x b ih =>
    have : (number x).length ≤ 2 := by
      rw [number.eq_1]; split_ifs; · simp
      rw [number.eq_1, if_pos (by omega)]; simp
    change (number x ++ write b).length + 1 ≤ _
    rw [List.length_append, List.length_cons]; omega
instance : Parts ℕ := ⟨number_apart⟩
instance : Parts (Fin n) := through Fin.val Fin.val_injective
instance [NeZero n] : Parts (ZMod n) := through ZMod.val (ZMod.val_injective n)
instance : Parts Bool := ⟨fun a b _ _ h => by
  have := (List.cons.inj h).1
  revert this; cases a <;> cases b <;> decide⟩
instance [Parts α] [Parts β] : Parts (α × β) := ⟨fun a b s t h => by
  change (write a.1 ++ write a.2) ++ s = (write b.1 ++ write b.2) ++ t at h
  rw [List.append_assoc, List.append_assoc] at h
  have e := same h
  rw [e] at h
  exact Prod.ext e (same (List.append_cancel_left h))⟩
instance [Parts α] [Parts β] : Parts (α ⊕ β) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance [Parts α] : Parts (Option α) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance [Parts α] : Parts (List α) := ⟨fun a => by
  induction a with
  | nil => intro b _ _ h; cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)
  | cons x a ih =>
    intro b s t h
    rcases b with _ | ⟨y, b⟩
    · exact absurd (List.cons.inj h).1 (by decide)
    · have h := (List.cons.inj h).2
      change (write x ++ entries a) ++ s = (write y ++ entries b) ++ t at h
      rw [List.append_assoc, List.append_assoc] at h
      cases same h
      rw [ih b s t (List.append_cancel_left h)]⟩
instance [Parts α] : Parts (Fin n → α) := through List.ofFn List.ofFn_injective
instance : Parts (Finset (Fin n)) := through (fun s i => decide (i ∈ s)) fun a b h => Finset.ext fun i => by simpa using congrFun h i
instance : Parts (Finset (Fin n × Fin n)) :=
  through (fun s i j => decide ((i, j) ∈ s)) fun a b h => Finset.ext fun x => by simpa using congrFun (congrFun h x.1) x.2
instance : NeZero q := ⟨by norm_num [q]⟩
instance : Parts (Engine.Header p) := through (fun h => (h.points, h.sigma, h.gamma, h.rows)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Parts (Engine.Event p) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Engine.Name p) := through (fun x => (x.members, x.view, x.rho, x.t)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Parts (Engine.Task p) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Reshare.Committee p) := through (fun c => (c.members, c.point, c.T, c.f)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Parts (Reshare.Name p) := ⟨fun a => by
  induction a with
  | born => intro b _ _ h; cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)
  | moved x c r M V ih =>
    intro b s t h
    rcases b with _ | ⟨y, c', r', M', V'⟩
    · exact absurd (List.cons.inj h).1 (by decide)
    · have h := (List.cons.inj h).2
      change (history x ++ write (c, r, M, V)) ++ s = (history y ++ write (c', r', M', V')) ++ t at h
      rw [List.append_assoc, List.append_assoc] at h
      cases ih y _ _ h
      cases same (List.append_cancel_left h); rfl⟩
instance : Parts (Reshare.Kind p) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Reshare.Task p) := through (fun x => (x.kind, x.rows)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
section
variable [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK] [Parts π.kem.EK] [Parts π.kem.CT] [Parts π.sig.PK]
omit [Writes π.kem.EK] [Writes π.sig.PK] [Parts π.kem.EK] [Parts π.sig.PK] in
instance : Parts (Parcel π) := through (fun w => (w.ct, w.c, w.kappa, w.item)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Parts (Typed.Head p) := through (fun h => (h.digests, h.sums)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
instance : Parts Typed.Job := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Node p π) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Typed.In p π) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Late.In (kinds p π)) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
end
instance : Parts Party.Label := through Party.Label.ctorIdx (by intro a b; cases a <;> cases b <;> decide)
instance : Parts Party.Input := through Subtype.val Subtype.val_injective
instance (κ : Party.Fixed) : Parts (Party.Bridge.prims κ).kem.EK := inferInstanceAs (Parts Bytes)
instance (κ : Party.Fixed) : Parts (Party.Bridge.prims κ).kem.CT := inferInstanceAs (Parts Bytes)
instance (κ : Party.Fixed) : Parts (Party.Bridge.prims κ).sig.PK := inferInstanceAs (Parts Bytes)
end Gyre.Prf.Words

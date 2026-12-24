import Sylvanite.Spec.Nizk.Wire
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
import Sylvanite.Spec.Math.Nizk.Natural
/-!
Countability of the NIZK oracle query, proof and message types, and the tags that begin wire strings; under `w.Inj`,
`Wire.str` and `Wire.enc` are injective.
-/
namespace Sylvanite.Nizk
open Hash Fips202

theorem number_inj {α : Type} [Countable α] : Function.Injective (number (α := α)) := by
  have h : ∃ f : α → ℕ, Function.Injective f := Countable.exists_injective_nat α
  intro a b e
  simp only [number, dif_pos h] at e
  exact h.choose_spec e

instance {St Msg Leaf D : Type} [Countable St] [Countable Msg] [Countable Leaf] [Countable D] :
    Countable (HQ St Msg Leaf D) :=
  Function.Injective.countable (f := fun q : HQ St Msg Leaf D =>
    (match q with
      | .init s => .inl s
      | .root a b => .inr (.inl (a, b))
      | .absorb i h m => .inr (.inr (.inl (i, h, m)))
      | .leaf i v => .inr (.inr (.inr (.inl (i, v))))
      | .node i a b => .inr (.inr (.inr (.inr (i, a, b)))) :
      St ⊕ D × D ⊕ ℕ × D × Msg ⊕ ℕ × Leaf ⊕ ℕ × D × D))
    (by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all)

instance {D : Type} [Countable D] : Countable (XQ D) :=
  Function.Injective.countable (f := fun q : XQ D =>
    (match q with | .chal i h => .inl (i, h) | .query h n => .inr (h, n) : ℕ × D ⊕ D × ℕ))
    (by rintro (_ | _) (_ | _) h <;> simp_all)

instance {Msg Part D : Type} [Countable Msg] [Countable Part] [Countable D] :
    Countable (Proof Msg Part D) :=
  Function.Injective.countable
    (f := fun π : Proof Msg Part D => (π.rt, π.msgs, π.nonce, π.parts, π.sibs))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

instance {F K : Type} [Countable F] [Countable K] {d η nz : ℕ} :
    Countable (TailA.Msg F K d η nz) :=
  Function.Injective.countable (f := fun q : TailA.Msg F K d η nz =>
    (match q with
      | .c x => .inl x | .z x => .inr (.inl x) | .s x => .inr (.inr (.inl x))
      | .v x => .inr (.inr (.inr x)) :
      Polys F η d ⊕ (Fin nz → F) ⊕ K × K ⊕ (Fin (d + 1) → K)))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)

instance {F : Type} [Countable F] {d η nz ρ dq : ℕ} : Countable (TailB.Msg F d η nz ρ dq) :=
  Function.Injective.countable (f := fun q : TailB.Msg F d η nz ρ dq =>
    (match q with | .c x => .inl x | .z x => .inr (.inl x) | .q x => .inr (.inr x) :
      Polys F η d ⊕ (Fin nz → F) ⊕ Polys F ρ dq))
    (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

namespace Wire
variable {St Msg Leaf : Type} (w : Wire St Msg Leaf) {B : ℕ}

/-- The offset of the kind and the index in the tag of a block that the code asks for. -/
def slot : (Σ q : Q St Msg Leaf Digest, Ix B q) → ℕ × ℕ
  | ⟨.inl (.init _), _⟩ => (0, 0)
  | ⟨.inl (.root ..), _⟩ => (1, 0)
  | ⟨.inl (.leaf i _), _⟩ => (2, i)
  | ⟨.inl (.node i ..), _⟩ => (3, i)
  | ⟨.inl (.absorb i ..), _⟩ => (4, i)
  | ⟨.inr (.chal i _), _⟩ => (5, i)
  | ⟨.inr (.query ..), _⟩ => (6, 0)

theorem str_tag {x : Σ q : Q St Msg Leaf Digest, Ix B q} {b} (h : w.str x = some b) :
    wordAt b 0 = tag (w.dom + (slot x).1) (slot x).2 ∧ (slot x).1 ≤ 6 ∧ (slot x).2 < 2 ^ 32 := by
  rcases x with ⟨(_ | _ | _ | _ | _) | (_ | _), i⟩ <;>
    simp only [str, hashStr, xofStr, Option.map_eq_some_iff, Option.some.injEq,
      Option.ite_none_right_eq_some] at h
  · obtain ⟨a, -, rfl⟩ := h; exact ⟨wordAt_zero .., by simp [slot]⟩
  · subst h; exact ⟨wordAt_hashIn .., by simp [slot]⟩
  · obtain ⟨h, a, -, rfl⟩ := h; exact ⟨wordAt_hashIn .., by simp [slot], h⟩
  · obtain ⟨h, rfl⟩ := h; exact ⟨wordAt_hashIn .., by simp [slot], h⟩
  · obtain ⟨h, rfl⟩ := h; exact ⟨wordAt_hashIn .., by simp [slot], h⟩
  · obtain ⟨h, rfl⟩ := h; exact ⟨wordAt_streamIn .., by simp [slot], h.1⟩
  · obtain ⟨h, rfl⟩ := h; exact ⟨wordAt_streamIn .., by simp [slot]⟩

variable {w}

theorem Inj.str (hw : w.Inj) {x y : Σ q : Q St Msg Leaf Digest, Ix B q} {b}
    (hx : w.str x = some b) (hy : w.str y = some b) : x = y := by
  obtain ⟨e1, l1, i1⟩ := w.str_tag hx
  obtain ⟨e2, l2, i2⟩ := w.str_tag hy
  have hd := hw.dom
  obtain ⟨k1, k2⟩ := tag_inj (by omega) (by omega) i1 i2 (e1.symm.trans e2)
  replace k1 := Nat.add_left_cancel k1
  clear e1 e2 l1 l2 i1 i2
  rcases x with ⟨(_ | _ | _ | _ | _) | (_ | _), i⟩ <;>
    rcases y with ⟨(_ | _ | _ | _ | _) | (_ | _), j⟩ <;>
    simp only [slot, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, one_ne_zero,
      zero_ne_one] at k1 k2 <;>
    simp only [Wire.str, hashStr, xofStr, Option.map_eq_some_iff, Option.some.injEq,
      Option.ite_none_right_eq_some] at hx hy
  · obtain ⟨a, h1, rfl⟩ := hx
    obtain ⟨a', h2, e⟩ := hy
    obtain rfl := List.append_cancel_left e
    cases hw.st _ _ _ h1 h2; rfl
  · obtain ⟨-, rfl, rfl⟩ := nodeIn_inj (hx.trans hy.symm); rfl
  · subst k2
    obtain ⟨-, a, h1, rfl⟩ := hx
    obtain ⟨-, a', h2, e⟩ := hy
    obtain ⟨-, rfl, rfl⟩ := fsIn_inj e
    cases hw.msg _ _ _ _ h1 h2; rfl
  · subst k2
    cases hw.leaf (hashIn_inj (hx.2.trans hy.2.symm)).2; rfl
  · subst k2
    obtain ⟨-, rfl, rfl⟩ := nodeIn_inj (hx.2.trans hy.2.symm); rfl
  · subst k2
    obtain ⟨-, rfl, e1, e2⟩ := streamIn_inj (hx.2.trans hy.2.symm)
    obtain ⟨s, t⟩ := i
    obtain ⟨s', t'⟩ := j
    obtain rfl : s = s' := Fin.ext (ofNat_inj (by omega) (by omega) e1)
    obtain rfl : t = t' := Fin.ext (ofNat_inj hx.1.2 hy.1.2 e2)
    rfl
  · obtain ⟨-, rfl, e1, e2⟩ := streamIn_inj (hx.2.trans hy.2.symm)
    obtain ⟨s, t⟩ := i
    obtain ⟨s', t'⟩ := j
    obtain rfl := ofNat_inj (by have := hx.1.1; omega) (by have := hy.1.1; omega) e1
    obtain rfl : t = t' := Fin.ext (ofNat_inj hx.1.2.1 hy.1.2.1 e2)
    obtain rfl : s = s' := hx.1.2.2.trans hy.1.2.2.symm
    rfl

/-- Every string starts with a tag of kind `dom, …, dom + 6` or `dom + 63`. -/
theorem enc_tag (w : Wire St Msg Leaf) (x : Σ q : Q St Msg Leaf Digest, Ix B q) :
    ∃ k i, (k ≤ 6 ∨ k = 63) ∧ i < 2 ^ 32 ∧ wordAt (w.enc x) 0 = tag (w.dom + k) i := by
  unfold enc
  cases h : w.str x with
  | none => exact ⟨63, 0, .inr rfl, by norm_num, wordAt_zero ..⟩
  | some b => exact ⟨_, _, .inl (w.str_tag h).2.1, (w.str_tag h).2.2, (w.str_tag h).1⟩

variable [Countable St] [Countable Msg] [Countable Leaf]

instance : Countable (Σ q : Q St Msg Leaf Digest, Ix (St := St) B q) :=
  have : ∀ q : Q St Msg Leaf Digest, Countable (Ix B q) := fun q => by cases q <;> infer_instance
  inferInstance

theorem Inj.enc (hw : w.Inj) : Function.Injective (w.enc (B := B)) := by
  have hd := hw.dom
  have ne : ∀ (x : Σ q : Q St Msg Leaf Digest, Ix B q) b r, w.str x = some b →
      b ≠ bytesOfLane (tag (w.dom + 63) 0) ++ r := fun x b r h e => by
    obtain ⟨e1, l1, i1⟩ := w.str_tag h
    rw [e, wordAt_zero] at e1
    have := (tag_inj hd (by omega) (by norm_num) i1 e1).1
    omega
  intro x y e
  unfold Wire.enc at e
  cases hx : w.str x <;> cases hy : w.str y <;> rw [hx, hy] at e
  · exact number_inj (List.replicate_left_injective _ (List.append_cancel_left e))
  · exact absurd e.symm (ne _ _ _ hy)
  · exact absurd e (ne _ _ _ hx)
  · exact hw.str hx (hy.trans (congrArg some e.symm))

end Wire

end Sylvanite.Nizk

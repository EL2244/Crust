import ExactSeeds.Proof.RunsValues
import Common.Tools.Ring
/-! # What two openings show on true values

These facts say what the controls on gates and nonces give away. They speak of the true values behind the engine alone, and no rule of
a party plays a part. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Common

variable {Q : Type} {R : Q → Type} (N : ℕ) (ρ : Rule) (σ : Slots) (A : Mat) (s : Pair) (h : Held ρ)
theorem first_of_pure {α β : Type} {x y : α} {u v : β} (e : (pure (x, u) : Prog Q R (α × β)) = pure (y, v)) : x = y :=
  congrArg Prod.fst (Prog.ret.inj e)

/-- Two values of Low under one gate differ by a value that reads no gate. It is the same under every other gate, and for all values
of the gates. -/
theorem low_difference_reads_no_gate {a a' g g' : Name} {w w' : Tops} {c c' : Chal} (γ : Name → Vec 6 ℤ) {V V' U U' : Vec 6 Fq}
    {x x' y y' : Held ρ} (e : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g w c h = pure (V, x))
    (e' : (trueValues (Q := Q) (R := R) N ρ σ A s).low a' g w' c' h = pure (V', x'))
    (f : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g' w c { h with gate := γ } = pure (U, y))
    (f' : (trueValues (Q := Q) (R := R) N ρ σ A s).low a' g' w' c' { h with gate := γ } = pure (U', y')) : V - V' = U - U' := by
  rw [← first_of_pure e, ← first_of_pure e', ← first_of_pure f, ← first_of_pure f']
  funext k
  simp only [Pi.sub_apply, Held.nonce]
  ring
/-- On the true replies to Top, two values of Low for two attempts under one gate differ by the difference of the two low parts
`κ(A y) + c s₂`, which the gate was to hide. -/
theorem low_difference_shows_low_parts {a a' g : Name} {c c' : Chal} {V V' : Vec 6 Fq} {x x' : Held ρ}
    (e : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g (tops (A.app (modq (h.nonce a)))) c h = pure (V, x))
    (e' : (trueValues (Q := Q) (R := R) N ρ σ A s).low a' g (tops (A.app (modq (h.nonce a')))) c' h = pure (V', x')) :
    V - V' = modq (fun k => kappa (A.app (modq (h.nonce a)) k) + scale c s.2 k) -
      modq fun k => kappa (A.app (modq (h.nonce a')) k) + scale c' s.2 k := by
  rw [← first_of_pure e, ← first_of_pure e']
  funext k
  simp only [Pi.sub_apply, tops, ExactSeeds.Proof.Runs.low_form, modq]
  push_cast
  ring
/-- Two values of Low for one attempt and one gate, under the same reply to Top and the challenges `c` and `c'`, differ by
`(c - c') s₂`. -/
theorem low_twice_shows_key {a g : Name} {w : Tops} {c c' : Chal} {V V' : Vec 6 Fq} {x x' : Held ρ}
    (e : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g w c h = pure (V, x))
    (e' : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g w c' h = pure (V', x')) : V - V' = scale (c - c') (modq s.2) := by
  rw [← first_of_pure e, ← first_of_pure e', ← modq_scale, sub_scale]
  funext k
  simp only [Pi.sub_apply, modq]
  push_cast
  ring
/-- Two responses of Release on one attempt, under the challenges `c` and `c'`, differ by `(c - c') s₁`. -/
theorem release_twice_shows_key {a : Name} {c c' : Chal} {z z' : Vec 5 Fq} {x x' : Held ρ}
    (e : (trueValues (Q := Q) (R := R) N ρ σ A s).release a c h = pure (z, x))
    (e' : (trueValues (Q := Q) (R := R) N ρ σ A s).release a c' h = pure (z', x')) : z - z' = scale (c - c') (modq s.1) := by
  rw [← first_of_pure e, ← first_of_pure e', sub_scale]
  abel
/-- The premises of these facts are met: Low and Release give one value each, and leave the held values as they are. -/
theorem openings_give_values (a g : Name) (w : Tops) (c : Chal) :
    (∃ V, (trueValues (Q := Q) (R := R) N ρ σ A s).low a g w c h = pure (V, h)) ∧
      ∃ z, (trueValues (Q := Q) (R := R) N ρ σ A s).release a c h = pure (z, h) := ⟨⟨_, rfl⟩, _, rfl⟩
end ExactSeeds.Robust.Witness

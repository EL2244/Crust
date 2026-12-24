import Pingo.Lasting.Statement.Lines
import Pingo.Coin.Proof.Window
import Pingo.Relation.Proof.Wrap

/-! # Facts on rows that keep a line -/
namespace Pingo.Lasting.OnLine
open Pingo.Coin
variable {ρ : Row}

/-- The rows of Table 5 of proofs/pingo.md keep their own lines. -/
theorem of_mem (h : ρ ∈ rows) : OnLine ρ :=
  have v := Coin.Proof.rowValues ρ h
  ⟨⟨ρ, h, ⟨ρ.level2, ρ.nE, ρ.v0, ρ.v1⟩, by rw [moved, ← v.far]⟩, v, Coin.Proof.rowSizes.2 ρ h⟩
instance : Coe (ρ ∈ rows) (OnLine ρ) := ⟨of_mem⟩

/-- A fact on the lines that reads no level and no chain. -/
@[elab_as_elim] theorem elim {P : Row → Prop} (h : OnLine ρ) (k : ∀ b ∈ rows, ∀ p, P (moved b p)) : P ρ :=
  let ⟨⟨b, m, p, e⟩, _⟩ := h; e ▸ k b m p
theorem values (h : OnLine ρ) : ρ.Values := h.2.1
theorem sizes (h : OnLine ρ) : ρ.Sizes := h.2.2
theorem tuned (h : OnLine ρ) : Relation.Tuned ρ := Relation.rowsTuned_holds ρ h.values h.sizes
theorem apart (h : OnLine ρ) : Coin.Proof.Apart ρ := Coin.Proof.apart_of h.values h.sizes
theorem small (h : OnLine ρ) : 2 ≤ ρ.f ∧ 2 * ρ.f + 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.T ≤ 17 ∧ ρ.f + 1 ≤ ρ.active ∧ ρ.active ≤ ρ.T ∧ ρ.N ≤ 25 :=
  h.elim fun b m _ => (by decide : ∀ r ∈ rows,
    2 ≤ r.f ∧ 2 * r.f + 1 ≤ r.T ∧ r.T ≤ r.N ∧ r.T ≤ 17 ∧ r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ r.N ≤ 25) b m
/-- What Theorem C of proofs/pingo-coin.md reads. -/
theorem chain (h : OnLine ρ) : ρ.nE ≤ 21 ∧ ρ.far / 256 < 32 ∧ 256 * (ρ.far / 256) = ρ.far := by
  have := h.sizes.chain; have := h.sizes.far; have := h.values.far
  omega
end Pingo.Lasting.OnLine

import Sylvanite.Proof.Math.Passwords.HardenDefs
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Passwords.BridgeCostRun
/-!
Lemmas for going from computed envelope cells to private ones: `Comp.Tk`, which says that the result and the
record of the queries satisfy a property on every path, and what equal cell inputs `ins₁` or `ins₂` have in
common.
-/
open ENNReal
namespace Sylvanite

/-- On every path, the result and the record of the queries satisfy `Φ`. -/
def Comp.Tk {Q σ α : Type} {R : Q → Type} (note : Q → σ → σ) (Φ : α → σ → Prop) : Comp Q R α → σ → Prop
  | .pure a, s => Φ a s
  | .query q k, s => ∀ r, Tk note Φ (k r) (note q s)
  | .sample p k, s => ∀ b ∈ p.support, Tk note Φ (k b) s

namespace Comp.Tk
variable {Q Q' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {note : Q → σ → σ} {Φ Ψ : α → σ → Prop}
  {c : Comp Q R α} {s : σ}

theorem mono (h : Tk note Φ c s) (e : ∀ a s, Φ a s → Ψ a s) : Tk note Ψ c s := by
  induction c generalizing s with
  | pure a => exact e _ _ h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem bind {T : β → σ → Prop} {f : α → Comp Q R β} (h : Tk note Φ c s) (hf : ∀ a s, Φ a s → Tk note T (f a) s) :
    Tk note T (c >>= f) s := by
  induction c generalizing s with
  | pure a => exact hf _ _ h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem map {T : β → σ → Prop} {f : α → β} (h : Tk note Φ c s) (hf : ∀ a s, Φ a s → T (f a) s) :
    Tk note T (f <$> c) s := h.bind hf

theorem sim {h : ∀ q, τ → Comp Q R (R' q × τ)} {P : α → Prop} (I : τ → σ → Prop)
    (hI : ∀ q t s, I t s → Tk note (fun o s => I o.2 s) (h q t) s) {c : Comp Q' R' α} (hc : c.All P) {t s}
    (h0 : I t s) : Tk note (fun o s => P o.1 ∧ I o.2 s) (c.sim h t) s := by
  induction hc generalizing t s with
  | pure a ha => exact ⟨ha, h0⟩
  | query q k _ ih => exact (hI q t s h0).bind fun o s e => ih o.1 e
  | sample p k _ ih => exact fun b hb => ih b hb h0

theorem all {h : ∀ q, τ → Comp Q' R' (R q × τ)} (ρ : σ → τ → Prop)
    (hρ : ∀ q s t, ρ s t → (h q t).All fun o => ρ (note q s) o.2) (hc : Tk note Φ c s) {t} (h0 : ρ s t) :
    (c.sim h t).All fun o => ∃ s, Φ o.1 s ∧ ρ s o.2 := by
  induction c generalizing s t with
  | pure a => exact .pure _ ⟨s, hc, h0⟩
  | query q k ih => exact (hρ q s t h0).bind fun o e => ih o.1 (hc _) e
  | sample p k ih => exact .sample p _ fun b hb => ih b (hc b hb) h0
end Comp.Tk

namespace Pw.Harden
open Final Final.Uc Final.Model Sylvanite.Comp Privacy
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {β : Type} {L : Loss}

/-- The names of the cells called so far, and the points that were open. -/
abbrev Rec := List (U₂ × (ℕ × Nm)) × (Point → Prop)

def pt (j : Triple) : Point := (.own j.1, j.2)

omit [Fintype O] [Nonempty O] in
theorem ins₁_inj (r y r' y') (h : ins₁ ob hard r y = ins₁ ob hard r' y') : r = r' ∧ ob y = ob y' := by
  obtain ⟨⟨k, t, ⟨c, hc⟩, s⟩, x⟩ := r
  obtain ⟨⟨k', t', ⟨c', hc'⟩, s'⟩, x'⟩ := r'
  have := frame_same.1 (List.append_cancel_left h)
  simp only [List.cons.injEq] at this
  obtain ⟨rfl, rfl, e, rfl, rfl, e', -⟩ := this
  cases Stretch.bytes_inj hc hc' e
  exact ⟨rfl, e'⟩

theorem ins₂_inj (z b z' b') (h : ins₂ z b = ins₂ z' b') : z = z' ∧ first num(digestBytes) b = first num(digestBytes) b' := by
  obtain ⟨_ | _, f⟩ := z <;> obtain ⟨_ | _, f'⟩ := z' <;> have h := List.append_cancel_left h
  · have := frame_same.1 h; simp only [List.cons.injEq] at this; exact ⟨by rw [this.2], this.1⟩
  · exact absurd h (frame_ne (l := "envelope pad") (l' := "envelope tag") (by decide) _ _)
  · exact absurd h (frame_ne (l := "envelope tag") (l' := "envelope pad") (by decide) _ _)
  · have := frame_same.1 h; simp only [List.cons.injEq] at this; exact ⟨by rw [this.2], this.1⟩

end Pw.Harden
end Sylvanite

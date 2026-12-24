import Sylvanite.Spec.Loop
import Sylvanite.Proof.Math.Oracle.Basic
/-! The laws of `Comp.loop`. -/
namespace Sylvanite.Comp
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem gives_bind {c : Comp Q R α} {k : α → Comp Q R β} {b} :
    (c >>= k).Gives b ↔ ∃ a, c.Gives a ∧ (k a).Gives b := by
  induction c with
  | pure a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => (show a = _ from e) ▸ h⟩
  | query q f ih => exact (exists_congr ih).trans ⟨fun ⟨r, a, h⟩ => ⟨a, ⟨r, h.1⟩, h.2⟩, fun ⟨a, ⟨r, h⟩, g⟩ => ⟨r, a, h, g⟩⟩
  | sample p f ih => exact (exists_congr ih).trans ⟨fun ⟨r, a, h⟩ => ⟨a, ⟨r, h.1⟩, h.2⟩, fun ⟨a, ⟨r, h⟩, g⟩ => ⟨r, a, h, g⟩⟩

theorem gives_map {c : Comp Q R α} {f : α → β} {b} : (f <$> c).Gives b ↔ ∃ a, c.Gives a ∧ f a = b := gives_bind

theorem bind_congr_gives {c : Comp Q R α} {k k' : α → Comp Q R β} (h : ∀ a, c.Gives a → k a = k' a) :
    c >>= k = c >>= k' := by
  induction c with
  | pure a => exact h a rfl
  | query q f ih => exact congrArg (query q) (funext fun r => ih r fun a g => h a ⟨r, g⟩)
  | sample p f ih => exact congrArg (sample p) (funext fun r => ih r fun a g => h a ⟨r, g⟩)

/-- If every query has an answer, every program has a result. -/
theorem exists_gives (h : ∀ q, Nonempty (R q)) (c : Comp Q R α) : ∃ a, c.Gives a := by
  induction c with
  | pure a => exact ⟨a, rfl⟩
  | query q f ih => obtain ⟨r⟩ := h q; exact (ih r).imp fun _ g => ⟨r, g⟩
  | sample p f ih => obtain ⟨b, -⟩ := p.support_nonempty; exact (ih b).imp fun _ g => ⟨b, g⟩

/-- What follows a round. -/
def proceed (k : σ → Comp Q R (Option α)) : Option (σ ⊕ α) → Comp Q R (Option α)
  | some (.inl t) => k t
  | some (.inr a) => .pure (some a)
  | none => .pure none

variable {round : σ → Comp Q R (Option (σ ⊕ α))}

/-- Every path from `s` ends. -/
abbrev Halts (round : σ → Comp Q R (Option (σ ⊕ α))) := Acc fun t s => (round s).Gives (some (.inl t))

theorem loop_eq {s} (h : Halts round s) : loop round s = round s >>= proceed (loop round) := by
  obtain ⟨s, h⟩ := h
  rw [loop, dif_pos (.intro s h)]
  refine bind_congr_gives ?_
  rintro (_ | t | a) g
  · rfl
  · exact (dif_pos g).trans (by rw [proceed, loop, dif_pos (h t g)])
  · rfl

end Sylvanite.Comp

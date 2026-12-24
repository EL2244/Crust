import NunatakCores.Plain.Proof.Base
/-! # The hybrid games and the steps between them -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} (ω : Widths)

/-- Attempts before `k` read copies, attempt `k` is entered by `X`, and later ones are true. -/
def mix (A : Mat) (k : ℕ) (X : Entry p) : ℕ → Entry p := fun j => if j < k then copyEntry ω A else if j = k then X else trueEntry ω A
/-- An entry that draws its items afresh and sets the originals to them. -/
def redrawEntry (A : Mat) : Entry p := fun σ a π V => (fun x => (x.term A 0, V.plant a π x)) <$> (σ.fresh >>= onItems ω)
/-- An entry whose difference is apart from its items, which are drawn afresh. -/
def blindEntry (copies : Bool) : Entry p := fun σ a π V => do
  let own ← unif (Vec 6 Fq)
  let x ← σ.fresh >>= onItems ω
  pure (own, if copies then V.copy a x else V.plant a π x)
/-- A test that is asked on `E_k` alone. -/
def onLost {α : Type} (k : ℕ) (F : α × Seen p → ℝ≥0∞) (r : α × Seen p) : ℝ≥0∞ := F r * ind (r.2.Lost k)

/-- The items of attempt `k` are unread when it starts, so they may be drawn again. -/
def StepRedraw : Prop := ∀ (p : Profile) (ω : Widths) (Q k : ℕ) (g : Bytes → Out) (key : Key) (α : Type) (D : Asker p α)
  (F : α × Seen p → ℝ≥0∞), (∀ r, F r ≤ 1) → value ω Q (answer ω g key (mix ω key.1.2 k (trueEntry ω key.1.2))) {} D F =
    value ω Q (answer ω g key (mix ω key.1.2 k (redrawEntry ω key.1.2))) {} D F
/-- Lemma 4 along a run. -/
def StepBlind : Prop := ∀ (p : Profile) (ω : Widths) (Q k : ℕ) (g : Bytes → Out) (key : Key) (α : Type) (D : Asker p α)
  (F : α × Seen p → ℝ≥0∞), (∀ r, F r ≤ 1) → value ω Q (answer ω g key (mix ω key.1.2 k (blindEntry ω false))) {} D (onLost k F) =
    value ω Q (answer ω g key (mix ω key.1.2 k (blindEntry ω true))) {} D (onLost k F)
/-- The game in which all attempts read copies. -/
def detached (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p) : (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  play ω H expandA Q A (a, s) (fun _ => copyEntry ω a.2) fun _ => True
def DetachPhase : Prop := ∀ (p : Profile) (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p),
  let W := World.plain H expandA
  W.Pr (game ω H expandA Q A) ≤ W.Pr (detached ω H expandA Q A) +
    ∑ k ∈ range Q, (W.mlwe ω.mask (detach ω H expandA Q A false k) - W.mlwe ω.mask (detach ω H expandA Q A true k))
/-- All draws of an attempt wait until it is settled or spoiled. -/
def StepLate : Prop := ∀ (p : Profile) (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p),
  let W := World.plain H expandA
  W.Pr (detached ω H expandA Q A) ≤ W.Pr ((prep p ω).game H expandA (wrap ω H expandA Q A))
/-- The forger of the shared lemma starts at most `Q` attempts. -/
def StepStarts : Prop := ∀ (p : Profile) (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p),
  (prep p ω).Starts H expandA (wrap ω H expandA Q A) Q

theorem unforgeable_of (hm : Meets) (h₁ : DetachPhase) (h₂ : StepLate) (h₃ : StepStarts) : Unforgeable := by
  intro p ω H expandA Q L A ok hL
  obtain ⟨m₁, m₂, m₃, m₄⟩ := hm p ω ok
  have a := h₁ p ω H expandA Q A
  have b := h₂ p ω H expandA Q A
  have c := Wrapped.claim (prep p ω) m₁ m₂ m₃ m₄ H expandA Q L _ (h₃ p ω H expandA Q A) hL
  dsimp only at a b c
  simp only [bound, sum_add_distrib]
  exact a.trans (by linarith)
theorem asks_of (h₃ : StepStarts) : Asks := fun p ω H expandA Q L A =>
  Wrapped.asks' (prep p ω) H expandA Q L _ (h₃ p ω H expandA Q A)
end NunatakCores.Plain

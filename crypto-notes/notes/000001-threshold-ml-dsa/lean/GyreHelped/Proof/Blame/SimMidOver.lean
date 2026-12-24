import GyreHelped.Proof.Blame.SimMidStep
/-! # Public blame, simulation: the reduction over the wrapped game as one engine

The reduction's parties call the wrapped game only through their engine. Served by the wrapped game's parties, they are the
same parties with one engine that keeps both states (`mEngine`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Over
variable {Q₀ Q Q' σ ω : Type} {R₀ : Q₀ → Type} {R : Q → Type} {R' : Q' → Type}
  (h : (x : Q) → ω → Prog Q' R' (R x × ω)) (E : Engine Q R N r σ)
  (L : Finset (Fin N) → (Fin N → SignerBatch N r) → CoordBatch N r → Prog Q' R' (BatchPub N r))

/-- An engine whose calls a host serves, with the host's state beside its own. -/
def Engine.over : Engine Q' R' N r (σ × ω) where
  load := L
  prepare id B d sg co z := (fun v => (v.1.1, v.1.2, v.2)) <$> (E.prepare id B d sg co z.1).serve h z.2
  send id B t j row msg c z := (fun v => (v.1.1, v.1.2, v.2)) <$> (E.send id B t j row msg c z.1).serve h z.2
  accepts id row M z := E.accepts id row M z.1

theorem over_load (S sg co) : (E.over h L).load S sg co = L S sg co := rfl
theorem over_prepare (id B d sg co z) : (E.over h L).prepare id B d sg co z =
    (fun v => (v.1.1, v.1.2, v.2)) <$> (E.prepare id B d sg co z.1).serve h z.2 := rfl
theorem over_send (id B t j row msg c z) : (E.over h L).send id B t j row msg c z =
    (fun v => (v.1.1, v.1.2, v.2)) <$> (E.send id B t j row msg c z.1).serve h z.2 := rfl
theorem over_accepts (id row M z) : (E.over h L).accepts id row M z ↔ E.accepts id row M z.1 := ⟨fun h => h, fun h => h⟩

/-- **The parties served by a host are the parties on the served engine.** -/
theorem parties_over (up₀ : (y : Q₀) → Prog Q R (R₀ y)) (up : (y : Q₀) → Prog Q' R' (R₀ y))
    (hup : ∀ y w, (up₀ y).serve h w = (·, w) <$> up y)
    (hL : ∀ S sg co w, (E.load S sg co).serve h w = (·, w) <$> L S sg co) (Γ : Setting N) (x : Q₀ ⊕ Ask N r)
    (st : State N r) (k : σ) (w : ω) :
    (fun v => (v.1.1, v.1.2.1, v.1.2.2, v.2)) <$> (parties up₀ Γ E x (st, k)).serve h w =
      parties up Γ (E.over h L) x (st, k, w) := by
  rcases x with y | x
  · simp only [parties, serve_map, hup, Functor.map_map]
  cases x <;> simp only [parties, over_load, over_prepare, over_send, over_accepts] <;> (repeat' split) <;>
    first
    | rfl
    | simp only [serve_seq, serve_sample, serve_pure, hL, bind_map_left, map_bind, map_pure]
end Over

end GyreHelped.Blame

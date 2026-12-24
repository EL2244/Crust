import MoulinUnaided.Carries.Statement.Party
import MoulinUnaided.Proof.EngineWitness.EnterMove
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G)
  (coins : U.σ → Tossed G → U.σ) (ρ : Rules G) (s : Crs G)

def CanC (p : Relay F α) (st : World G × Tossed G) (a : α) (st' : World G × Tossed G) : Prop :=
  ∀ z, (base z).length < G.R → ((a, st'.1), coins z (st'.2 ++ base z)) ∈
    (mid H U (p.serve (answerC ρ s (realC ρ s)) st.1) (coins z (st.2 ++ base z))).support
variable {H U base coins ρ s} {w w' : World G}
theorem can_pureC (a : α) (st) : CanC H U base coins ρ s (pure a) st a st := fun _ _ => mid_pure _
theorem CanC.bind {p : Relay F α} {f : α → Relay F β} {st a st' b st''} (h : CanC H U base coins ρ s p st a st')
    (h' : CanC H U base coins ρ s (f a) st' b st'') : CanC H U base coins ρ s (p >>= f) st b st'' := fun z hz => by
  rw [serve_bind]
  exact mid_bind (h z hz) (h' z hz)
theorem can_callC {x : Move F} {y l l'}
    (h : ∀ z, (base z).length < G.R → ((y, w'), coins z (l' ++ base z)) ∈
      (mid H U (answerC ρ s (realC ρ s) x w) (coins z (l ++ base z))).support) :
    CanC H U base coins ρ s (Coin.call x) (w, l) y (w', l') := fun z hz => mid_bind (h z hz) (mid_pure _)

theorem mid_settleC {c a} {p : Steps G (Kept G)} {r} (h : Hops p.run r) (hr : r ≠ .inl none) : ∃ y : Seen G,
    y.elim {} (·.1) = (sentOf r).body ∧ ∀ z, ((y, { w with runs := w.runs.set c (landed a r), tags := tagged a r ++ w.tags }), z) ∈
      (mid H U (w.settle (realC ρ s) c a p) z).support := by
  have ha (z) : (r, z) ∈ (mid H U (advance (decide a.Leads && (realC (F := F) ρ s).exact c) p.run) z).support := by
    rw [show (realC (F := F) ρ s).exact c = false from rfl, Bool.and_false]; exact h.advance
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨some ({}, 0), rfl, fun z => mid_bind (ha z) ?_⟩
    dsimp only
    rw [if_neg (show ¬ (realC (F := F) ρ s).stops a kept from id)]
    exact mid_pure _
  · exact ⟨_, rfl, fun z => mid_bind (ha z) (mid_pure _)⟩

end MoulinUnaided.Engine.Witness.Enter

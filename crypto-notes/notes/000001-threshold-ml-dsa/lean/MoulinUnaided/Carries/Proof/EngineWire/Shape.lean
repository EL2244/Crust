import MoulinUnaided.Carries.Proof.EngineWire.Core
import MoulinUnaided.Proof.EngineWire.Shape
/-! # The parties' code has the order of echoes, and it reads only its own parts of a reply -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {β γ : Type} {new : Prop} {Q : Stage → γ → γ → Prop} {σ : Stage} {D : Scene G} {j : Party G}

theorem twins_partyC (x) (hL : ∀ cells g, (D.L.run cells g).Lists D.t.to.isSome) :
    Twins True (j ∈ D.t.new) (Ends (j ∈ D.t.new)) ⟨0, 0, none, D.t.to.isSome⟩ (D.partyC j x) (D.partyC j x) := by
  refine Twins.bind (Q := fun σ F F' => σ.Late ∧ Keeps (j ∈ D.t.new) F.kept F'.kept ∧ { F with kept := F'.kept } = F') ?_
    fun σ F F' h => .quiet (.secrets ..) fun y => twins_back h.2.2 h.2.1 h.1
  unfold Scene.frontC
  refine twins_exchange ⟨⟨nofun, nofun⟩, nofun, nofun, nofun⟩ (by simp [Opens]) fun r r' V h1 => ?_
  dsimp only
  rw [← h1.2.1]
  refine .quiet (.family fun _ => .family fun _ => .elt (.drawn _)) fun ga => ?_
  refine twins_tossed (m := ⟨_, some .one, _, none⟩) ⟨by simp [Stage.next], by simp [Stage.next, Echo.rank], by simp [Stage.next]⟩
    fun r2 r2' V2 h2 => .guard ?_
  rw [← h2.2.2.2.2 ⟨trivial, by simp [Opens]⟩]
  refine .quiet .unif fun u => .quiet (.family fun _ => .elt (.drawn _)) fun pm => ?_
  refine Twins.bind (Q := fun σ a b => σ.Inner ∧ (∃ e, Hears True (j ∈ D.t.new) e a.1 b.1) ∧ a.2 = b.2 ∧ a.2.t = D.t ∧ a.2.L = D.L)
    (.guard (twins_exchange ?_ ?_ fun r3 r3' V3 h3 => ?_)) ?_
  · dsimp only; split_ifs with c <;> simp [Stage.Ok, Stage.next, Echo.rank, c]
  · dsimp only; split_ifs <;> simp [Opens]
  · dsimp only
    rw [← h3.1]
    refine .guard (.pure ⟨?_, ⟨_, h3⟩, rfl, rfl, rfl⟩)
    split_ifs <;> simp [Stage.Inner, Stage.next, Echo.rank]
  rintro σ ⟨r3, D3⟩ ⟨r3', _⟩ ⟨hσ, ⟨e, h3⟩, rfl, ht, hl⟩
  dsimp only at ht hl h3 ⊢
  have hb (ps) : D3.keeps j ps r3' = D3.keeps j ps r3 := by
    funext y; rw [Scene.keeps, Scene.keeps, Scene.carried, Scene.carried, h3.2.1]
  rw [hb, ← h3.1]
  have := fun v => twins_middle (v := v) (D := D3) (j := j) (lo := x.loose)
    (y := r2.given) (y' := r2'.given) (by rw [ht]; exact h3) (by rw [ht]; exact h2.2.2.2.1) (by rw [hl, ht]; exact hL) hσ
  rw [ht] at this
  refine (this _).bind ?_
  rintro σ ⟨k, D4⟩ ⟨k', _⟩ ⟨a, b, rfl⟩
  exact .pure ⟨a, b, rfl⟩
theorem shapesC : ShapesC := fun _ _ _ t _ hρ ht =>
  ⟨fun x => Twin.shape (twins_partyC x (hρ t ht).lists), fun c => Twin.shape (twins_newcomer c)⟩
theorem neversC : NeversC := fun _ _ _ t _ x hρ ht e =>
  Twin.never (twins_partyC x (hρ t ht).lists) (by simp [scene, e])
end MoulinUnaided.EngineWire

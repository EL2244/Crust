import Block.Active.Proof.Game.Plan
import Block.Active.Proof.Apart.Split
import Block.Proof.Wire
/-! # Two inputs of streams with one hashed form give a collision of the hash -/
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}

theorem clash {x x' : Plain T} (ne : x ≠ x') (e : flat T x = flat T x') :
    ∃ y : _ × _, Hashes T y.1 x ∧ Hashes T y.2 x' ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 := by
  have early {x x'} (ne : x ≠ x') (e : T.engine.hashed x = T.engine.hashed x') : ∃ y : _ × _, (∃ z, y.1 = .inl z ∧ T.engine.Hashes z x) ∧
      (∃ z, y.2 = .inl z ∧ T.engine.Hashes z x') ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 := by
    obtain ⟨y, y', m, m', ne, e⟩ := EngineWire.clash _ ne e
    exact ⟨(.inl y, .inl y'), ⟨_, rfl, m⟩, ⟨_, rfl, m'⟩, fun c => ne (Sum.inl.inj c), e⟩
  rcases x with (x | ⟨i, j, d⟩) | ⟨l, i, j, v⟩ <;> rcases x' with (x' | ⟨i', j', d'⟩) | ⟨l', i', j', v'⟩ <;>
    simp only [flat, EngineWire.Suite.flat, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · exact early (fun c => ne (by rw [c])) e
  · obtain ⟨rfl, rfl, e⟩ := e
    exact early (x := .inl (.one, i, j, d, [])) (x' := .inl (.one, i, j, d', [])) (fun c => ne (by cases c; rfl))
      (by simp only [EngineWire.Suite.hashed, e])
  · simp only [Suite.hashed, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    have p := parting_clash T.later.hash _ _ _ _ (fun q => ne (by rw [Block.Wire.readView_injective (a₁ := v) (a₂ := v') q])) e
    obtain ⟨⟨k, hk, e1⟩, k', hk', e2⟩ := EngineWire.parting_mem T.later.hash (readView v).1 (readView v').1 (readView v).2 (readView v').2
    exact ⟨(.inr _, .inr _), ⟨k, hk, congrArg _ e1⟩, ⟨k', hk', congrArg _ e2⟩, fun c => p.1 (Sum.inr.inj c), T.bytes.injective p.2⟩
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ))
theorem clash_le : collision (.random IdealSigner.Oracle.law) (fun x => pure (flat T x)) (MoulinUnaided.Crossed.toClash (flat T)
    (MoulinUnaided.Crossed.apart (MoulinUnaided.Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))) ≤ collisions party F₀ A := by
  rw [collisions, OneKey.collision_eq, OneKey.collision_eq, toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
end MoulinBlock.Active

import Graupel.Keygen.Links.Statement.Made
import Graupel.Keygen.Links.Proof.Keys
import MoulinUnaided.Proof.EngineWire.RealHash
/-! # Two inputs of streams with one hashed form give a collision of the hash -/
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Function Common Common.Channels Whole MoulinUnaided
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)}

theorem early_injective {G : Moulin.Engine.Setup} : Injective (Joint.early (G := G)) :=
  Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨injective_id, injective_id.prodMap Sum.inl_injective⟩, injective_id⟩
theorem later_injective : Injective J.later := Sum.inl_injective.comp
  (Sum.map_injective.2 ⟨injective_id, J.bytes.symm.injective.prodMap injective_id⟩)
theorem clash {x x' : J.Plain} (ne : x ≠ x') (e : J.flat x = J.flat x') :
    ∃ y : _ × _, Hashes J y.1 x ∧ Hashes J y.2 x' ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 := by
  have early {x x'} (ne : x ≠ x') (e : J.engine.hashed x = J.engine.hashed x') : ∃ y : _ × _,
      (∃ z, y.1 = Joint.early z ∧ J.engine.Hashes z x) ∧ (∃ z, y.2 = Joint.early z ∧ J.engine.Hashes z x') ∧ y.1 ≠ y.2 ∧
      J.hash y.1 = J.hash y.2 := by
    obtain ⟨y, y', m, m', ne, e⟩ := EngineWire.clash _ ne e
    exact ⟨(_, _), ⟨_, rfl, m⟩, ⟨_, rfl, m'⟩, fun c => ne (early_injective c), e⟩
  rcases x with (x | ⟨i, j, d⟩) | x <;> rcases x' with (x' | ⟨i', j', d'⟩) | x' <;>
    simp only [Joint.flat, EngineWire.Suite.flat, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · exact early (fun c => ne (by rw [c])) e
  · obtain ⟨rfl, rfl, e⟩ := e
    exact early (x := .inl (.one, i, j, d, [])) (x' := .inl (.one, i, j, d', [])) (fun c => ne (by cases c; rfl))
      (by simp only [EngineWire.Suite.hashed, e])
  · have ex : ∃ h h', Reads h (.inl (default, x)) ∧ Reads h' (.inl (default, x')) ∧ J.late.digest h = J.late.digest h' ∧ h ≠ h' :=
      by_contra fun no => ne <| by
        cases Tables.hashedAt_eq (Λ := J.late) (x := .inl (default, x)) (x' := .inl (default, x'))
          (congrArg (fun y => Sum.inl (default, y)) e) fun h h' a b c => by_contra fun n => no ⟨h, h', a, b, c, n⟩
        rfl
    obtain ⟨h, h', a, b, c, n⟩ := ex
    have p := parting_clash J.late.hash h.1 h'.1 h.2 h'.2 n c
    obtain ⟨⟨k, hk, e1⟩, k', hk', e2⟩ := EngineWire.parting_mem J.late.hash h.1 h'.1 h.2 h'.2
    exact ⟨(_, _), ⟨h, a, k, hk, congrArg J.later e1⟩, ⟨h', b, k', hk', congrArg J.later e2⟩, fun c => p.1 (later_injective c), J.bytes.injective p.2⟩
theorem collision_eq {O A B : Type} {RO : O → Type} (E : Env O RO) (h : A → B) (p : Prog O RO (A × A)) :
    Common.collision E (fun x => pure (h x)) p = E.Pr ((fun x => x.1 ≠ x.2 ∧ h x.1 = h x.2) <$> p) := rfl
theorem clash_le (p) : Common.collision (.random Outer.dist) (fun x => pure (J.flat x))
    (Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))) ≤ collisions p := by
  rw [collisions, collision_eq, collision_eq, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
end Graupel.Keygen.Links.Join

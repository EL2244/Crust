import Refine.MoulinBlock.Proof.ShorterEngineShadow
import Refine.MoulinUnaided.Witness.Runnable
/-! # A run of the steps of key sessions on a scene of the model with blocks -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function Common _root_.Moulin _root_.MoulinBlock.Engine
variable {G : Setup}

theorem fieldUp_inj : Injective (fieldUp (G := G)) := fun a b e => by
  cases a <;> cases b <;> simp only [fieldUp, reduceCtorEq, Field.line.injEq, Field.ct.injEq, Field.ka.injEq, Field.kb.injEq,
    Field.cm.injEq, Field.x.injEq, Field.tau.injEq, Field.z.injEq, upCt_inj.eq_iff, upPair_inj.eq_iff] at e <;> simp_all
theorem got_onto : Surjective (gotDown (G := G)) := fun ⟨⟨ring, pr, cells, vals, y⟩, held, given, coin, g, rest⟩ => by
  obtain ⟨_, rfl⟩ := fieldUp_inj.surjective_comp_right (γ := O) ring
  obtain ⟨_, rfl⟩ := upPair_inj.surjective_comp_right (γ := Cell → Fp) cells
  obtain ⟨_, rfl⟩ := upPair_inj.surjective_comp_right (γ := Cell → Fp) held
  obtain ⟨_, rfl⟩ := coins_onto coin
  exact ⟨⟨⟨_, pr, _, vals, y⟩, _, given, _, g, rest⟩, rfl⟩
theorem draws_onto : Surjective (drawsDown (G := G)) := fun ⟨w, e, nz, e0, e1, ym, cu, gm, lo⟩ => by
  obtain ⟨_, rfl⟩ := upCt_inj.surjective_comp_right (γ := O) nz
  exact ⟨⟨w, e, _, e0, e1, ym, cu, gm, lo⟩, rfl⟩
open _root_.Refine.MoulinUnaided.Engine (one' void quiet me) in
theorem runnable : Runnable := by
  obtain ⟨f, l, a, t, r', weigh, s₃, s₅, b, shares, ran, between⟩ := MoulinUnaided.Engine.ran_void
  choose up hup using got_onto (G := one')
  obtain ⟨x, hx⟩ := draws_onto (MoulinUnaided.Engine.drawnOf quiet (MoulinUnaided.Wire.Stream.first (f 1) 64) me 0)
  let D : Scene one' := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨.batch Finset.univ 0 0 0⟩,
    ⟨false, 0, [], fun _ => (0, 0), fun _ _ => False, fun _ _ _ => .done (some ⟨[], []⟩)⟩, 0, 0, 0, 0⟩
  refine ⟨one', fun _ _ => True, quiet, me, D, (void 0 0).L, x, fun n => up (r' n), f, l, a, t, weigh, s₃, s₅, b, shares, ?_⟩
  dsimp only
  rw [show (fun n => gotDown (up (r' n))) = r' from funext fun n => hup _, show sceneDown D (void 0 0).L = void 0 0 from rfl]
  refine ⟨⟨⟨⟨rfl, ⟨rfl, Nat.zero_le _⟩, ⟨rfl, Nat.zero_le _⟩, rfl, fun _ _ => ⟨False.elim, fun ⟨_, _, h⟩ => h⟩⟩, fun _ _ _ => .some trivial⟩,
    fun _ _ => trivial⟩, hx, ran, fun σ => ?_⟩
  obtain ⟨u, kept, h⟩ := between σ
  exact ⟨u, kept, u.map fun y => up y.2, h, by rw [List.map_map]; exact List.map_congr_left fun y _ => hup _⟩
end Refine.MoulinBlock.Shorter

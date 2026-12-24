import Graupel.Adaptive.Quantum.Proof.CountAll
import Graupel.Adaptive.Quantum.Witness.Programs
/-! # Adaptive corruption with calls in superposition: the layers and the codes of their oracles -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Common Graupel.Falls Graupel.KeySeed Graupel.Proof
theorem needed : Needed := fun E F n N => ⟨draws n N, sends n, (Falls.Steady.profiles E F n N).2⟩
theorem small_input : KeySeed.Small PrfInput.Ans :=
  let ⟨n, h⟩ := small_prf.card
  .of_card n fun x _ => h (0, x) rfl
theorem small_query : KeySeed.Small Query.Ans :=
  let ⟨n, h⟩ := small_input.card
  small_oracle.two (.of_card n fun x _ => h x.2 rfl)
theorem small_place : KeySeed.Small Sums.Place.Ans :=
  let ⟨n, h⟩ := small_input.card
  .of_card n fun z _ => h (.coins z.j z.string z.u z.x) rfl
theorem small_cell : KeySeed.Small Wide.Cell.Ans :=
  let ⟨n, h⟩ := small_input.card
  let ⟨m, h'⟩ := (KeySeed.Small.among (V := fun z : Fin 4 => ![Digest, Digest × Rounded, Opener, Up.Pads] z) [Digest, Digest × Rounded, Opener, Up.Pads]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance) fun z => by fin_cases z <;> simp).card
  .of_card (max n m) fun
    | .prf _ x, _ => (h x rfl).imp_right le_max_of_le_left
    | .seal (.inl _), _ | .coin _, _ => (h' 0 rfl).imp_right le_max_of_le_right
    | .seal (.inr _), _ => (h' 1 rfl).imp_right le_max_of_le_right
    | .gate _, _ => (h' 2 rfl).imp_right le_max_of_le_right
    | .pad _, _ => (h' 3 rfl).imp_right le_max_of_le_right
set_option exponentiation.threshold 500 in
theorem coded : Coded := fun E F T N rel => by
  have central : KeySeed.Small (Solver.central F T N).V := (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
  have tableless : KeySeed.Small (Solver.tableless F T N).V := central.comp small_fixed
  have fresh : KeySeed.Small (Solver.freshBlocks F T N).V := tableless.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  have last : KeySeed.Small (Signer.toForger rel).V := by cases rel <;> exact small_inner
  have f : KeySeed.Small (Solver.forger F T N rel).V := (fresh.comp small_nothing).comp last
  have g : KeySeed.Small (Solver.generator F T N rel).V := tableless.comp (small_inner.two small_label)
  exact ⟨Coded.none.two small_query, Coded.none.two (central.comp top), Coded.none.two (central.comp top), Coded.none.two g,
    fun _ => Coded.none.two ((fresh.comp small_nothing).comp small_inner), Coded.two (KeySeed.Small.const Out) f,
    Coded.two (KeySeed.Small.const Out) (f.comp small_nothing), Coded.two (KeySeed.Small.const Out) (f.comp small_nothing),
    fun _ => Coded.none.two (g.comp small_nothing)⟩
end Graupel.Adaptive.Steady

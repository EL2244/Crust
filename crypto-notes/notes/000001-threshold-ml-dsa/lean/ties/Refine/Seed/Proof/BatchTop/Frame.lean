import Refine.Seed.Statement.BatchTop
import Refine.Seed.Proof.Batch
import Refine.Seed.Proof.KeyForms

/-! # BatchTop: the game meets its premise -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof

open varve Classical Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Game)

set_option exponentiation.threshold 1000 in
theorem card_dig : Fintype.card Dig = 2 ^ 384 := by
  simp [Dig, Fintype.card_fun, Fintype.card_fin]

theorem card_f : Fintype.card F = 3329 := ZMod.card 3329

theorem width_big {st : setup.Setup} (h : SetupOk st) (hk : keys st ≠ 0) : 33 ≤ width st := by
  obtain ⟨h1, h2, h3, -⟩ := h
  unfold width columnsOf
  apply (Nat.le_div_iff_mul_le (by omega)).2
  omega

theorem frame_coded : FrameCoded := fun _ G =>
  ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩,
    fun ok H _ _ like hk => (@KeyForms.Proof.matrix_of (G.ext H) _ _ _ (ok.2.2.2.2.2.2.1 H like).1 hk).trans (by
      unfold KeyForms.matrixOf; rw [like.2.2.2.2.2.2])⟩

theorem frame_ok {st : setup.Setup} {G : Given st} (ok : Ok G) : (frame G).Ok st.n.val (sets st) (1 / 3329 ^ 36) := by
  obtain ⟨s, c, h⟩ := Batch.Proof.plan_fits G.base st (ground G) 0 0 ok.2.1 _ _ _ (bareFrame G) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl ok.2.2.2.2.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.2.2.2.2
  have k := KeyForms.Proof.solves (frame_coded st G).1
  exact ⟨h.sizes, h.check, h.streamed, h.layout, h.slots, h.sound, h.finds, k.1, k.2, h.tail⟩

theorem card_le {α β : Type} {i : Fintype α} {j : Fintype β} (h : Nat.card α ≤ Nat.card β) :
    @Fintype.card α i ≤ @Fintype.card β j := by
  rwa [← @Nat.card_eq_fintype_card α i, ← @Nat.card_eq_fintype_card β j]

theorem dig_le {n : ℕ} (h : 33 ≤ n) : Nat.card Dig ≤ Nat.card (Fin n → F) := by
  rw [Nat.card_eq_fintype_card, card_dig, Nat.card_fun, Nat.card_eq_fintype_card, card_f, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact (by set_option exponentiation.threshold 1000 in norm_num : (2 : ℕ) ^ 384 ≤ 3329 ^ 33).trans
    (Nat.pow_le_pow_right (by norm_num) h)

open Finset in
/-- With 2N < |F|, and digests no longer than points and slices, the translation has its places and labels. -/
theorem code_exists {st : setup.Setup} (w : Frame st) (h0 : (0 : F) ∉ w.base.committee) (h1 : 2 * #w.base.committee < 3329)
    (h2 : 33 ≤ width st) : Nonempty (_root_.Seed.Phase.Real.Code w.toCore Dig) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (card_le (i := inferInstance) (j := inferInstance)
    (dig_le (n := 36) (by norm_num)))
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (card_le (i := inferInstance) (j := inferInstance) (dig_le h2))
  obtain ⟨φ, h4, h5⟩ : ∃ φ : F → F, (w.base.committee : Set F) ⊆ φ ⁻¹' ((insert 0 w.base.committee)ᶜ : Finset F) ∧
      Set.InjOn φ w.base.committee := (finite_toSet _).exists_injOn_of_encard_le (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, card_compl,
      card_insert_of_notMem h0, card_f]
    omega)
  refine ⟨⟨φ, fun j hj => ?_, h5, fun δ => (none, fun _ => some (0, a δ)),
    fun y => ((y.2 true).map fun p : _ × (Fin 36 → F) => Function.invFun a p.2).getD 0,
    fun δ => Function.leftInverse_invFun a.injective δ,
    b, Function.invFun b, Function.leftInverse_invFun b.injective⟩⟩
  have := h4 hj
  simp only [Set.mem_preimage, coe_compl, coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or] at this
  exact ⟨this.2, this.1⟩

theorem frame_fits : FrameFits := by
  intro st G ok
  have h := frame_ok ok
  refine ⟨h, code_exists (frame G) h.sizes.2.2.2.1 ?_ (width_big ok.2.1 ok.2.2.1)⟩
  have := h.sizes.2.1
  have := ok.2.1.2.1
  omega

end Refine.Seed.BatchTop.Proof

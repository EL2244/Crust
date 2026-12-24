import Refine.SeedEngine.Proof.Link.Factors
/-! # Whether all weights and factors are there -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {st : link.State}

theorem lengths_spec (nine : Usize) (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) (c : alloc.vec.Vec Usize) (good : Bool) (slot : Usize)
    (h9 : nine.val = 9) (hc : slot.val < c.val.length) (hg : good = true → slot.val < v.val.length ∧ (v.val[slot.val]!).val.length = 9) :
    link.State.complete_loop0_loop0 ⟨0#usize, nine⟩ v c good slot ⦃ r => (r = true ↔ good = true ∧
      ∀ t < 9, ((v.val[slot.val]!).val[t]!).val.length = (c.val[slot.val]!).val) ⦄ := by
  unfold link.State.complete_loop0_loop0
  refine index_loop _ (fun k (r : Bool) => (r = true ↔ good = true ∧
      ∀ t < k, ((v.val[slot.val]!).val[t]!).val.length = (c.val[slot.val]!).val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' o ht e g
    rw [h9] at ht
    simp only [link.State.complete_loop0_loop0.body, e, bind_tc_ok]
    split
    · rename_i a
      obtain ⟨g1, g2⟩ := g.1 a
      obtain ⟨b1, b2⟩ := hg g1
      step with cell_spec v slot b1 as ⟨v2, h2⟩
      step with cell_spec v2 t (by rw [h2]; omega) as ⟨v3, h3⟩
      step with cell_spec c slot hc as ⟨i1, h1⟩
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff, Nat.forall_lt_succ_right, ← h2, ← h3, ← h1, UScalar.eq_equiv, vec_len_val]
      exact ⟨fun z => ⟨g1, h2 ▸ h1 ▸ g2, z⟩, fun z => z.2.2⟩
    · rename_i a
      refine (spec_ok _).2 ⟨_, rfl, ⟨fun z => absurd z Bool.false_ne_true, fun z => absurd (g.2 ⟨z.1, fun u hu => z.2 u (by omega)⟩) a⟩⟩
  · intro it it' o e g
    simp only [link.State.complete_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h9 ▸ g⟩

/-- Vector j of given factors has its form. -/
def Formed (P : Plan) (st : link.State) (j : ℕ) : Prop := j < st.factors.val.length ∧ (st.factors.val[j]!).val.length = 9 ∧
  ∀ t < 9, ((st.factors.val[j]!).val[t]!).val.length = (P.factors.val[j]!).val
theorem formed_iff {j : ℕ} (hj : j < st.factors.val.length) : Formed P st j ↔
    ((nats3 st.factors)[j]!).length = 9 ∧ ∀ b ∈ (nats3 st.factors)[j]!, b.length = (P.factors.val[j]!).val := by
  rw [Formed, nats3_get _ hj, getElem!_pos st.factors.val j hj, List.length_map, and_iff_right hj]
  refine and_congr_right fun h9 => ⟨fun h b hb => ?_, fun h t ht => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
    rw [nats_length, ← h t (by omega), getElem!_pos _ t ht]
  · rw [getElem!_pos _ t (by omega), ← h _ (List.mem_map.2 ⟨_, List.getElem_mem (show t < _ by omega), rfl⟩), nats_length]

theorem complete_spec (hw : nats3 st.weights = y.weights) (hf : nats3 st.factors = y.factors) :
    link.State.complete st P ⦃ r => (r = true ↔ Complete P y) ⦄ := by
  unfold link.State.complete
  have key : ∀ good : Bool, (good = true ↔ P.factors.val.length ≤ st.factors.val.length ∧ st.weights.val.length = P.ties.val.length) →
      link.State.complete_loop0 ⟨0#usize, alloc.vec.Vec.len P.factors⟩ st.factors P.factors good ⦃ r => (r = true ↔ Complete P y) ⦄ :=
    fun good hg => by
    unfold link.State.complete_loop0
    refine index_loop _ (fun k (r : Bool) => (r = true ↔ good = true ∧ ∀ j < k, Formed P st j)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' o hj e g
      have hj : j.val < P.factors.val.length := by simpa using hj
      simp only [link.State.complete_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      have rest : ∀ b : Bool, (b = true ↔ j.val < st.factors.val.length ∧ (st.factors.val[j.val]!).val.length = 9) →
          (do let m ← Array.index_usize program.MODULI 0#usize
              let good1 ← link.State.complete_loop0_loop0 ⟨0#usize, m.sums⟩ st.factors P.factors (o && b) j
              ok (ControlFlow.cont (it', good1)) : Result (ControlFlow (Span × Bool) Bool))
            ⦃ r => ∃ s', r = .cont (it', s') ∧ (s' = true ↔ good = true ∧ ∀ i < j.val + 1, Formed P st i) ⦄ := fun b hb => by
        step with moduli_spec 0#usize (by simp) as ⟨m, _, _, m9, _, _⟩
        have m9 : m.sums.val = 9 := m9
        step with lengths_spec _ st.factors P.factors (o && b) j m9 hj (fun z => hb.1 (Bool.and_eq_true_iff.1 z).2) as ⟨r, hr⟩
        refine ⟨_, rfl, ?_⟩
        rw [hr, Bool.and_eq_true_iff, g, hb, Nat.forall_lt_succ_right (p := Formed P st)]
        exact ⟨fun z => ⟨z.1.1.1, z.1.1.2, z.1.2.1, z.1.2.2, z.2⟩, fun z => ⟨⟨⟨z.1, z.2.1⟩, z.2.2.1, z.2.2.2.1⟩, z.2.2.2.2⟩⟩
      split
      · rename_i c
        have c : j.val < st.factors.val.length := by simpa using c
        simp only [bind_assoc]
        step with cell_spec st.factors j c as ⟨v2, h2⟩
        step with moduli_spec 0#usize (by simp) as ⟨m, _, _, m9, _, _⟩
        have m9 : m.sums.val = 9 := m9
        exact rest _ (by rw [decide_eq_true_iff, UScalar.eq_equiv, vec_len_val, m9, h2, and_iff_right c])
      · rename_i c
        have c : ¬ j.val < st.factors.val.length := by simpa using c
        simp only [bind_tc_ok]
        exact rest _ (by simp [c])
    · intro it it' o e g
      simp only [link.State.complete_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [g, hg, vec_len_val, Complete, ← hw, ← hf]
      have l1 : (nats3 st.weights).length = st.weights.val.length := by simp [nats3]
      have l2 : (nats3 st.factors).length = st.factors.val.length := by simp [nats3]
      rw [l1, l2]
      exact ⟨fun z => ⟨z.1.2, z.1.1, fun j hj => (formed_iff (by omega)).1 (z.2 j hj)⟩,
        fun z => ⟨⟨z.2.1, z.1⟩, fun j hj => (formed_iff (by omega)).2 (z.2.2 j hj)⟩⟩
  dsimp only
  split
  · rename_i c
    have c : P.factors.val.length ≤ st.factors.val.length := by simpa using c
    simp only [bind_tc_ok]
    exact key _ (by rw [decide_eq_true_iff, UScalar.eq_equiv, vec_len_val, vec_len_val, and_iff_right c])
  · rename_i c
    have c : ¬ P.factors.val.length ≤ st.factors.val.length := by simpa using c
    simp only [bind_tc_ok]
    exact key _ (by simp [c])

end Refine.SeedEngine.Batch.Proof.Link

import Refine.GlazeProof.Proof.Abs
/-! # The pairs of rows that occur in products -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical

theorem place_of_spec (pairs : Slice (Usize × Usize)) (a b : Usize) : lppc.place_of pairs a b ⦃ i =>
    (∃ h : i.val < pairs.val.length, pairs.val[i.val] = (a, b)) ∨ (i.val = pairs.val.length ∧ (a, b) ∉ pairs.val) ⦄ := by
  unfold lppc.place_of lppc.place_of_loop
  apply loop.spec_decr_nat (fun i => pairs.val.length - i.val)
    (fun i => i.val ≤ pairs.val.length ∧ ∀ j (h : j < pairs.val.length), j < i.val → pairs.val[j] ≠ (a, b))
  · rintro i ⟨h1, h2⟩
    unfold lppc.place_of_loop.body
    have next : ∀ (hi : i.val < pairs.val.length) (k : Usize), k.val = i.val + 1 → pairs.val[i.val] ≠ (a, b) →
        (k.val ≤ pairs.val.length ∧ ∀ j (h : j < pairs.val.length), j < k.val → pairs.val[j] ≠ (a, b)) ∧
          pairs.val.length - k.val < pairs.val.length - i.val := fun hi k hk hne =>
      ⟨⟨by omega, fun j h hj => by
        rcases Nat.lt_or_ge j i.val with l | l
        · exact h2 j h l
        · obtain rfl : j = i.val := by omega
          exact hne⟩, by omega⟩
    dsimp only
    split
    · rename_i hi
      have hi : i.val < pairs.val.length := by scalar_tac
      step as ⟨x, y, e⟩
      split
      · rename_i c
        step as ⟨k, hk⟩
        exact and_assoc.1 (next hi k hk (by rw [← e]; simp at c ⊢; tauto))
      · rename_i c
        step as ⟨x', y', e'⟩
        split
        · rename_i c'
          step as ⟨k, hk⟩
          exact and_assoc.1 (next hi k hk (by rw [← e']; simp at c' ⊢; tauto))
        · rename_i c'
          simp only [spec_ok]
          refine .inl ⟨hi, ?_⟩
          simp at c c'
          exact Prod.ext (by rw [← e]; exact UScalar.eq_of_val_eq c) (by rw [← e']; exact UScalar.eq_of_val_eq c')
    · rename_i hi
      have hi : i.val = pairs.val.length := by scalar_tac
      simp only [spec_ok]
      refine .inr ⟨hi, fun m => ?_⟩
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exact h2 j hj (by omega) e
  · exact ⟨by simp, by simp⟩

abbrev Quad := Usize × Usize × Usize × field.Fp
theorem add_pairs_spec (pairs : alloc.vec.Vec (Usize × Usize)) (quad : Slice Quad) (P : Usize × Usize → Prop)
    (hp : ∀ p ∈ pairs.val, P p) (hq : ∀ t ∈ quad.val, P (t.1, t.2.1)) (hn : pairs.val.length + quad.val.length < 2 ^ 30) :
    lppc.add_pairs pairs quad ⦃ v => (∀ p ∈ v.val, P p) ∧ v.val.length ≤ pairs.val.length + quad.val.length ∧
      (∀ p ∈ pairs.val, p ∈ v.val) ∧ ∀ t ∈ quad.val, (t.1, t.2.1) ∈ v.val ⦄ := by
  unfold lppc.add_pairs lppc.add_pairs_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => (∀ p ∈ v.val, P p) ∧ v.val.length ≤ pairs.val.length + k ∧
    (∀ p ∈ pairs.val, p ∈ v.val) ∧ ∀ t ∈ quad.val.take k, (t.1, t.2.1) ∈ v.val) _ _ _ _ (by simp)
    ⟨hp, by simp, fun _ h => h, by simp⟩ ?_ ?_
  · rintro t it it' v ht e ⟨h1, h2, h3, h4⟩
    have ht : t.val < quad.val.length := by simpa using ht
    simp only [lppc.add_pairs_loop.body, e, bind_tc_ok]
    step as ⟨term, e1⟩
    obtain ⟨a, b, c0, x0⟩ := term
    have ea : quad.val[t.val].1 = a := by rw [← e1]
    have eb : quad.val[t.val].2.1 = b := by rw [← e1]
    have tk : ∀ w : List (Usize × Usize), (∀ p ∈ v.val, p ∈ w) → (a, b) ∈ w → ∀ u ∈ quad.val.take (t.val + 1), (u.1, u.2.1) ∈ w := by
      intro w hw hab u hu
      rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem ht] at hu
      rcases hu with hu | hu
      · exact hw _ (h4 u hu)
      · simp only [Option.toList_some, List.mem_singleton] at hu
        rw [hu, ea, eb]; exact hab
    step with place_of_spec _ a b as ⟨i, hi⟩
    simp only [deref_val] at hi
    split
    · step as ⟨v1, hv1⟩
      refine ⟨v1, rfl, fun p hp => ?_, by simp [hv1]; omega, fun p hp => by simp [hv1, h3 p hp],
        tk _ (fun p hp => by simp [hv1, hp]) (by simp [hv1])⟩
      rw [hv1, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact h1 p hp
      · rw [← ea, ← eb]; exact hq _ (List.getElem_mem ht)
    · rename_i c
      refine (spec_ok _).2 ⟨v, rfl, h1, by omega, h3, tk _ (fun _ h => h) ?_⟩
      rcases hi with ⟨h, hi⟩ | ⟨hi, _⟩
      · exact hi ▸ List.getElem_mem h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using hi)) c
  · rintro it it' v e ⟨h1, h2, h3, h4⟩
    simp only [lppc.add_pairs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h1, by simpa using h2, h3, by simpa using h4⟩

theorem system_new_spec (s rows : Usize) (par : alloc.vec.Vec lppc.Parallel) (gl : alloc.vec.Vec lppc.Global)
    (hn : gl.val.length ≤ 4096) (hg : ∀ g ∈ gl.val, Inside g ∧ g.quad.val.length ≤ 4096) :
    lppc.System.new s rows par gl ⦃ y => y.s = s ∧ y.rows = rows ∧ y.parallel = par ∧ y.global = gl ∧
      (∀ g ∈ gl.val, ∀ t ∈ g.quad.val, (t.1, t.2.1) ∈ y.pairs.val) ∧ ∀ p ∈ y.pairs.val, p.1.val < 146 ∧ p.2.val < 146 ⦄ := by
  unfold lppc.System.new lppc.System.new_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => (∀ p ∈ v.val, p.1.val < 146 ∧ p.2.val < 146) ∧
    v.val.length ≤ 4096 * k ∧ ∀ g ∈ gl.val.take k, ∀ t ∈ g.quad.val, (t.1, t.2.1) ∈ v.val)
    (fun v => (∀ g ∈ gl.val, ∀ t ∈ g.quad.val, (t.1, t.2.1) ∈ v.val) ∧ ∀ p ∈ v.val, p.1.val < 146 ∧ p.2.val < 146) _ _ _ (by simp)
    ⟨by simp, by simp, by simp⟩ ?_ ?_) fun v hv => (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, hv⟩
  · rintro j it it' v hj e ⟨h1, h2, h3⟩
    have hj : j.val < gl.val.length := by simpa using hj
    simp only [lppc.System.new_loop.body, e, bind_tc_ok]
    step as ⟨g, eg⟩
    obtain ⟨i1, i2⟩ := hg g (eg ▸ List.getElem_mem hj)
    step with add_pairs_spec v g.quad.deref (fun p => p.1.val < 146 ∧ p.2.val < 146) h1
      (fun t ht => by rw [deref_val] at ht; exact ⟨(i1.quad t ht).1, (i1.quad t ht).2.1⟩) (by rw [deref_val]; omega)
      as ⟨w, w1, w2, w3, w4⟩
    rw [deref_val] at w2 w4
    refine ⟨w, rfl, fun p hp => w1 p hp, by omega, fun u hu t ht => ?_⟩
    rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hj] at hu
    rcases hu with hu | hu
    · exact w3 _ (h3 u hu t ht)
    · simp only [Option.toList_some, List.mem_singleton] at hu
      exact w4 t (by rw [hu, ← eg] at ht; exact ht)
  · rintro it it' v e ⟨h1, h2, h3⟩
    simp only [lppc.System.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using h3, h1⟩

end Refine.Glaze.Argument

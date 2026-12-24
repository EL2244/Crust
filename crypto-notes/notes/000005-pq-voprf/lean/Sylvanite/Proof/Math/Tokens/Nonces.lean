import Sylvanite.Proof.Math.Tokens.VaultSym
/-! Fresh nonces are distinct, except with the birthday probability. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Client

theorem pr_bind_le {α β} {p : PMF α} {k : α → PMF β} {E : β → Prop} (bad : α → Prop) {e : ℝ≥0∞}
    (h : ∀ a, ¬ bad a → Pr (k a) E ≤ e) : Pr (p.bind k) E ≤ Pr p bad + e := by
  classical
  rw [Pr, PMF.toOuterMeasure_bind_apply, Pr, PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' a, (Set.indicator {a | bad a} p a + p a * e) := ENNReal.tsum_le_tsum fun a => by
        by_cases c : bad a
        · rw [Set.indicator_of_mem (by exact c)]
          refine le_add_right (mul_le_of_le_one_right' ?_)
          exact (PMF.toOuterMeasure_mono _ (fun _ _ => Set.mem_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
        · exact le_add_left (mul_le_mul_right (h a c) _)
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem law_mem (l : List Bytes) : Pr law (· ∈ l) ≤ l.length / 2 ^ 256 := by
  induction l with
  | nil => simp [Pr]
  | cons x l ih =>
    have one : Pr law (· = x) ≤ 1 / 2 ^ 256 := by
      rw [law, Pr, PMF.toOuterMeasure_map_apply]
      by_cases c : ∃ f : Fin 32 → Byte, List.ofFn f = x
      · obtain ⟨f, rfl⟩ := c
        rw [show List.ofFn ⁻¹' {a | a = List.ofFn f} = {f} from Set.ext fun g => List.ofFn_inj,
          PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun, one_div]
        have : Fintype.card Byte = 256 := by
          rw [Fintype.card_congr (BitVec.equivFin (m := 8)).toEquiv]; simp
        rw [this]; norm_num
      · rw [show List.ofFn ⁻¹' {a | a = x} = (∅ : Set (Fin 32 → Byte)) from Set.ext fun g =>
          ⟨fun h => c ⟨g, h⟩, False.elim⟩]
        simp
    rw [List.length_cons, Nat.cast_succ, ENNReal.add_div, add_comm]
    refine le_trans ?_ (add_le_add one ih)
    rw [Pr, show {a | a ∈ x :: l} = {a | a = x} ∪ {a | a ∈ l} from Set.ext fun a => by simp]
    exact MeasureTheory.measure_union_le ..

theorem draw_clash (m : ℕ) (seen : List Bytes) :
    Pr (draw (List.replicate m true)) (fun l => ¬ (l.Nodup ∧ ∀ x ∈ l, x ∉ seen)) ≤ (m * (m + seen.length) : ℕ) / 2 ^ 256 := by
  induction m generalizing seen with
  | zero => simp [draw, Pr]
  | succ m ih =>
    rw [List.replicate_succ, draw, if_pos rfl]
    refine (pr_bind_le (· ∈ seen) (e := (m * (m + (seen.length + 1)) : ℕ) / 2 ^ 256) fun a ha => ?_).trans ?_
    · rw [Pr, PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_mono _ fun l ⟨h, _⟩ ⟨n, s⟩ => h ⟨?_, ?_⟩).trans (ih (a :: seen))
      · exact List.nodup_cons.2 ⟨fun q => s a q (by simp), n⟩
      · exact List.forall_mem_cons.2 ⟨ha, fun x q r => s x q (by simp [r])⟩
    · refine (add_le_add (law_mem seen) le_rfl).trans ?_
      rw [← ENNReal.add_div, ← Nat.cast_add]
      exact ENNReal.div_le_div_right (Nat.cast_le.2 (by nlinarith)) _

theorem chunks_clash (m : ℕ) : Pr (bytesLaw (32 * m)) (fun x => ¬ (chunks x).Nodup) ≤ (m * m : ℕ) / 2 ^ 256 := by
  have := draw_clash m []
  rw [← draw_chunks, Pr, PMF.toOuterMeasure_map_apply] at this
  rw [bytesLaw, Pr, PMF.toOuterMeasure_map_apply]
  simpa using this

end Sylvanite.Tok.Vault

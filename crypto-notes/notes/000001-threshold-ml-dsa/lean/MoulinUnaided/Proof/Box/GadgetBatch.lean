import MoulinUnaided.Proof.Box.GadgetTry
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal

abbrev Free := Auth Fp × (Fin 982 → Moulin.F) × (Fin 8 → Drawn) × (Tn → TryFree)
def Batch.plus (z : Batch Fp) (r : Proof.Row) (d : Free) : Batch Fp :=
  ⟨z.entry.plus d.1 d.2.1, fun i => (z.attempts i).map fun y => y.plus r d.1.v (Proof.slice (d.2.2.1 i.1).1.nonce i.2)
    ((d.2.2.1 i.1).2 i.2).1.gn ((d.2.2.1 i.1).2 i.2).2 (d.2.2.2 i).1 (d.2.2.2 i).2⟩
theorem total_four (r : Proof.Row) (run : Prop) [Decidable run] (view : ℕ → Fp) (w : ℕ) :
    ∃ (t : Fin 4 → Option (Attempt Fp)) (N : ℝ≥0∞) (w' : ℕ), ∀ m F,
      (if run then block >>= fun x => each 4 fun i => attempt r m (Proof.slice x i) else pure fun _ => none).total view w F =
        N * ∑' z : Drawn × (Fin 4 → TryFree), F (fun i => (t i).map fun y => (y.map fun _ => 0).plus r m
          (Proof.slice z.1.1.nonce i) (z.1.2 i).1.gn (z.1.2 i).2 (z.2 i).1 (z.2 i).2) w' := by
  by_cases hr : run
  · obtain ⟨N, w1, h1⟩ := total_block view w
    obtain ⟨t, N', w2, h2⟩ := total_each (view := view) (A := KeyVec Fp × (Fin 11264 → ℤ)) 4
      (fun p i => attempt r p.1 (modP (Proof.slice p.2 i))) _
      (fun i w => (total_trying r view w).imp fun t h => h.imp fun N h => h.imp fun w' h p => h p.1 (Proof.slice p.2 i)) w1
    refine ⟨t, N * N', w2, fun m F => ?_⟩
    rw [if_pos hr, total_bind, h1, mul_assoc, tsum_pair (X := Drawn), tsum_pair (X := Block), ← ENNReal.tsum_mul_left (a := N')]
    refine congrArg _ (tsum_congr fun b => (h2 (m, b.nonce) F).trans ?_)
    rw [tsum_split]
  · obtain ⟨M, hM⟩ := tsum_void (Drawn × (Fin 4 → TryFree))
    exact ⟨fun _ => none, M, w, fun m F => by rw [if_neg hr]; exact hM _⟩
theorem total_batching (r : Proof.Row) (nb : ℕ) (view : ℕ → Fp) (w : ℕ) : ∃ (t : Batch Fp) (N : ℝ≥0∞) (w' : ℕ), ∀ F,
    (batch r nb).total view w F = N * ∑' d : Free, F ((t.map fun _ => 0).plus r d) w' := by
  obtain ⟨t, w1, h1⟩ := total_entering view w
  obtain ⟨t', N, w2, h2⟩ := total_each (view := view) 8 _ _ (fun b w => total_four r (b.val < nb) view w) w1
  refine ⟨⟨.blank t, uncurry t'⟩, N, w2, fun F => ?_⟩
  simp only [batch, total_bind, h1, total_pure]
  rw [tsum_pair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_pair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun α => (h2 _ _).trans (congrArg _ ?_)
  rw [tsum_split, tsum_pair]
  refine tsum_congr fun b => ?_
  rw [tsum_curry (I := Fin 8) (J := Fin 4)]
  refine tsum_congr fun n => congrFun (congrArg F ?_) w2
  rw [Batch.plus, show ((Loading.blank t).plus k α).k = k from zero_add k]
  refine congrArg₂ Batch.mk rfl (funext fun i => ?_)
  simp only [Batch.map, uncurry]
  cases t' i.1 i.2 <;> rfl
end MoulinUnaided.Box

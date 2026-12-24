import Graupel.Proof.NoiseMoveKey
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem switched {l s e : ℕ} {c y v K : RingSk} (a : Cong (primes l s) c ((specials s).prod * y + K))
    (b : Cong (chainPrimes.take l) (Rows.tp ^ e * y) v) : Cong (primes l s) (Rows.tp ^ e * c) ((specials s).prod * v + Rows.tp ^ e * K) := by
  refine cong_trans (cong_left _ a) ?_
  rw [mul_add, mul_left_comm]
  exact cong_add (cong_append.2 ⟨cong_left _ b, cong_special _ _ _⟩) (cong_refl _ _)
theorem image_sound (autos : Autos) (imaged : Imaged) (keyed : Keyed) (x : ℕ) (n : Name) : Sound (.image x n) :=
    fun G h ws vs o B g r => by
  obtain ⟨s, main, kind, l, e, sub, claim, d, D, cuts, c, key⟩ := r
  have g := g x (by simp [Step.inputs])
  obtain ⟨K, k, p⟩ := gathered_phase keyed (holds B n) cuts (n.map (ws x).c.1, 0)
  have same : (if n.sub then vs x else n.map (vs x)) = n.map (vs x) := by
    split_ifs with t
    · rw [map_switch t]
    · rfl
  refine ⟨_, ⟨l ▸ g.1, cuts.2.1.trans (shaped n).2.1, K, ?_, fun σ => key ▸ k σ, ?_⟩, rfl⟩
  · rw [same, sub]
    refine switched (cong_trans (phase_cong h n.sub c) p) ?_
    have := cong_map n.map (settled g s)
    rw [main, phase_eq, under] at this
    rw [phase_left, Name.payload, if_neg kind, l, e]
    simpa only [map_mul, map_add, map_pow, map_tp autos, Bool.false_eq_true, if_false] using this
  · rw [claim]
    split_ifs
    · exact meets g
    · exact imaged _ _ n.map _ _ (meets g)
theorem product_sound (known : Known) (added : Added) (product : Product) (keyed : Keyed) (t : List (ℕ × ℕ)) (n : Name) :
    Sound (.product t n) := fun G h ws vs o B g r => by
  obtain ⟨kind, sub, fit, claim, d, D, cuts, c, key⟩ := r
  obtain ⟨K, k, p⟩ := gathered_phase keyed (holds B n) cuts (Rows.tp ^ o.e • (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1,
    (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum)
  have main : n.sub = false := by simp [Name.sub, kind]
  have all : Cong (chainPrimes.take o.level) (Rows.tp ^ o.e * (Rows.tp ^ o.e * h.phase false (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1,
      (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum +
      Rows.tp ^ o.e * (t.map fun j => (ws j.1).c.2 * (ws j.2).c.2).sum * h.S ^ 2)) (t.map fun j => vs j.1 * vs j.2).sum ∧
      Meets h.S h.rows (t.foldr (fun j k => ((ws j.1).claim.mul (ws j.2).claim).add k) (.known 0 0))
        fun σ => σ (t.map fun j => vs j.1 * vs j.2).sum := by
    have one (j : ℕ) (hj : j ∈ t.map (·.1) ++ t.map (·.2)) : (ws j).claim.Flat ∧
        Cong (chainPrimes.take o.level) (Rows.tp ^ o.e * ((ws j).c.1 + (ws j).c.2 * h.S)) (vs j) ∧
        Meets h.S h.rows (ws j).claim fun σ => σ (vs j) := by
      obtain ⟨s, main, low, e, flat⟩ := fit j hj
      have := settled (g j hj) s
      rw [main, e] at this
      exact ⟨flat, cong_mono this fun p => take_mono low, meets (g j hj)⟩
    clear c claim key p cuts fit g k
    induction t with
    | nil => exact ⟨cong_of_eq (by simp [phase_zero]), known _ _ _ _ _ (by simp)⟩
    | cons j t ih =>
      obtain ⟨c, m⟩ := ih fun i hi => one i (by
        simp only [List.map_cons, List.mem_append, List.mem_cons] at hi ⊢; tauto)
      obtain ⟨f1, c1, m1⟩ := one j.1 (by simp)
      obtain ⟨f2, c2, m2⟩ := one j.2 (by simp)
      refine ⟨?_, meets_congr (added _ _ _ _ _ _ (product _ _ _ _ _ _ B.inside.1 f1 f2 m1 m2) m) fun σ => by
        simp only [List.map_cons, List.sum_cons, map_add, map_mul, Pi.add_apply, Pi.mul_apply]⟩
      simp only [List.map_cons, List.sum_cons, phase_add]
      convert cong_add (cong_mul c1 c2) c using 1
      rw [phase_eq h false (_, _), under]
      simp only [Bool.false_eq_true, if_false]
      ring
  refine ⟨_, ⟨cuts.1.trans (shaped n).1, cuts.2.1.trans (shaped n).2.1, K, ?_, fun σ => key ▸ k σ, claim ▸ all.2⟩, rfl⟩
  rw [main, phase_smul, Name.payload, if_pos kind] at p
  rw [sub]
  exact switched (cong_trans (phase_cong h false c) p) all.1
end Graupel.Proof.Noise.Moves

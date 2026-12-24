import LowerBounds.Generic.Proof.Flood
/-! # The step of the flooding, over all requests -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators ENNReal

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

theorem prob_bind_le_add_supp {β : Type} {p : Plain β} {F1 F2 : β → Plain Bool} {c : ℝ≥0∞}
    (h : ∀ b ∈ (law p).support, prob (F1 b) ≤ prob (F2 b) + c) : prob (p >>= F1) ≤ prob (p >>= F2) + c := by
  refine (prob_bind_le_weighted (fun _ => c) h).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem simStep (B' Q : ℕ) (B : Forger ρ E) (h : Premises ρ E B' Q B) :
    (law (game ρ E B) True).toReal ≤ (law (hyb1 ρ E B) True).toReal + flood ρ B' Q := by
  obtain ⟨hcor, hP, hNP, hT, hQ⟩ := h
  have : Fact E.P.Prime := ⟨hP⟩
  rw [law_true, law_true]
  have hfl : 0 ≤ flood ρ B' Q := by unfold flood; positivity
  refine toReal_le_add (prob_ne_top _) hfl ?_
  simp only [game, hyb1, coreRun, prob_decide_bind]
  refine prob_bind_le_add_supp fun k hk => ?_
  refine prob_bind_le_add_supp fun key _ => ?_
  refine prob_bind_le_add_supp fun pd hpd => ?_
  obtain ⟨pub, dk⟩ := pd
  refine prob_bind_le_add_supp fun ct hct => ?_
  refine prob_bind_le_add_supp fun sh hsh => ?_
  rw [law_sample] at hpd hct hsh
  obtain ⟨c, rfl⟩ := mem_deal ρ E hsh
  dsimp only at hct ⊢
  simp only [simulationWith, Common.via_bind, Common.via_serve, Common.via_pure, prog_bind_assoc, prog_pure_bind]
  have step : ∀ (x : Fin ρ.N × Bytes) (s1 : List Bytes) (s2 : Kept S),
      RelS ρ k key s1 s2 → ∀ (D1 : (Fin ρ.m → ZMod E.P) × List Bytes → Plain Bool)
        (D2 : (Fin ρ.m → ZMod E.P) × Kept S → Plain Bool) (c' : ℝ≥0∞),
      (∀ r t1 t2, RelS ρ k key t1 t2 → prob (D1 (r, t1)) ≤ prob (D2 (r, t2)) + c') →
      prob (answer ρ E B.corrupt k.1 pub ct (dealt ρ E dk c) x s1 >>= D1) ≤
        prob (hostS ρ E B.corrupt k key pub ct dk c x s2 >>= D2) + c' +
          (if (fun _ => true) x then ENNReal.ofReal (ρ.m * ((ρ.N : ℝ) ^ ρ.N * B' / (2 * ρ.Bsm + 1))) else 0) :=
    fun x s1 s2 hs D1 D2 c' hD => by
      simp only [if_true]
      exact host_step ρ E B.corrupt k key pub ct dk c B' (hcor pub dk hpd k hk key ct hct) hNP hT x s1 s2 hs D1 D2 c' hD
  have main := serve_le (fun _ => true) (answer ρ E B.corrupt k.1 pub ct (dealt ρ E dk c))
    (hostS ρ E B.corrupt k key pub ct dk c) (RelS ρ k key) _ step
    (B.run (k.1, pub, ct, fun j => if j ∈ B.corrupt then some (dealt ρ E dk c j) else none))
    Q (hQ _) [] ([], fun _ => none) ⟨rfl, fun _ _ h => by simp at h⟩
    (fun r => do
      let a_1 ← S.Γ.verify k.1 r.1.1 r.1.2
      (fun P => decide P) <$> pure (a_1 ∧ r.1.1 ∉ r.2))
    (fun r => do
      let a_1 ← S.Γ.verify k.1 r.1.1 r.1.2
      (fun P => decide P) <$> pure (a_1 ∧ r.1.1 ∉ r.2.1)) 0
    (fun x t1 t2 ht => by rw [ht.1, add_zero])
  refine (main.trans (le_of_eq (by rw [add_zero]; rfl))).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold flood
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (Nat.cast_nonneg _)

end LowerBounds.Generic

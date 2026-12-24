import LatticeFold.Forking
/-! The statements on forking the last challenge. Here 2^g is the number of values of the work bits, μ = μ₀/2^g, and
forkD, forkE are the projectors D and E of the amplification, with DED = 2^g·QV'Q. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- A pair from one state: the weight of the rewound accepting state on the eigenvalues of QV'Q below θ. -/
theorem pair_from_one_state (j y) {θ : ℝ} (θ0 : 0 < θ) :
    ∑ i with el (sandwich_sym (𝔯.forkD_proj y) (𝔯.forkE_proj j y)) i < Fintype.card 𝕊.O * θ,
      co (sandwich_sym (𝔯.forkD_proj y) (𝔯.forkE_proj j y)) (𝔯.rewound y) i
      ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass (pt (Fin.last _) y) * (μ0 / Fintype.card 𝕊.O + √(θ / Fintype.card 𝕊.O)) := by
  have cO : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨𝕊.o0⟩)
  have := 𝔯.low_weight j y (Real.sqrt_nonneg (Fintype.card 𝕊.O * θ))
  rw [Real.sq_sqrt (by positivity), add_div] at this
  rwa [show θ / Fintype.card 𝕊.O = Fintype.card 𝕊.O * θ / Fintype.card 𝕊.O ^ 2 by field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq cO.le]

/-- The forking projector, with δ = ηb and τ = δ/a. (a) Amp_j is unitary, has at most κ' − 1 gates in its middle step,
and the forks are projectors that are diagonal in the table. (b) On E'_j the outputs are an accepted proof for y, under
the challenges of the table with (o, ω_j) replaced by a value from another class. (c) The loss is at most 10δ. -/
theorem forking_projector (h : 𝔯.Sane) {δ : ℝ} (hβ : 𝔯.β1 = δ) (hτ : 𝔯.τ1 = (8 * Fintype.card 𝕊.O * (δ / 𝔯.a)) ^ 2)
    (hμ : μ0 / Fintype.card 𝕊.O ≤ δ / 𝔯.a) (j : Fin 𝕊.k) :
    (2 * (angles 𝔯.τ1 𝔯.β1).length ≤ Real.log (2 / √δ) / (8 * Fintype.card 𝕊.O * (δ / 𝔯.a)) + 2 - 1 ∧
      ∀ y, Uni (𝔯.Amp j y) ∧ Proj (𝔯.second j y) ∧ ∀ p, Proj (𝔯.fork j y p) ∧ ∀ t : (𝕊.Pt → 𝕊.Val) → Prop,
        (𝔯.diag fun _ b => t b.2) * 𝔯.Amp j y = 𝔯.Amp j y * (𝔯.diag fun _ b => t b.2) ∧
        (𝔯.diag fun _ b => t b.2) * 𝔯.fork j y p = 𝔯.fork j y p * 𝔯.diag fun _ b => t b.2) ∧
    (∀ y, 𝔯.second j y * (𝔯.diag fun s b => (𝔯.out b.1).1 = y ∧ 𝔯.Φ b.1 ∧
      𝔯.P.Acc (𝔯.out b.1) (Function.update (chal y b.2) (Fin.last _) (put j (chal y b.2 (Fin.last _)) s)) ∧
      𝔯.P.cls ((chal y b.2 (Fin.last _)).2.2 j) ≠ 𝔯.P.cls s.2) = 𝔯.second j y) ∧
    ∑ y : 𝕊.Head, ‖(𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
      - 𝔯.fork j y (fun _ _ => True) ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1))‖ ^ 2 ≤ 10 * δ := by
  have cO : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨𝕊.o0⟩)
  have a0 : 0 < 𝔯.a := by unfold Run.a; positivity
  have δ0 : 0 < δ := hβ ▸ h.β1
  refine ⟨⟨?_, fun y => ⟨𝔯.Amp_uni j y, 𝔯.second_proj j y, fun p => ⟨𝔯.fork_proj j y p, fun t =>
    ⟨𝔯.Amp_tab j y t, 𝔯.fork_tab j y p t⟩⟩⟩⟩, fun y => ?_, ?_⟩
  · have := pairs_le h.τ1 h.β1 h.β1'
    rw [← (amp_spec h.τ1 h.β1 h.β1').1] at this
    nth_rw 2 [hτ, hβ] at this
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  · have c : ∀ (g : 𝕊.Pt → 𝕊.Val) v, chal y (Function.update g (pt (Fin.last _) y) v)
        = Function.update (chal y g) (Fin.last _) v := fun g v => funext fun i => by
      by_cases e : i = Fin.last _
      · subst e; simp [chal]
      · rw [Function.update_of_ne e, chal, Function.update_of_ne fun k => e (congrArg (·.1) k)]; rfl
    rw [← 𝔯.second_forked j y, mul_assoc, Run.diag_mul]
    refine congrArg _ (𝔯.diag_congr fun s b => and_iff_left_of_imp fun k => ⟨k.2.1, k.2.2.2, ?_, k.1⟩)
    have := k.2.2.1
    rwa [show (𝔯.out b.1).1 = y from k.2.1, c] at this
  · refine (Run.fork_loss h (div_pos δ0 a0) hτ (by rwa [div_le_iff₀' cO] at hμ) j).trans_eq ?_
    rw [hβ]; field_simp; ring

/-- Classes matter: if all seeds lie in one class, every fork rejects. -/
theorem one_class (h : ∀ ω ω', 𝔯.P.cls ω = 𝔯.P.cls ω') (j y p) : 𝔯.fork j y p = 0 := by
  rw [Run.fork, Run.second, 𝔯.diag_congr (q := fun _ _ => False) fun _ _ => ⟨fun k => k (h _ _), False.elim⟩,
    Run.diag_false, zero_mul, zero_mul, mul_zero, zero_mul]
end LatticeFold

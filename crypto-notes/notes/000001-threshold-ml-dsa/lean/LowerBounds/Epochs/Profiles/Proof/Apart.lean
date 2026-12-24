import LowerBounds.Epochs.Proof.One
/-! # Eigenspaces with different numbers stay apart, also on sets of different sizes -/
noncomputable section
namespace LowerBounds.Epochs.Profiles
open Finset LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N T r r' k k' : ℕ}

theorem sum_swaps (f : Sets N r → ℝ) (U : Sets N r) : ∑ a : Fin N, ∑ b : Fin N, f (Equiv.swap a b • U) =
    2 * ∑ U' : Sets N r with #(U.1 \ U'.1) = 1, f U' + (r ^ 2 + (N - r) ^ 2) * f U := by
  have e : ∀ V : Sets N r, spread N r f V.1 = f V := fun V => by simp [spread, V.2]
  have out : ∀ a ∈ U.1, ∀ b ∈ U.1ᶜ, f (Equiv.swap a b • U) = spread N r f (insert b (U.1.erase a)) := fun a ha b hb => by
    refine (e _).symm.trans (congrArg _ ?_)
    ext c
    have hb := mem_compl.1 hb
    rw [← Equiv.swap_apply_self a b c, mem_smul, Equiv.swap_apply_self, Equiv.swap_apply_def]
    simp only [mem_insert, mem_erase]
    split_ifs <;> grind
  have c : (#U.1ᶜ : ℝ) = N - r := by
    rw [card_compl, Fintype.card_fin, U.2, Nat.cast_sub (U.2 ▸ (card_le_univ U.1).trans (Fintype.card_fin N).le)]
  rw [← sum_congr rfl fun V _ => e V, sum_neighbours, ← sum_add_sum_compl U.1]
  simp only [← sum_add_sum_compl U.1 fun b => f (Equiv.swap _ b • U), sum_add_distrib]
  have s1 : ∑ a ∈ U.1, ∑ b ∈ U.1, f (Equiv.swap a b • U) = ∑ _a ∈ U.1, ∑ _b ∈ U.1, f U :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => congrArg f (swap_smul (iff_of_true ha hb))
  have s2 : ∑ a ∈ U.1, ∑ b ∈ U.1ᶜ, f (Equiv.swap a b • U) = swaps (spread N r f) U.1 :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => out a ha b hb
  have s3 : ∑ a ∈ U.1ᶜ, ∑ b ∈ U.1, f (Equiv.swap a b • U) = swaps (spread N r f) U.1 := by
    rw [sum_comm, ← s2]
    simp only [Equiv.swap_comm]
  have s4 : ∑ a ∈ U.1ᶜ, ∑ b ∈ U.1ᶜ, f (Equiv.swap a b • U) = ∑ _a ∈ U.1ᶜ, ∑ _b ∈ U.1ᶜ, f U :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => congrArg f (swap_smul (iff_of_false (mem_compl.1 ha) (mem_compl.1 hb)))
  rw [s1, s2, s3, s4]
  simp only [sum_const, nsmul_eq_mul, U.2, c]
  ring

/-- The value of the sum over all swaps on space `k`. It does not read the size of the sets. -/
def turn (N k : ℕ) : ℝ := N ^ 2 - 2 * k * (N + 1 - k)

theorem mem_iff {v : Vec N (r + 1)} : v ∈ Looks.space N (r + 1) k ↔ 
    ∀ U : Sets N r, ∑ a : Fin N, ∑ b : Fin N, v (Equiv.swap a b • U) = turn N k * v U := by
  rw [mem_space]
  refine forall_congr' fun U => ?_
  rw [sum_swaps (r := r) v U, theta, turn]
  push_cast
  change ∑ U' : Sets N r with #(U.1 \ U'.1) = 1, v U' = _ ↔ _
  constructor <;> intro h <;> linarith

theorem turn_ne (ne : k ≠ k') (h : k + k' ≤ N) : turn N k ≠ turn N k' := fun e => by
  have c : ((k + k' : ℕ) : ℝ) ≤ N := by exact_mod_cast h
  have d : ((k : ℝ) - k') * (N + 1 - k - k') = 0 := by simp only [turn] at e; linarith
  push_cast at c
  exact ne (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 d).resolve_right (by linarith)))

theorem inner_apart (ne : k ≠ k') (h : k + k' ≤ N) {v w : Vec N (r + 1)} (hv : v ∈ Looks.space N (r + 1) k)
    (hw : w ∈ Looks.space N (r + 1) k') : ⟪v, w⟫_ℝ = 0 :=
  (adj_symm N r).orthogonalFamily_eigenspaces (i := theta N (r + 1) k) (j := theta N (r + 1) k')
    (fun e => turn_ne ne h (by simp only [theta, turn] at e ⊢; push_cast at e; linarith)) ⟨v, hv⟩ ⟨w, hw⟩

theorem proj_past (h : r < N) (h1 : min r (N - r) < k) (h2 : k ≤ N / 2) (v : Vec N (r + 1)) : P N r k v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  conv_lhs => arg 3; rw [← sum_proj (T := r + 1) (by omega) h (P N r k v)]
  rw [inner_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [orders_eq h, mem_Icc] at hj
  exact inner_apart (by omega) (by omega) (Submodule.starProjection_apply_mem ..) (Submodule.starProjection_apply_mem ..)

theorem o_past (hr : r < T) (hN : T ≤ N) (h1 : min r (N - r) < k) (h2 : k ≤ N / 2) : o N T r k = 0 := by
  obtain ⟨p, hp⟩ := pairs_nonempty hr hN
  rw [← oAt_eq_o hp, oAt_eq, proj_past (hr.trans_le hN) h1 h2, norm_zero, mul_zero]

theorem sum_past {M : Type} [AddCommMonoid M] {f : ℕ → M} (h : ∀ k, min r (N - r) < k → k ≤ N / 2 → f k = 0) :
    ∑ k ∈ Icc 1 (min r (N - r)), f k = ∑ k ∈ Icc 1 (N / 2), f k :=
  sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hk' => h k (by simp at hk hk'; omega) (mem_Icc.1 hk).2

/-- The vectors `ψ` under the weights `y`, after a permutation. -/
def mix (y : Sets N r → ℝ) (ψ : Sets N r → H) (σ : Equiv.Perm (Fin N)) : H := ∑ U, y U • ψ (σ • U)

theorem mix_swaps {v : Vec N (r + 1)} (hv : v ∈ Looks.space N (r + 1) k) (ψ : Sets N r → H) (σ : Equiv.Perm (Fin N)) :
    ∑ a, ∑ b, mix (r := r) v ψ (σ * Equiv.swap a b) = turn N k • mix (r := r) v ψ σ := by
  have : ∀ a b, mix (r := r) v ψ (σ * Equiv.swap a b) = ∑ U : Sets N r, v (Equiv.swap a b • U) • ψ (σ • U) := fun a b =>
    Fintype.sum_equiv (MulAction.toPerm (Equiv.swap a b)) _ _ fun U => by
      rw [MulAction.toPerm_apply, smul_smul, Equiv.swap_mul_self, one_smul, mul_smul]
  simp only [this]
  rw [mix, smul_sum]
  refine Eq.trans (sum_congr rfl fun a _ => sum_comm) (sum_comm.trans (sum_congr rfl fun U _ => ?_))
  simp only [← sum_smul, mem_iff.1 hv U, mul_smul]

theorem apart (ne : k ≠ k') (h : k + k' ≤ N) {v : Vec N (r + 1)} {w : Vec N (r' + 1)} (hv : v ∈ Looks.space N (r + 1) k)
    (hw : w ∈ Looks.space N (r' + 1) k') (ψ : Sets N r → H) (ψ' : Sets N r' → H) :
    𝔼 σ, ⟪mix (r := r) v ψ σ, mix (r := r') w ψ' σ⟫_ℝ = 0 := by
  have a : ∀ a b, 𝔼 σ, ⟪mix (r := r) v ψ (σ * Equiv.swap a b), mix (r := r') w ψ' σ⟫_ℝ =
      𝔼 σ, ⟪mix (r := r) v ψ σ, mix (r := r') w ψ' (σ * Equiv.swap a b)⟫_ℝ := fun a b =>
    expect_equiv (Equiv.mulRight (Equiv.swap a b)) (by simp) fun σ _ => by simp
  have b := sum_congr (rfl : univ = univ) fun x _ => sum_congr (rfl : univ = univ) fun y _ => a x y
  simp only [← expect_sum_comm, ← sum_inner, ← inner_sum, mix_swaps hv, mix_swaps hw, real_inner_smul_left, real_inner_smul_right,
    ← mul_expect] at b
  exact (mul_eq_mul_right_iff.1 b).resolve_left (turn_ne ne h)

end LowerBounds.Epochs.Profiles

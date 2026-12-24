import DepthBound.Tools
/-! Lemma 9: errors in one group add in squares. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {B ι : Type} [Fintype B]

theorem nm_disj {Q : B → Prop} {u v : B → ℂ} (a : On (fun b => ¬ Q b) u) (b : On Q v) :
    nm (u + v) ^ 2 = nm u ^ 2 + nm v ^ 2 := by
  simp only [nm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases k : u x = 0
  · simp [k]
  · have : v x = 0 := by_contra fun c => a x k (b x c)
    simp [this]

/-- The part of ψ in Z is a sum over groups; the vector of group γ lies in L γ and has squared norm at most b γ. -/
def Parts (I : Finset ι) (Z : B → Prop) (ψ : B → ℂ) (L : ι → B → Prop) (b : ι → ℝ) : Prop :=
  ∃ χ : ι → B → ℂ, cut Z ψ = ∑ γ ∈ I, χ γ ∧ ∀ γ, On (L γ) (χ γ) ∧ nm (χ γ) ^ 2 ≤ b γ

variable {I : Finset ι} {Z Z' : B → Prop} {ψ : B → ℂ} {L L' E : ι → B → Prop} {b b' : ι → ℝ}

theorem Parts.bound (k : Parts I Z ψ L b) : nm (cut Z ψ) ≤ ∑ γ ∈ I, √(b γ) := by
  obtain ⟨χ, e, k⟩ := k
  exact e ▸ (nm_sum I χ).trans (Finset.sum_le_sum fun γ _ => Real.le_sqrt_of_sq_le (k γ).2)

theorem parts_zero (z : On (fun b => ¬ Z b) ψ) : Parts I Z ψ L fun _ => 0 :=
  ⟨fun _ => 0, by
    funext x
    by_cases k : Z x
    · simpa [cut, k] using (by_contra fun c => z x c k : ψ x = 0)
    · simp [cut, k], fun _ => ⟨fun _ k => absurd rfl k, by simp [nm_zero]⟩⟩

theorem Parts.step (k : Parts I Z ψ L b) (V : (B → ℂ) →+ (B → ℂ)) (con : ∀ v, nm (V v) ≤ nm v)
    (old : ∀ γ v, On (L γ) v → On (fun x => L' γ x ∧ ¬ E γ x) (V v)) (new : ∀ γ x, E γ x → L' γ x)
    (uq : ∀ γ γ' x, E γ x → E γ' x → γ = γ')
    (cover : On (fun x => ∃ γ ∈ I, E γ x) (cut Z' (V (cut (fun x => ¬ Z x) ψ))))
    (hb : ∀ γ, b γ + nm (cut (E γ) (cut Z' (V (cut (fun x => ¬ Z x) ψ)))) ^ 2 ≤ b' γ) : Parts I Z' (V ψ) L' b' := by
  obtain ⟨χ, e, k⟩ := k
  set ε := cut Z' (V (cut (fun x => ¬ Z x) ψ)) with hε
  have on : ∀ γ, On (fun x => L' γ x ∧ ¬ E γ x) (cut Z' (V (χ γ))) := fun γ x c =>
    old γ _ (k γ).1 x fun z => c (by simp [cut, z])
  refine ⟨fun γ => cut Z' (V (χ γ)) + cut (E γ) ε, ?_, fun γ => ⟨fun x c => ?_, ?_⟩⟩
  · conv_lhs => rw [← cut_split Z ψ, map_add, cut_add, e, map_sum, ← hε]
    rw [Finset.sum_add_distrib]
    congr 1 <;> funext x
    · simp only [cut, Finset.sum_apply]; split_ifs <;> simp
    · by_cases c : ε x = 0
      · simp [cut, c]
      · obtain ⟨γ, m, g⟩ := cover x c
        rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (f := fun c => cut (E c) ε x) γ m
          fun γ' _ ne => if_neg fun g' => ne (uq _ _ _ g' g)]
        exact (if_pos g).symm
  · by_cases z : cut Z' (V (χ γ)) x = 0
    · exact new γ x (cut_on (E γ) ε x fun z' => c (by simp only [Pi.add_apply, z, z', add_zero]))
    · exact (on γ x z).1
  · rw [nm_disj (Q := E γ) (fun x c => (on γ x c).2) (cut_on _ _)]
    refine le_trans (add_le_add ?_ le_rfl) (hb γ)
    exact (pow_le_pow_left₀ (nm_nonneg _) ((cut_le _ _).trans (con _)) 2).trans (k γ).2

/-- Lemma 9. Step v applies the contraction V v and follows Z (v + 1). Later steps keep the predicates E v γ. -/
theorem accumulation (V : ℕ → Matrix B B ℂ) (con : ∀ v, Con (V v)) (ψ : ℕ → B → ℂ) (run : ∀ v, ψ (v + 1) = V v *ᵥ ψ v)
    (Z : ℕ → B → Prop) (z0 : On (fun b => ¬ Z 0 b) (ψ 0)) (E : ℕ → ι → B → Prop)
    (keep : ∀ v v' γ x x', v < v' → V v' x x' ≠ 0 → E v γ x' → E v γ x)
    (uq : ∀ v γ γ' x, E v γ x → E v γ' x → γ = γ') (once : ∀ v v' γ x, E v γ x → E v' γ x → v = v')
    (cover : ∀ v, On (fun x => ∃ γ ∈ I, E v γ x) (cut (Z (v + 1)) (V v *ᵥ cut (fun x => ¬ Z v x) (ψ v)))) (n : ℕ) :
    nm (cut (Z n) (ψ n)) ≤ ∑ γ ∈ I, √(∑ v ∈ range n,
      nm (cut (E v γ) (cut (Z (v + 1)) (V v *ᵥ cut (fun x => ¬ Z v x) (ψ v)))) ^ 2) := by
  refine Parts.bound (L := fun γ x => ∃ v < n, E v γ x) ?_
  induction n with
  | zero => simpa using parts_zero z0
  | succ n ih =>
    rw [run]
    refine ih.step (mulVecLin (V n)).toAddMonoidHom (con n) (fun γ v o => o.mulVec fun x x' ne ⟨v', lt, e⟩ => ?_)
      (fun γ x e => ⟨n, Nat.lt_succ_self n, e⟩) (uq n) (cover n) fun γ => (Finset.sum_range_succ _ n).ge
    have := keep v' n γ x x' lt ne e
    exact ⟨⟨v', lt.trans (Nat.lt_succ_self n), this⟩, fun e' => lt.ne (once _ _ _ _ this e')⟩

section prod
variable {W Δ : Type} [Fintype W] [Fintype Δ]
theorem nm_fst (v : W × Δ → ℂ) : nm v ^ 2 = ∑ w, nm (fun Γ => v (w, Γ)) ^ 2 := by
  simp only [nm_sq, Fintype.sum_prod_type]
theorem nm_snd (v : W × Δ → ℂ) : nm v ^ 2 = ∑ Γ, nm (fun w => v (w, Γ)) ^ 2 := by
  simp only [nm_sq, Fintype.sum_prod_type_right]
/-- A matrix on the second register that the first one chooses. -/
def onSnd (U : W → Matrix Δ Δ ℂ) : (W × Δ → ℂ) →+ (W × Δ → ℂ) :=
  AddMonoidHom.mk' (fun v b => (U b.1 *ᵥ fun Γ => v (b.1, Γ)) b.2) fun u v => by
    funext b; exact congrFun (mulVec_add (U b.1) (fun Γ => u (b.1, Γ)) fun Γ => v (b.1, Γ)) b.2
/-- A matrix on the first register. -/
def onFst (V : Matrix W W ℂ) : (W × Δ → ℂ) →+ (W × Δ → ℂ) :=
  AddMonoidHom.mk' (fun v b => (V *ᵥ fun w => v (w, b.2)) b.1) fun u v => by
    funext b; exact congrFun (mulVec_add V (fun w => u (w, b.2)) fun w => v (w, b.2)) b.1
theorem onSnd_con {U : W → Matrix Δ Δ ℂ} (c : ∀ w, Con (U w)) (v : W × Δ → ℂ) : nm (onSnd U v) ≤ nm v := by
  rw [← pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero, nm_fst, nm_fst v]
  exact Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (nm_nonneg _) (c w fun Γ => v (w, Γ)) 2
theorem onFst_con {V : Matrix W W ℂ} (c : Con V) (v : W × Δ → ℂ) : nm (onFst V v) ≤ nm v := by
  rw [← pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero, nm_snd, nm_snd v]
  exact Finset.sum_le_sum fun Γ _ => pow_le_pow_left₀ (nm_nonneg _) (c fun w => v (w, Γ)) 2
omit [Fintype W] in
theorem onSnd_ne {U : W → Matrix Δ Δ ℂ} {v : W × Δ → ℂ} {b : W × Δ} (h : onSnd U v b ≠ 0) :
    ∃ Γ, U b.1 b.2 Γ ≠ 0 ∧ v (b.1, Γ) ≠ 0 := by
  obtain ⟨Γ, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨Γ, mul_ne_zero_iff.1 k⟩
omit [Fintype Δ] in
theorem onFst_ne {V : Matrix W W ℂ} {v : W × Δ → ℂ} {b : W × Δ} (h : onFst V v b ≠ 0) :
    ∃ w, V b.1 w ≠ 0 ∧ v (w, b.2) ≠ 0 := by
  obtain ⟨w, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, mul_ne_zero_iff.1 k⟩
end prod

end DepthBound

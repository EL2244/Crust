import Refine.GraupelKeygen.Proof.Program.Meaning
/-! # The rows of all parties together -/
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Common _root_.Moulin _root_.MoulinUnaided Finset Refine.MoulinUnaided Layout

theorem held_sum {N n w} (S : Fin N → RowsOf n w) (Y : RowsOf n w) (least : Fin N → Bool) (one : ∑ j, (if least j then 1 else 0 : Fp) = 1) (r)
    (key : ∑ j, (S j).key r = Y.key r) (mask : ∀ k, ∑ j, (S j).mask r k = Y.mask r k) (tie : ∀ j k, (S j).tie r k = Y.tie r k)
    (mac : ∀ k, ∑ j, (S j).mac r k = el (Y.mask r k) * Y.key r) :
    ∑ j, (S j).held (least j) r = Held.whole (Y.key r) fun k => el (Y.mask r k + Y.tie r k) := by
  refine Prod.ext (Prod.fst_sum.trans key) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, RowsOf.held, Held.whole, ← map_sum, sum_add_distrib, mask, tie]
    refine congrArg (el <| _ + ·) ?_
    calc _ = ∑ j, (if least j then 1 else 0 : Fp) * Y.tie r k := sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = _ := by rw [← sum_mul, one, one_mul]
  · simp only [Prod.snd_sum, Finset.sum_apply, RowsOf.held, Held.whole, sum_add_distrib, mac, tie, ← mul_sum, key, map_add]
    ring
theorem symm_sum {N} (f : Fin N → Fin 3 → Fp) : ∑ j, coords.symm (f j) = coords.symm fun l => ∑ j, f j l := by
  rw [← map_sum]; exact congrArg _ (funext fun l => Finset.sum_apply _ _ _)
variable {N : ℕ} (σ : Fin N → ℕ → Fp) (V : ℕ → Fp)
theorem sum_cells (a : Fin 3 → ℕ) : ∑ j, coords.symm (fun l => σ j (a l)) = coords.symm fun l => (∑ j, σ j) (a l) :=
  (symm_sum _).trans (congrArg _ (funext fun _ => (Finset.sum_apply _ _ _).symm))
theorem sum_macs (a : Fin 3 → ℕ) (c : Fin 3 → Fp) (b : ℕ) : ∑ j, coords.symm (fun l => σ j (a l) + c l * σ j b) =
    coords.symm fun l => (∑ j, σ j) (a l) + c l * (∑ j, σ j) b :=
  (symm_sum _).trans (congrArg _ (funext fun l => by rw [sum_add_distrib, ← mul_sum, Finset.sum_apply, Finset.sum_apply]))
theorem row_index : ∀ s < 6, ∀ l < 3, ∀ g < 3, pairs.idxOf (6 * s + l, 6 * s + (3 + g)) < 54 := by decide +kernel
theorem hidden_cell {v j : ℕ} (hv : v < 98304) (hj : j < 6) : stack v j ∉ Layout.shown := fun h => by
  have := stack_lt hv hj; rw [shown_iff] at h; omega
theorem hidden_prod {v l g : ℕ} (hv : v < 98304) (hl : l < 3) (hg : g < 3) : prod (stack v l) (stack v (3 + g)) ∉ Layout.shown := fun h => by
  have e (j : ℕ) : stack v j / 16384 = 6 * (v / 16384) + j := by unfold stack; omega
  have := row_index (v / 16384) (by omega) l hl g hg
  rw [shown_iff, Refine.GraupelKeygen.Layout.prod, e, e] at h; omega
theorem kept_hidden {τ τ' : ℕ → Fp} (h : ∀ w ∉ Layout.shown, τ' w = τ w) : kept V τ' = kept V τ := by
  have c {v j} (hv : v < 98304) (hj : j < 6) := h _ (hidden_cell hv hj)
  have p {v l g} (hv : v < 98304) (hl : l < 3) (hg : g < 3) := h _ (hidden_prod hv hl hg)
  have m (k : Fin 256974) : τ' (longMask k) = τ (longMask k) := c (by have := k.2; omega) (by omega)
  have s (r : Fin 16) : small r < 98304 := by have := r.2; unfold small; omega
  unfold kept
  refine congrArg₂ Prod.mk (congrArg₂ (RowsOf.mk · · _ _) (funext fun _ => congrArg _ (funext fun l => c (by omega) (by omega)))
    (funext₂ fun _ k => m k) |>.trans (congrArg (RowsOf.mk _ _ _) (funext₂ fun _ k => congrArg _ (funext fun l => ?_))))
    (congrArg₂ (RowsOf.mk · · _ _) (funext fun r => congrArg _ (funext fun l => c (s r) (by omega)))
      (funext₂ fun r k => c (s r) (by omega)) |>.trans (congrArg (RowsOf.mk _ _ _) (funext₂ fun r k => congrArg _ (funext fun l =>
        p (s r) l.2 k.2))))
  rw [m k, longMask, p (by have := k.2; omega) l.2 (Nat.mod_lt _ (by norm_num))]
theorem sums : Sums := fun N σ least τ V T h one => by
  obtain ⟨-, m1, m2, -⟩ := means _ V T
  rw [← kept_hidden V (τ' := ∑ j, σ j) fun w hw => (Finset.sum_apply _ _ _).trans (h w hw)] at m1 m2 ⊢
  have k1 : ∑ j, (kept V (σ j)).1.key 0 = (kept V (∑ j, σ j)).1.key 0 := by simp only [kept]; exact sum_cells σ _
  have s1 (k) : ∑ j, (kept V (σ j)).1.mask 0 k = (kept V (∑ j, σ j)).1.mask 0 k := by simp only [kept, Finset.sum_apply]
  have t1 (j k) : (kept V (σ j)).1.tie 0 k = (kept V (∑ j, σ j)).1.tie 0 k := by simp only [kept]
  have c1 (k) : ∑ j, (kept V (σ j)).1.mac 0 k = (kept V (∑ j, σ j)).1.mac 0 k := by simp only [kept]; exact sum_macs σ _ _ _
  have k2 (r) : ∑ j, (kept V (σ j)).2.key r = (kept V (∑ j, σ j)).2.key r := by simp only [kept]; exact sum_cells σ _
  have s2 (r k) : ∑ j, (kept V (σ j)).2.mask r k = (kept V (∑ j, σ j)).2.mask r k := by simp only [kept, Finset.sum_apply]
  have t2 (τ r k) : (kept V τ).2.tie r k = 0 := by simp only [kept, Pi.zero_apply]
  have c2 (r k) : ∑ j, (kept V (σ j)).2.mac r k = (kept V (∑ j, σ j)).2.mac r k := by simp only [kept]; exact sum_cells σ _
  refine ⟨held_sum _ _ least one 0 k1 s1 t1 fun k => (c1 k).trans (m1 0 k), fun r => ?_⟩
  have := held_sum _ _ least one r (k2 r) (s2 r) (fun j k => (t2 _ r k).trans (t2 _ r k).symm) fun k => (c2 r k).trans (m2 r k)
  simpa only [t2, add_zero] using this
end Refine.GraupelKeygen.Program

import DepthBound.Removed
/-! After their windows have closed, the walks of a fixed set of records change little. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit W : Type} {h R : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W]
  {F : Format Pos X Sym Dg Y h R} (C : Core W X Y) {T L : ℕ} {p : ℝ} (P Q : ℕ → W × DB X Y → Prop)

omit [Fintype Pos] [Nonempty Y] in
theorem Core.steps_weight (part : ℕ → W → X → ℕ) (s m : ℕ) {g : W → ℝ} (g0 : ∀ w, 0 ≤ g w) :
    ∑ j ∈ range m, ∑ b : W × DB X Y, g b.1 * (C.sub part s j b.1).card * ‖C.flow P Q s b‖ ^ 2
      ≤ C.fex P Q (fun _ _ _ => 0) s 0 fun w _ => g w * C.wid s w := by
  rw [sum_comm, Core.fex, C.fΨ_zero]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (g0 _)) (sq_nonneg _)
  have : ∑ j ∈ range m, (C.sub part s j b.1).card ≤ (C.ask s b.1).card := by
    rw [← card_biUnion (t := fun j => C.sub part s j b.1) fun j _ j' _ ne =>
      disjoint_filter.2 fun x _ a b => ne (Eq.trans (Eq.symm a) b)]
    exact card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)
  exact_mod_cast this.trans (C.ask_le s b.1)

theorem later (fl : F.Flat p) (small : T * p ≤ 1 / 2 ^ 20) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T)
    (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ L) {N : X → Pos → Dg → Prop} (lk : Links F N)
    {tr : Pos → Y → Y} (ht : ∀ a y, F.dig (tr a y) = F.dig y) (I : Iop F Last Wit) {ι : Type} (rs : W → Finset ι) (rec : ι → Record Pos X Y Last) {s0 : ℕ} (le : s0 ≤ C.S)
    (kept : C.Kept s0 rs) :
    nm (cut (fun b => ∃ a ∈ rs b.1, FF I N tr (rec a) b.2) (C.flow P Q C.S))
      ≤ nm (cut (fun b => ∃ a ∈ rs b.1, FF I N tr (rec a) b.2) (C.flow P Q s0)) +
        √((6.03 * Fintype.card Pos + 27 * h) * L * p *
          ∑ s ∈ Ico s0 C.S, C.fex P Q (fun _ _ _ => 0) s 0 fun w _ => (rs w).card * C.wid s w) := by
  have p0 := fl.nonneg
  let part : ℕ → W → X → ℕ := fun _ _ x => F.cls (F.pos x)
  let E : ℕ → ℕ → ℕ × ℕ → W → Prop := fun s j γ w => j = γ.2 ∧ C.Nth s γ.1 w
  let K : ℕ → ℕ → W → ℝ := fun s j w => (rs w).card * (C.sub part s j w).card
  let n : ℕ → ℝ := fun j => (univ.filter fun b => (F.cls b : ℕ) = j).card
  let c : ℕ × ℕ → ℝ := fun γ => (6.03 * n γ.2 + 27) * p
  let ν : ℕ × ℕ → ℝ := fun γ => ∑ s ∈ Ico s0 C.S, ∑ j ∈ range h,
    C.fex P Q part s j fun w _ => if E s j γ w then K s j w else 0
  have K0 : ∀ s j w, 0 ≤ K s j w := fun _ _ _ => by positivity
  have c0 : ∀ γ, 0 ≤ c γ := fun _ => by positivity
  have ν0 : ∀ γ, 0 ≤ ν γ := fun γ => sum_nonneg fun s _ => sum_nonneg fun j _ => sum_nonneg fun b _ =>
    mul_nonneg (by dsimp only; split_ifs; exacts [K0 _ _ _, le_rfl]) (sq_nonneg _)
  have uq : ∀ s j γ γ' w, E s j γ w → E s j γ' w → γ = γ' := fun s j γ γ' w a b =>
    Prod.ext (a.2.2.symm.trans b.2.2) (a.1.symm.trans b.1)
  refine (C.faccumulate P Q part (m := h) (fun _ _ x _ => (F.cls _).2) le (fun _ w Γ => ∃ a ∈ rs w, FF I N tr (rec a) Γ)
    (fun s hs w' w Γ k _ z => kept _ (Nat.lt_succ_of_le (mem_Ico.1 hs).1) w' w k ▸ z) (range L ×ˢ range h) E
    (fun s j γ t lt w' w k => by simp only [E, C.nth_kept s γ.1 t lt w' w k]) (fun s hs j hj w ne => ?_) uq
    (fun s j s' j' γ w a b => ⟨C.nth_once a.2 b.2, a.1.trans b.1.symm⟩) (fun s j w _ => c (0, j) * K s j w)
    (fun _ _ _ _ => mul_nonneg (c0 _) (K0 _ _ _)) (fun _ _ _ _ _ _ => rfl) fun s hs j hj w Γ0 => ?_).trans
    (add_le_add le_rfl ?_)
  · obtain ⟨d', lt, k⟩ := C.nth_cover d (mem_Ico.1 hs).2 (C.sub_wid part ne)
    exact ⟨(d', j), mem_product.2 ⟨mem_range.2 lt, mem_range.2 hj⟩, rfl, k⟩
  · have le : ((C.sub part s j w).card : ℝ) ≤ T := by
      exact_mod_cast (card_filter_le _ _).trans ((C.ask_le s w).trans (le_of_add_le_right (C.wid_le q (mem_Ico.1 hs).2 w)))
    refine (Lk.union (rs w) (Pi := fun a => FF I N tr (rec a)) (a := fun _ => (6.03 * n j + 27) * (C.sub part s j w).card * p)
      (fun _ _ => by positivity) (fun _ _ _ _ z => z) fun a ha => ?_).le (le_of_eq ?_)
    · have := grow_fail (fun x _ => C.u_good s w x) fl ht lk I (rec a) (j := ⟨j, hj⟩) (A := C.sub part s j w)
        (fun x m => Fin.ext (mem_filter.1 m).2) ((mul_le_mul_of_nonneg_right le p0).trans small)
      simp only [Fin.ext_iff, Ncls] at this
      exact this.mono (fun _ _ _ _ z => z) fun Γ z k => z.1 ⟨a, ha, k⟩
    · simp only [sum_const, nsmul_eq_mul, c, K]; congr 1; ring
  · refine le_trans (sum_le_sum (g := fun γ => √(c γ) * √(ν γ)) fun γ _ => le_of_eq ?_)
      ((Real.sum_sqrt_mul_sqrt_le _ c0 ν0).trans ?_)
    · rw [← Real.sqrt_mul (c0 γ)]
      congr 1
      simp only [ν, mul_sum, Core.fex]
      refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
      by_cases e : E s j γ b.1
      · simp only [e, if_true, c, ← e.1]; ring
      · simp [e]
    · rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul (Real.sqrt_le_sqrt (le_of_eq ?_)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have n1 : ∑ j ∈ range h, n j = Fintype.card Pos := by
          simp only [n]
          exact_mod_cast (card_eq_sum_card_fiberwise (f := fun b => (F.cls b : ℕ)) (s := univ) (t := range h)
            fun b _ => mem_range.2 (F.cls b).2).symm
        simp only [c]
        rw [← sum_mul, sum_product]
        simp only [sum_add_distrib, ← mul_sum, n1, sum_const, card_range, nsmul_eq_mul]
        ring
      · simp only [ν]
        rw [sum_comm]
        refine sum_le_sum fun s _ => le_trans ?_ (C.steps_weight P Q part s h (g := fun w => (rs w).card)
          fun _ => Nat.cast_nonneg _)
        rw [sum_comm]
        refine sum_le_sum fun j _ => le_trans ?_ ((C.fex_step P Q part s j (K0 s j)).trans_eq (by
          rw [Core.fex, C.fΨ_zero]))
        simp only [Core.fex]
        rw [sum_comm]
        refine sum_le_sum fun b _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ite_sum_le _ (fun γ => E s j γ b.1) (K0 _ _ _) fun _ _ => uq _ _ _ _ _)
          (sq_nonneg _)

end DepthBound

import Whiteout.Proof.Smoothing.Defs
/-! # Sums over integer vectors by residues -/

namespace Whiteout.Smoothing
open Real Finset Matrix

theorem hasSum_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {s t : ℝ} (hf : HasSum f s)
    (hg : HasSum g t) (h1 : ∀ a, 0 ≤ f a) (h2 : ∀ b, 0 ≤ g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (s * t) :=
  hf.mul hg (Summable.mul_of_nonneg hf.summable hg.summable h1 h2)

theorem hasSum_fin_prod (n : ℕ) : ∀ (g : Fin n → ℤ → ℝ), (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
    HasSum (fun x : Fin n → ℤ => ∏ i, g i (x i)) (∏ i, ∑' m, g i m) := by
  induction n with
  | zero => intro g _ _; simp
  | succ n ih =>
    intro g h0 hs
    have ih' := ih (fun i => g i.succ) (fun i m => h0 _ m) (fun i => hs _)
    have h := hasSum_mul_nonneg (hs 0).hasSum ih' (fun m => h0 0 m)
      (fun x => Finset.prod_nonneg fun i _ => h0 _ _)
    have e : (fun p : ℤ × (Fin n → ℤ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) =
        (fun x : Fin (n + 1) → ℤ => ∏ i, g i (x i)) ∘ (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)) := by
      funext p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e, Equiv.hasSum_iff] at h
    rw [Fin.prod_univ_succ]
    exact h

theorem hasSum_pi_prod {ι : Type*} [Fintype ι] {g : ι → ℤ → ℝ} (h0 : ∀ i n, 0 ≤ g i n)
    (hs : ∀ i, Summable (g i)) :
    HasSum (fun x : ι → ℤ => ∏ i, g i (x i)) (∏ i, ∑' m, g i m) := by
  let e := (Fintype.equivFin ι).symm
  have h := hasSum_fin_prod _ (fun i => g (e i)) (fun i m => h0 _ m) (fun i => hs _)
  rw [e.prod_comp (fun i => ∑' m, g i m)] at h
  refine (Equiv.arrowCongr e (Equiv.refl ℤ)).hasSum_iff.1 ?_
  convert h using 1
  funext x
  simp only [Function.comp]
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

theorem summable_pi_prod {ι : Type*} [Fintype ι] {g : ι → ℤ → ℝ} (h0 : ∀ i n, 0 ≤ g i n)
    (hs : ∀ i, Summable (g i)) : Summable fun x : ι → ℤ => ∏ i, g i (x i) :=
  (hasSum_pi_prod h0 hs).summable
theorem lift_Q_pos : (0 : ℤ) < (Base.Negacyclic.Q : ℤ) := by norm_num [Base.Negacyclic.Q]

def splitEquiv (ι : Type*) : (ι → Base.Negacyclic.Fq) × (ι → ℤ) ≃ (ι → ℤ) where
  toFun p := fun i => (Base.Negacyclic.Q : ℤ) * p.2 i + ((p.1 i).val : ℤ)
  invFun x := (red x, fun i => x i / (Base.Negacyclic.Q : ℤ))
  left_inv p := by
    have hQ := lift_Q_pos
    ext i
    · show (((Base.Negacyclic.Q : ℤ) * p.2 i + ((p.1 i).val : ℤ) : ℤ) : Base.Negacyclic.Fq) = p.1 i
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, zero_add, ZMod.natCast_zmod_val]
    · have h1 : (0 : ℤ) ≤ ((p.1 i).val : ℤ) := by positivity
      have h2 : ((p.1 i).val : ℤ) < (Base.Negacyclic.Q : ℤ) := by exact_mod_cast ZMod.val_lt (p.1 i)
      show ((Base.Negacyclic.Q : ℤ) * p.2 i + ((p.1 i).val : ℤ)) / (Base.Negacyclic.Q : ℤ) = p.2 i
      rw [add_comm, Int.add_mul_ediv_left _ _ hQ.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add]
  right_inv x := by
    funext i
    show (Base.Negacyclic.Q : ℤ) * (x i / (Base.Negacyclic.Q : ℤ)) + ((((x i : ℤ) : Base.Negacyclic.Fq)).val : ℤ) = x i
    rw [ZMod.val_intCast]
    exact Int.mul_ediv_add_emod _ _

theorem red_split {ι : Type*} (p : (ι → Base.Negacyclic.Fq) × (ι → ℤ)) : red (splitEquiv ι p) = p.1 :=
  congrArg Prod.fst ((splitEquiv ι).left_inv p)

theorem lift_summable_res {g : ℤ → ℝ} (hs : Summable g) (b : ℤ) :
    Summable fun k : ℤ => g ((Base.Negacyclic.Q : ℤ) * k + b) :=
  hs.comp_injective fun k k' h => by
    have := add_right_cancel h
    exact mul_left_cancel₀ lift_Q_pos.ne' this

theorem tsum_lift {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℤ → ℝ} (h0 : ∀ i n, 0 ≤ g i n)
    (hs : ∀ i, Summable (g i)) (P : (ι → Base.Negacyclic.Fq) → Prop) [DecidablePred P] :
    (∑' x : ι → ℤ, if P (red x) then ∏ i, g i (x i) else 0) =
      ∑ y : ι → Base.Negacyclic.Fq, if P y then ∏ i, ∑' k : ℤ, g i ((Base.Negacyclic.Q : ℤ) * k + ((y i).val : ℤ)) else 0 := by
  have hsum : Summable fun x : ι → ℤ => if P (red x) then ∏ i, g i (x i) else 0 := by
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (summable_pi_prod h0 hs)
    · split_ifs
      · exact Finset.prod_nonneg fun i _ => h0 _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun i _ => h0 _ _
  rw [← (splitEquiv ι).tsum_eq]
  have hsum' := (splitEquiv ι).summable_iff.2 hsum
  refine (hsum'.tsum_prod).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp, red_split]
  split_ifs with hP
  · exact (hasSum_pi_prod (g := fun i k => g i ((Base.Negacyclic.Q : ℤ) * k + ((y i).val : ℤ)))
      (fun i n => h0 _ _) (fun i => lift_summable_res (hs i) _)).tsum_eq
  · exact tsum_zero

end Whiteout.Smoothing

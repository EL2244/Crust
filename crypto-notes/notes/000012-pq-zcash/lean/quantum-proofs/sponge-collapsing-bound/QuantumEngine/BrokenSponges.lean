import QuantumEngine.SpongePermutationGame
/-! Two attackers with gap 1/2. -/
open Finset Classical Matrix
noncomputable section
namespace QueryEngine.IdealPermModel
variable {b : ℕ} {In Dg : Type} [Fintype In] [Fintype Dg]
def rt : ℂ := ((√2)⁻¹ : ℝ)
theorem rt_sq : rt * rt = 1 / 2 := by
  rw [rt, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]; norm_num
def had : Matrix Bool Bool ℂ := Matrix.of fun a c => if a ∧ c then -rt else rt
theorem had_uni : UniM had := by
  have : hadᴴ = had := by
    ext a c; cases a <;> cases c <;> simp [had, rt]
  rw [UniM, this, and_self]
  ext a c; cases a <;> cases c <;> simp [had, Matrix.mul_apply, rt_sq] <;> norm_num
theorem rt_unit (t : Bits b) : ∑ w, ‖QueryEngine.gr (fun _ : Bool => rt) (fun _ => t) w‖ ^ 2 = 1 := by
  simp [Fintype.sum_prod_type, QueryEngine.gr, apply_ite, rt]
/-- Two branches with one digest and two inputs, which stage 2 brings together. -/
theorem two_branches (H : Equiv.Perm (Bits b) → In → Dg) (𝒮 𝒯 : Run (Bool × Bits b) (Bits b)) (i) (τ : Equiv.Perm (Bits b) → Bool → Bits b)
    (tup : Bool × Bits b → In) (hS : ∀ σ, 𝒮.mat σ 𝒮.q *ᵥ i = QueryEngine.gr (fun _ => rt) (τ σ))
    (hT : ∀ σ c, 𝒯.mat σ 𝒯.q *ᵥ QueryEngine.gr c (τ σ) = QueryEngine.gr (had *ᵥ c) fun _ => 0)
    (same : ∀ σ, H σ (tup (true, τ σ true)) = H σ (tup (false, τ σ false))) (ne : ∀ σ, tup (true, τ σ true) ≠ tup (false, τ σ false)) :
    gap H 𝒮 i (fun w (_ : Fin 1) => tup w) (fun _ _ => True) 𝒯 (fun w => w.1 = false) = 1 / 2 := by
  have k : ∀ (ι : Type) [Fintype ι] (s : Equiv.Perm (Bits b) → Bool × Bits b → ι) (x : ℝ), (∀ σ, ∑ j,
      ‖(if s σ (true, τ σ true) = j then (1 / 2 : ℂ) else 0) + (if s σ (false, τ σ false) = j then 1 / 2 else 0)‖ ^ 2 = x) →
      after (fun σ w => (𝒮.mat σ 𝒮.q *ᵥ i) w) 𝒯 (fun w => w.1 = false) s = x := fun ι _ s x h => by
    have e : ∀ σ j, (fun w => if s σ w = j then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0)
        = QueryEngine.gr (fun β => if s σ (β, τ σ β) = j then rt else 0) (τ σ) := fun σ j => funext fun ⟨β, y⟩ => by
      by_cases c : y = τ σ β <;> simp [hS, QueryEngine.gr, c]
    have g := fun j => prob_gr (fun σ => had *ᵥ fun β => if s σ (β, τ σ β) = j then rt else 0) (fun _ _ => (0 : Bits b)) (· = false)
    simp only [after, e, hT, g]
    simp only [prob, ← sum_div]
    rw [sum_comm, sum_congr rfl fun σ _ => (sum_congr rfl fun j _ => ?_).trans (h σ), sum_const, card_univ, Fintype.card_perm,
      nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
    simp [had, mulVec, dotProduct, rt_sq]
  simp only [gap, if_true]
  rw [k _ _ 1 fun σ => ?_, k _ _ (1 / 2) fun σ => ?_]
  · norm_num [abs_of_nonneg]
  · have n : (fun _ : Fin 1 => tup (true, τ σ true)) ≠ fun _ => tup (false, τ σ false) := fun e => ne σ (congrFun e 0)
    rw [← sum_subset (subset_univ {fun _ => tup (true, τ σ true), fun _ => tup (false, τ σ false)}) fun j _ m => by
      simp only [mem_insert, mem_singleton, not_or] at m
      simp [Ne.symm m.1, Ne.symm m.2], sum_pair n]
    simp [n, n.symm]; norm_num
  · rw [sum_eq_single (fun _ => H σ (tup (false, τ σ false))) (fun j _ m => by simp [same, m.symm]) (by simp)]
    simp [same]; norm_num
theorem known_collision (H : Equiv.Perm (Bits b) → In → Dg) {x y : In} (ne : x ≠ y) (same : ∀ σ, H σ x = H σ y) :
    ∃ (𝒮 𝒯 : Run (Bool × Bits b) (Bits b)) (i : _ → ℂ) (tup : _ → Fin 1 → In) (acc : _ → Prop), 𝒮.q = 0 ∧ 𝒯.q = 0 ∧
      ∑ w, ‖i w‖ ^ 2 = 1 ∧ gap H 𝒮 i tup (fun _ _ => True) 𝒯 acc = 1 / 2 :=
  ⟨.fix _ (pm_uni Function.injective_id), .fix _ (lft_uni had_uni), _, _, _, rfl, rfl, rt_unit 0,
    two_branches H _ _ _ (fun _ _ => 0) (fun w => if w.1 then x else y) (fun _ => pm_gr (fun a => a.2) _ _) (fun _ _ => lft_gr _ _ _)
      (fun σ => by simpa using same σ) fun _ => by simpa using ne⟩
/-- Add π⁻¹ of A to the register, then apply m. -/
def back (A : Bool → Bits b) (m : Matrix Bool Bool ℂ) (h : UniM m) : Run (Bool × Bits b) (Bits b) := XRun.run
  ⟨1, fun i => if i = 0 then pm fun a => a else QueryEngine.lft m, fun i => by
    split_ifs; exacts [pm_uni Function.injective_id, lft_uni h], fun _ => A, fun _ _ => true, fun _ _ => true⟩
theorem back_mat (A m h) (σ : Equiv.Perm (Bits b)) (c τ) : (back A m h).mat σ (back A m h).q *ᵥ QueryEngine.gr c τ
    = QueryEngine.lft m *ᵥ QueryEngine.gr c fun w => τ w + σ.symm (A w) := by
  rw [show (back A m h).mat σ (back A m h).q = _ from XRun.run_mat _ σ]
  simp only [XRun.mat, pm_mul, if_true, if_neg (Nat.succ_ne_zero 0), ← mulVec_mulVec]
  exact congrArg _ (pm_gr _ _ _)
/-- A test that passes wherever the state has weight changes nothing. -/
theorem gap_pass {W : Type} [Fintype W] {k : ℕ} {H : Equiv.Perm (Bits b) → In → Dg} {𝒮 𝒯 : Run W (Bits b)} {i} {tup : W → Fin k → In}
    {ok acc} (h : ∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ok w fun l => H σ (tup w l)) :
    gap H 𝒮 i tup ok 𝒯 acc = gap H 𝒮 i tup (fun _ _ => True) 𝒯 acc := by
  have : ∀ σ w, (if ok w (fun l => H σ (tup w l)) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) = (𝒮.mat σ 𝒮.q *ᵥ i) w := fun σ w =>
    ite_eq_left_iff.2 fun n => by_contra fun z => n (h σ w (Ne.symm z))
  simp only [gap, this, if_true]
theorem open_block {I : Type} (S : Spg (Bits b) I Dg) {x y : Bits b} (ne : x ≠ y) (same : S.cut x = S.cut y) :
    ∃ (𝒮 𝒯 : Run (Bool × Bits b) (Bits b)) (i : _ → ℂ) (tup : _ → Fin 1 → Bits b) (dg : Dg) (acc : _ → Prop), 𝒮.q = 1 ∧ 𝒯.q = 1 ∧
      ∑ w, ‖i w‖ ^ 2 = 1 ∧ (∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ l, S.hash (fun m => [m]) σ (tup w l) = dg) ∧
      ∀ ok : _ → _ → Prop, (∀ w, ok w fun _ => dg) → gap (S.hash fun m => [m]) 𝒮 i tup ok 𝒯 acc = 1 / 2 := by
  have hS : ∀ σ, (back (fun β => if β then x else y) _ (pm_uni Function.injective_id)).mat σ 1 *ᵥ QueryEngine.gr (fun _ => rt) (fun _ => 0)
      = QueryEngine.gr (fun _ => rt) fun β => σ.symm (if β then x else y) := fun σ => by
    refine (back_mat _ _ _ σ _ _).trans (funext fun ⟨β, a⟩ => ?_)
    cases β <;> simp [QueryEngine.lft, pm, mulVec, dotProduct, Fintype.sum_prod_type, QueryEngine.gr]
  have pre : ∀ σ (w : Bool × Bits b), QueryEngine.gr (fun _ => rt) (fun β => σ.symm (if β then x else y)) w ≠ 0 →
      S.hash (fun m => [m]) σ (w.2 - S.v0) = S.cut y := fun σ ⟨β, a⟩ z => by
    obtain rfl : a = σ.symm (if β then x else y) := by_contra fun c => z (by simp [QueryEngine.gr, c])
    cases β <;> simp [Spg.hash, Spg.chain, Spg.en, same]
  refine ⟨back (fun β => if β then x else y) _ (pm_uni Function.injective_id), back (fun β => if β then x else y) _ had_uni, _,
    fun w _ => w.2 - S.v0, S.cut y, _, rfl, rfl, rt_unit 0, fun σ w z _ => pre σ w (hS σ ▸ z), fun ok h => (gap_pass fun σ w z => ?_).trans
      (two_branches (S.hash fun m => [m]) _ _ _ (fun σ β => σ.symm (if β then x else y)) (fun w => w.2 - S.v0) hS (fun σ c => ?_)
      (fun σ => by simpa [Spg.hash, Spg.chain, Spg.en] using same) fun σ => by simpa using ne)⟩
  · rw [pre σ w (hS σ ▸ z)]; exact h w
  · rw [back_mat]
    simp only [show ∀ x : Bits b, x + x = 0 from fun x => funext fun _ => CharTwo.add_self_eq_zero _, lft_gr]
theorem no_capacity {s : ℕ} (ec : Fin 0 ↪ Fin b) (es : Fin s ↪ Fin b) (hs : s < b) (v0 : Bits b) :
    (bitSpg ec es v0 1).Pad (fun m => [m]) ∧
    ∃ (𝒮 𝒯 : Run (Bool × Bits b) (Bits b)) (i : _ → ℂ) (tup : _ → Fin 1 → Bits b) (dg : Bits s) (acc : _ → Prop),
      𝒮.q = 1 ∧ 𝒯.q = 1 ∧ ∑ w, ‖i w‖ ^ 2 = 1 ∧
      (∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ l, (bitSpg ec es v0 1).hash (fun m => [m]) σ (tup w l) = dg) ∧
      ∀ ok : _ → _ → Prop, (∀ w, ok w fun _ => dg) → gap ((bitSpg ec es v0 1).hash fun m => [m]) 𝒮 i tup ok 𝒯 acc = 1 / 2 := by
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, es i ≠ j := by
    by_contra h; push Not at h
    exact absurd (Fintype.card_le_of_surjective es h) (by simpa using hs)
  exact ⟨(bit_ok ec es v0 1).2 _ (fun _ _ h => List.singleton_injective h) fun x => ⟨by simp, le_rfl, fun _ _ i => i.elim0⟩,
    open_block _ (x := Pi.single j 1) (y := 0) (fun h => by simpa using congrFun h j) (funext fun i => by simp [bitSpg, hj i])⟩
end QueryEngine.IdealPermModel

import Pingo.Game.Inner.Masking.Power
import Pingo.Game.Inner.Masking.Frame
import Pingo.Masks.Main

/-! # Pingo: one call that masks values

The call reads rows that no earlier call has read. In the first game each answer is a shift, plus the kept piece of its row, plus a
value that reads the other pieces. In the second game a draw from the majorant stands for the shift and the kept piece. -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}

/-- The piece that a cell gives. -/
def pieceOf (x : Masked Γ) (b : Fin 256 → Bool) : ℤ := Masks.read (x.size + 43) (Masks.fill b) 0
theorem map_pieceOf (x : Masked Γ) : (unif (Fin 256 → Bool)).map (pieceOf x) = Masks.piece (x.size + 43) := by
  have : x.size ≤ 63 := by
    rcases x with _ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
    · simp [Masked.size, kappaSize]
    · cases e <;> simp [Masked.size, Leaf.size]
    · cases e <;> simp only [Masked.size, Later.size] <;> first | omega | (split_ifs <;> omega)
  rw [← Masks.anywhere 256 _ 0 (by unfold Masks.width; omega), Masks.fair, Functor.map_map]
  rfl

/-- The rows of `W` on `U`, and those of `Z` elsewhere. -/
def mix (U : Set (Masked Γ)) (W Z : Rows Γ) : Rows Γ := fun x => if x ∈ U then W x else Z x
theorem mix_mem {U : Set (Masked Γ)} {x} (h : x ∈ U) (W Z : Rows Γ) : mix U W Z x = W x := if_pos h
theorem mix_notMem {U : Set (Masked Γ)} {x} (h : x ∉ U) (W Z : Rows Γ) : mix U W Z x = Z x := if_neg h

section
variable {ι : Type} [Fintype ι] {name : ι → Masked Γ} {U : Set (Masked Γ)}

omit [Fintype ι] in
/-- The rows that neither an earlier call nor this one reads are drawn afresh. -/
theorem mean_afresh (W : Rows Γ) (f : (ι → Spot Γ → Fin 256 → Bool) → Rows Γ → ℝ≥0∞) :
    mean (unif (Rows Γ)) (fun Z => f (fun e => Z (name e)) (mix U W Z)) = mean (unif (Rows Γ)) fun Z =>
      mean (unif (Rows Γ)) fun Z' => f (fun e => Z (name e)) (mix (U ∪ Set.range name) (mix U W Z) Z') := by
  let V := U ∪ Set.range name
  have := mean_swap (fun y : Rows Γ × Rows Γ => (mix V y.1 y.2, mix V y.2 y.1))
    (fun y => Prod.ext (funext fun x => by by_cases h : x ∈ V <;> simp [mix, h]) (funext fun x => by by_cases h : x ∈ V <;> simp [mix, h]))
    fun y => f (fun e => y.1 (name e)) (mix U W y.1)
  simp only [mean_const] at this
  rw [← this]
  refine congrArg _ (funext fun Z => congrArg _ (funext fun Z' => ?_))
  congr 1
  · exact funext fun e => mix_mem (.inr ⟨e, rfl⟩) ..
  · funext x
    by_cases h : x ∈ U
    · simp [mix, h]
    · by_cases h' : x ∈ Set.range name <;> simp [mix, V, h, h', -Set.mem_range]

/-- The rows with new values at the place `u` of the named rows. -/
def setAt (name : ι → Masked Γ) (u : Spot Γ) (Z : Rows Γ) (b : ι → Fin 256 → Bool) : Rows Γ :=
  extend name (fun e => update (Z (name e)) u (b e)) Z
theorem mean_setAt (inj : Injective name) (u : Spot Γ) (f : Rows Γ → Rows Γ → ℝ≥0∞) :
    mean (unif (Rows Γ)) (fun Z => mean (unif (ι → Fin 256 → Bool)) fun b => f Z (setAt name u Z b)) =
      mean (unif (Rows Γ)) fun Z => mean (unif (ι → Fin 256 → Bool)) fun b => f (setAt name u Z b) Z := by
  have back (Z : Rows Γ) (b) : setAt name u (setAt name u Z b) (fun e => Z (name e) u) = Z := funext fun x => by
    by_cases h : ∃ e, name e = x
    · obtain ⟨e, rfl⟩ := h; simp [setAt, inj.extend_apply]
    · simp [setAt, extend_apply' _ _ _ h]
  rw [← mean_swap (fun y : Rows Γ × (ι → Fin 256 → Bool) => (setAt name u y.1 y.2, fun e => y.1 (name e) u))
    (fun y => Prod.ext (back ..) (funext fun e => by simp [setAt, inj.extend_apply])) fun y => f y.1 (setAt name u y.1 y.2)]
  simp only [back]

theorem masked_step (inj : Injective name) (fresh : ∀ e, name e ∉ U) (u : Spot Γ) (D : ι → ℤ)
    (oth : ι → (Spot Γ → Fin 256 → Bool) → ℤ) (hoth : ∀ e ρ b, oth e (update ρ u b) = oth e ρ) {a Λ : ℝ} (a2 : 2 ≤ a)
    (a12 : a ≤ 2 ^ 12) (hD : ∀ e, |D e| ≤ 2 ^ ((name e).size + 4))
    (hΛ : ∑ e, (a * (0.51 * Masks.J * ((D e : ℝ) ^ 2 / 4 ^ (name e).size / 4 ^ 43)) + 2 ^ (-86.9 : ℝ)) ≤ Λ)
    (Z₁ Z₂ : Rows Γ) (F G : (ι → ℤ) → Rows Γ → ℝ≥0∞) (c : ℝ≥0∞)
    (ih : ∀ (W₁ W₂ : Rows Γ) y, (∀ x ∈ U, W₁ x = Z₁ x) →
      (y = fun e => D e + (oth e (W₁ (name e)) + pieceOf (name e) (W₁ (name e) u))) →
      mean (unif (Rows Γ)) (fun Z => F y (mix (U ∪ Set.range name) W₁ Z)) ≤
        c * mean (unif (Rows Γ)) (fun Z => G y (mix (U ∪ Set.range name) W₂ Z)) ^ (1 - 1 / a)) :
    mean (unif (Rows Γ)) (fun Z => F (fun e => D e + (oth e (Z (name e)) + pieceOf (name e) (Z (name e) u))) (mix U Z₁ Z)) ≤
      .ofReal (exp Λ) * c * mean (unif (Rows Γ)) (fun Z => mean (Subgaussian.pi fun e =>
        (oth e (Z (name e)) + ·) <$> Masks.bar ((name e).size + 43)) fun y => G y (mix U Z₂ Z)) ^ (1 - 1 / a) := by
  have h0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one] <;> linarith
  have h1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [mean_afresh (name := name) Z₁ fun ρ W => F (fun e => D e + (oth e (ρ e) + pieceOf (name e) (ρ e u))) W,
    mean_afresh (name := name) Z₂ fun ρ W => mean (Subgaussian.pi fun e =>
      (oth e (ρ e) + ·) <$> Masks.bar ((name e).size + 43)) fun y => G y W]
  let G' (y) (W : Rows Γ) := mean (unif (Rows Γ)) fun Z => G y (mix (U ∪ Set.range name) W Z)
  let out (Z : Rows Γ) (e) := D e + (oth e (Z (name e)) + pieceOf (name e) (Z (name e) u))
  calc _ ≤ mean (unif (Rows Γ)) fun Z => mean (unif (ι → Fin 256 → Bool)) fun b =>
          c * G' (out Z) (mix U Z₂ (setAt name u Z b)) ^ (1 - 1 / a) :=
        mean_mono _ fun Z _ => le_mean _ fun b _ => ih _ _ _ (fun x h => mix_mem h ..)
          (funext fun e => by rw [mix_notMem (fresh e)])
    _ = _ := mean_setAt inj u fun Z W => c * G' (out Z) (mix U Z₂ W) ^ (1 - 1 / a)
    _ ≤ _ := mean_pow _ h0 h1 fun Z _ => ?_
  rw [mean_comm]
  have e : (unif (ι → Fin 256 → Bool)).map (fun b => out (setAt name u Z b)) = Subgaussian.pi fun e =>
      (oth e (Z (name e)) + ·) <$> Masks.shift (D e) (Masks.piece ((name e).size + 43)) := by
    simp only [Masks.shift, ← map_pieceOf, PMF.monad_map_eq_map, PMF.map_comp]
    rw [Subgaussian.pi_map, ← Masks.Proof.unif_pi]
    congr 1; funext b e
    simp only [out, setAt, inj.extend_apply, hoth, update_self, comp]; ring
  rw [← mean_map _ (fun b => out (setAt name u Z b)) fun y => c * G' y (mix U Z₂ Z) ^ (1 - 1 / a), e]
  refine mean_pow_renyi (by linarith) ?_ fun _ => le_rfl
  rw [renyi_pi (by linarith)]
  refine (prod_le_prod' fun e _ => (renyi_map (by linarith) ..).trans
    (Masks.moment _ _ a (by omega) (Masks.Proof.near_of_le (hD e)) a2 a12)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hΛ (by linarith))))
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [pow_add]; ring
end

/-- Draws for each index, under any host. -/
theorem lawWith_every {Q ι β σ : Type} {R : Q → Type} [Fintype ι] {h : (x : Q) → σ → PMF (R x × σ)} {f : ι → Common.Prog Q R β}
    {p : ι → PMF β} (e : ∀ i s, lawWith h (f i) s = (p i).map (·, s)) (s : σ) :
    lawWith h (every f) s = (Subgaussian.pi p).map (·, s) := by
  have each (n : ℕ) (g : Fin n → ι) : lawWith h (each n fun i => f (g i)) s = (each n fun i => p (g i)).map (·, s) := by
    induction n with
    | zero => exact (PMF.pure_map (·, s) _).symm
    | succ n ih =>
      rw [each_succ, each_succ, lawWith_seq, e, PMF.bind_map]
      simp only [comp_def, lawWith_seq, ih, PMF.bind_map, lawWith_pure]
      exact ext_mean fun φ => by simp
  rw [every, lawWith_map, each, PMF.map_comp, ← Subgaussian.pi_eq_each]
  show PMF.map ((·, s) ∘ (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl β))) _ = _
  rw [← PMF.map_comp]
  congr 1; ext y
  rw [Subgaussian.map_equiv_apply, Subgaussian.pi_apply, Subgaussian.pi_apply, ← (Fintype.equivFin ι).symm.prod_comp]
  rfl
theorem mean_every {Q ι β σ : Type} {R : Q → Type} [Fintype ι] (h : (x : Q) → σ → PMF (R x × σ)) (p : ι → PMF β) (s : σ) (φ) :
    mean (lawWith h (every fun e => sample (p e)) s) φ = mean (Subgaussian.pi p) fun y => φ (y, s) := by
  rw [lawWith_every (p := p) fun _ _ => rfl, mean_map]
theorem mean_every_map {Q ι β σ : Type} {R : Q → Type} [Fintype ι] (h : (x : Q) → σ → PMF (R x × σ)) (p : ι → PMF β) (g : ι → β → β)
    (s : σ) (φ) : mean (lawWith h (every fun e => g e <$> sample (p e)) s) φ =
      mean (Subgaussian.pi p) fun y => φ (fun e => g e (y e), s) := by
  rw [lawWith_every (p := fun e => (p e).map (g e)) fun _ _ => by rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl,
    Subgaussian.pi_map, mean_map, mean_map]
end Pingo.Game.Masking

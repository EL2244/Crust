import LargeFew.Proof.Wire.Sampled.Early
import LargeTables.Proof.Signer.Sampled.Chains
import LargeTables.Proof.Wire.Numbers
import MoulinCores.Proof.Join.Figures

/-! # The sampler and the start, on messages -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Function Classical Finset Ends Sampling
open MoulinTables (Shares Shift Row)
open MoulinCores (Costs costs_iff bits)
open MoulinCores.Wire.Relay (mean_aside byG fixed_true)
open LargeTables (Under)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α W : Type} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ}

theorem fixed_shown (ν) (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (gameShown ν C C' Cs Q start A) True =
    mean start fun y => mean (lawWith (late g C C' Cs Q y.1 ν) (A y.2) (({}, fun _ => none), fun _ => none)) fun r => last g y.1 r.1 r.2.1.1.book := by
  let H (key : Key) : (x : Bytes ⊕ Move R) → Stand R → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Stand R)
    | .inl z, D => (·, D) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, D => moveBy ν C C' Cs Q key x D
  have e : gameShown ν C C' Cs Q start A = (do
      let y ← sample start; let r ← aside Table.law ((A y.2).serve (H y.1) ({}, fun _ => none)); won y.1 r.1 r.2.1.book) := by
    unfold gameShown
    exact congrArg _ (funext fun y => congrArg₂ _ (by congr 2) rfl)
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun y _ => ?_
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve]
  have := lawWith_abs (h := late g C C' Cs Q y.1 ν) (fun w : Stand R × Cells R => (w.1, w.2, ()))
    (h' := under (MoulinCores.Wire.Relay.both Table.law (byG g)) (H y.1)) (fun x w => by
      rcases x with x | x
      · simp only [late, under, wiredBy, H, lawWith_hashed, hashed, via_map, via_call, map_pure, lawWith_pure, PMF.pure_map]
      · simp only [late, under, wiredBy, H, lawWith_hashed, PMF.map_comp]; rfl) (A y.2) (({}, fun _ => none), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  exact mean_congr _ fun r _ => by rw [last, fixed_true]
theorem calls_moving (μ) (A : Player R α) {o : Bytes ⊕ Move R → Bool} (ho : ∀ a x y y', o (.inr (.hand a x y)) = o (.inr (.hand a x y'))) {n}
    (h : Law.Calls o A n) : Law.Calls o (A.via (relay μ)) n := by
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | hand a x y => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
theorem shows : Shows := by
  intro p R W C C' Cs Q ν μ F F₀ start fake A fine h h₀
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (LargeTables.Signer.Sampling.Under.one_le h))
  have F1 : 0 ≤ F₀ := zero_le_one.trans (ENNReal.one_le_ofReal.1 h₀.one_le)
  refine ⟨?_, fun _ _ _ _ _ c => by
    rw [moving_eq]
    exact ⟨calls_moving μ _ (fun _ _ _ _ => rfl) fun w _ => (c w).1, calls_moving μ _ (fun _ _ _ _ => rfl) fun w _ => (c w).2.1,
      calls_moving μ _ (fun _ _ _ _ => rfl) fun w _ => (c w).2.2.1, calls_moving μ _ (fun _ _ _ _ => rfl) fun w _ => (c w).2.2.2.1,
      calls_moving μ _ (fun _ _ _ _ => rfl) fun w _ => (c w).2.2.2.2⟩⟩
  have z := Whole.lift (fun _ : Bytes => unif Out) (gameShown ν C C' Cs Q start A) (game C C' Cs Q (moving μ (sample fake >>= A))) (pure False) (pure False)
    (.ofReal F₀ * .ofReal F ^ (Q * p.N)) 0 fun g => by
    refine le_trans ?_ ((mul_le_mul_right (le_self_add.trans le_self_add) _).trans le_self_add)
    rw [fixed_shown, fixed_game, mul_assoc]
    refine (h₀.mean_le _).trans (mul_le_mul_right ?_ _)
    rw [← mean_mul, show ∀ φ, mean (LargeTables.beside fake) φ = mean (ideal Stock.key) fun k => mean fake fun w => φ (k, w) from fun φ => by
      simp only [LargeTables.beside, bind, pure, mean_bind, mean_pure]]
    refine mean_mono _ fun key _ => ?_
    have e : score (wired g C C' Cs Q key) {} (moving μ (sample fake >>= A)) (fun y D => last g key y D.book) =
        mean fake fun w => score (wired g C C' Cs Q key) {} (moving μ (A w)) fun y D => last g key y D.book := by
      simp only [score, moving_eq, via_bind, via_sample, mean_lawWith_sample_seq]
    rw [e, ← mean_mul]
    refine mean_mono _ fun w _ => (late_ratio (ν' := blurred p μ) h fine.ok (A w) _ .first _).trans ?_
    rw [room_first]
    refine mul_le_mul_right ((late_mid (φ := fun y D => last g key y D.book) (A w) fun _ _ => last_le ..).trans ?_) _
    rw [mid_early (A w) fun y D => last g key y D.book]
    exact early_le (φ := fun y D => last g key y D.book) fine (A w) (fun _ _ => last_le ..) fun _ _ _ _ _ => rfl
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero] at z
  simp only [← law_eq_lazy] at z
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (PMF.apply_ne_top _ _)) z
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal F1, ENNReal.toReal_ofReal F0] at this
theorem numbersShown_of (b : UnforgeableOnMessages) : NumbersShown := by
  intro p R d W C C' Cs Q F₀ start fake A h g m u k a fine fit dev hQ h₀ calls
  have wide := LargeTables.Wire.three_le_dev fine.ok.base
  obtain ⟨x, y⟩ := shows p R W C C' Cs Q _ _ _ F₀ start fake A fine (dev ▸ LargeTables.Signer.noise d fit (dev ▸ wide.1) (dev ▸ wide.2)) h₀
  refine x.trans ?_
  rw [← Real.exp_nat_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (b p R C C' Cs Q _ h g m u k a fine hQ (y h g m u k calls)).2
    (mul_nonneg (zero_le_one.trans (ENNReal.one_le_ofReal.1 h₀.one_le)) (Real.exp_pos _).le)

end LargeFew.Wire

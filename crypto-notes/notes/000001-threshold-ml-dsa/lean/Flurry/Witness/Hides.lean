import Flurry.Witness.JoinPlay
import Flurry.Proof.SetupHash
/-! # The key under one label hides the key under another -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Function Setup Strong
open scoped ENNReal
variable {G : Setting} (h h' : Bytes) (i i' j : Party G) (A : PairKey → Prog (Bytes ⊕ GIn G) (Low G) PairKey)

def guessing : Prog (Spot G) (Wide G) Bool := do
  let k ← call (R := Wide G) (.inl (.inr (h', i', j))); let x ← (A k).via route
  let y : PairKey ← call (R := Wide G) (.inl (.inr (h, i, j))); pure (decide (x = y))
theorem guessing_at (γ : (z : Spot G) → Wide G z) : mean (fixed γ (guessing h h' i i' j A)) (fun b => ind (b = true)) =
    mean (fixed (glue γ) (A (γ (.inl (.inr (h', i', j)))))) fun x => ind (x = γ (.inl (.inr (h, i, j)))) := by
  show mean (fixed γ ((A _).via route >>= _)) _ = _
  rw [fx_bind, fixed_via (fixed_route γ), mean_bind]
  exact congrArg _ (funext fun x => (mean_pure _ _).trans (by simp))
theorem hides : Hides := fun G h h' i i' j => ⟨pr_one fun g _ => rfl, fun A q hq ne => by
  have cnt {X : Type} (z : X ⊕ (Bytes ⊕ GIn G)) : Countable (Two (fun _ => PairKey) (Low G) z) := by cases z <;> infer_instance
  have calls : Law.Calls named (guessing h h' i i' j A) q := ⟨Nat.zero_le _, fun k => calls_add (b := 0) (p := (A k).via route)
    (calls_via (o := fun _ => true) (o' := named) route (fun z => by
      rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩) (hq k))
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have k := Hashed.near (H := Unit) (fun _ => ()) lowLaw (guessing h h' i i' j A) _
    ((Hop.rulesMeet _ _ _ _ _).1 _ q fun _ => Count.aside_calls _ calls).1
  have card : (Fintype.card PairKey : ℝ≥0∞) = 2 ^ 256 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  have card' : (Fintype.card PairKey : ℝ) = 2 ^ 256 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  simp only [card', ← mean_ind_eq] at k
  have fin {a b p : ℝ} (n : Near a b 0 ((((1 : ℕ) : ℝ) * q + (0 : ℕ)) * (1 / 2 ^ 256))) (l : p ≤ a) (b0 : 0 ≤ b) (r : b ≤ 1 / 2 ^ 256) :
      p ≤ (q + 1) / 2 ^ 256 := by
    have := (Real.sqrt_le_sqrt_iff (add_nonneg b0 (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (by norm_num)))).1 (n.trans_eq (add_zero _))
    push_cast at this
    rw [add_div, div_eq_mul_one_div]; linarith
  refine fin k ?_ ENNReal.toReal_nonneg ?_
  · rw [guessed, Pr_low, ← lazy_spot id injective_id, ← mean_ind_true]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
      ((lazy_drawn _ _ _ _ _ _).1 fun γ => le_of_eq ?_)
    let g : Ora G := fun z => back id z (γ (spot id z))
    let γ' (t : Unit → PairKey) : (z : Spot G) → Wide G z := fun
      | .inl (.inl p) => γ (.inl p) | .inl (.inr x) => γ (.inl (t (), x)) | .inr z => γ (.inr z)
    have e1 (t) : glue (γ' t) = g := funext fun z => by rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
    have e2 (t) : fixed γ ((guessing h h' i i' j A).via (PairHide.under (Hashed.real (fun _ => ()) t))) =
        fixed (γ' t) (guessing h h' i i' j A) := fixed_via (by rintro ((_ | _) | _) <;> rfl) _
    simp only [e2, guessing_at, e1]
    rw [fixed_via (g' := g) (fun _ => rfl), fx_bind, fx_sample, mean_bind, ← mean_unif_congr (Equiv.funUnique Unit PairKey)]
    refine congrArg _ (funext fun t => ?_)
    show mean (fixed g (A _ >>= _)) _ = _
    rw [fx_bind, mean_bind]
    exact congrArg _ (funext fun x => mean_pure _ _)
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun t _ => ?_)
    let turn (u : PairKey) : (z : Spot G) → Wide G z → Wide G z := fun
      | .inl (.inr x), y => if x = (h, i, j) then (show PairKey from y) + u else y | .inl (.inl _), y => y | .inr _, y => y
    let X := (guessing h h' i i' j A).via (PairHide.under (Hashed.moved (fun _ => ()) t))
    let ν : (z : Spot G) → PMF (Wide G z) := Common.laws (fun _ => unif PairKey) lowLaw
    let P (u : PairKey) : Prog (Spot G) (Wide G) Bool := X.via fun z => turn u z <$> call z
    have e (u) : lazy ν (P u) (fun _ => none) = lazy ν X fun _ => none :=
      Hop.tables.1 _ _ _ (Wide G) (Wide G) ν ν id (turn u) X injective_id (by
        rintro ((_ | x) | _)
        · exact PMF.map_id _
        · by_cases c : x = (h, i, j)
          · simp only [turn, id, if_pos c]; exact Hashed.unif_add u
          · simp only [turn, id, if_neg c]; exact PMF.map_id _
        · exact PMF.map_id _)
    have b := (lazy_drawn ν (unif PairKey) (pure ()) P (fun _ => ENNReal.ofReal (1 / 2 ^ 256)) fun a => ind (a = true)).2 fun γ => by
      let γ' (u : PairKey) : (z : Spot G) → Wide G z := fun
        | .inl (.inl p) => γ (.inl (.inl p)) | .inl (.inr x) => (show PairKey from turn u _ (γ (.inl (.inr x)))) + t ()
        | .inr z => γ (.inr z)
      have e1 (u) : glue (γ' u) = glue γ := funext fun z => by rcases z with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
      have e2 (u) : fixed γ (P u) = fixed (γ' u) (guessing h h' i i' j A) := by
        simp only [P, X, via_via]; exact fixed_via (by rintro ((_ | _) | _) <;> rfl) _
      have ne' : (h', i', j) ≠ (h, i, j) := fun c => ne (by cases c; exact ⟨rfl, rfl⟩)
      simp only [e2, guessing_at, e1, γ', turn, if_neg ne', if_true]
      rw [mean_comm]
      refine (mean_le _ fun x _ => ?_).trans (Eq.ge (mean_pure _ _))
      let y : PairKey := γ (.inl (.inr (h, i, j)))
      refine le_trans (mean_mono _ fun u _ => ind_mono (p' := u = -y + (x - t ())) fun c => ?_) ?_
      · rw [show x = y + u + t () from c]; abel
      rw [mean_ind_eq, unif, PMF.uniformOfFintype_apply, card, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      simp
    simp only [e, mean_const] at b
    exact b⟩
end Flurry.Wit

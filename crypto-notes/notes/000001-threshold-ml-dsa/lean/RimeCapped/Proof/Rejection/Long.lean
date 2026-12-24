import RimeCapped.Proof.Rejection.Potential
import RimeCapped.Proof.Rejection.Local
import RimeCapped.Proof.Rejection.Signer
/-! # The chance of a shift over ν_Z -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {L : Reads ρ}

/-- A bound on the chance that the attempt still meets a long shift. -/
def ahead (A : Mat) (G : Places ρ.m → ℝ≥0∞) : Option (Rec ρ) → ℝ≥0∞
  | some ⟨_, base, keys, l, .drawn⟩ => choices A G base keys l
  | some ⟨_, _, _, _, .kept _ I⟩ => G I
  | _ => 0
theorem falls_long {δ : ℝ≥0∞}
    (h : ∀ base, mean L.index (fun k => mean (unif ρ.Keys) fun keys => choices A (longRate g x) base keys (low k)) ≤ δ) :
    Falls κ A g x L fun b a _ _ v => ind b + (ρ.Qa - a : ℕ) * δ + ahead A (longRate g x) v where
  gone _ _ _ _ _ := add_le_add_right zero_le _
  dropped _ _ _ _ _ _ _ _ _ := le_rfl
  draw b a _ _ ℓ base ha := by
    have e : ((ρ.Qa - a : ℕ) : ℝ≥0∞) = (ρ.Qa - (a + 1) : ℕ) + 1 := by rw [← Nat.cast_add_one]; congr 1; omega
    simp only [ahead, mean_add, mean_const]
    rw [e, add_mul, one_mul, add_zero, ← add_assoc]
    exact add_le_add_right (h base) _
  refine _ _ _ _ _ _ _ _ _ _ hI := add_le_add_right (le_choices A (longRate g x) hI) _
  reveal b a _ _ _ _ _ _ _ I _ _ := by
    refine le_trans (mean_mono (g' := fun o => ind b + (ρ.Qa - a : ℕ) * δ + ind (ρ.Over x (ρ.level ρ.Z) (I, chal g o))) _ fun o _ => ?_)
      (by rw [mean_add, mean_const]; rfl)
    split_ifs with c
    · simp only [ahead, ind_pos c, ind_pos trivial, add_zero]
      rw [add_comm]; exact add_le_add_left le_add_self _
    · exact add_le_add_right zero_le _
  flag _ _ _ _ _ _ _ _ _ _ _ _ _ := mean_le _ fun f _ => by cases f <;> exact le_rfl
  release _ _ _ _ _ _ _ _ _ _ _ _ := le_rfl
theorem offers_nonneg (ρ : Row) : 0 ≤ offers ρ := by unfold offers; positivity
theorem e1_le (F : Fit ρ κ) : κ.e1 ≤ 3 / 2 := by
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := F.smoothing
  have : (1 / 2 ^ 30 : ℝ) ≤ 1 / 8 := by norm_num
  rw [Choice.e1, div_le_iff₀ (by linarith)]; linarith

theorem longBound_of (h : Readings) (h' : Offers) (h'' : Levels) : LongBound := by
  intro ρ κ F A G g x bal key accept B
  have o := offers_nonneg ρ
  have t : 0 ≤ topRate ρ := by unfold topRate meanRate; positivity
  have fall := falls_long (κ := κ) (A := A) (g := g) (x := x) (L := exactReads A x accept) (δ := .ofReal (2 * offers ρ * topRate ρ)) fun base => by
    refine (((signer_of h F G).index x accept).1.mean_le _).trans ?_
    refine (mul_le_mul_right ((mean_choices A h' _ base).trans (mul_le_mul_right (h'' ρ κ F g x bal key).1 _)) _).trans ?_
    have := one_le_e1 F; have := e1_le F
    rw [← ENNReal.ofReal_mul o, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.e1 * (1 + 1 / 2 ^ 74) * (offers ρ * topRate ρ) := by ring
      _ ≤ 3 / 2 * (4 / 3) * (offers ρ * topRate ρ) := by gcongr; norm_num
      _ = _ := by ring
  have := atOne_sum (touch := touch) (step := step κ A g x (exactReads A x accept).engine)
    (fun t => ind t.long + (ρ.Qa - t.books.att : ℕ) * .ofReal (2 * offers ρ * topRate ρ)) (fun u => ahead A (longRate g x) (u.map Prod.fst)) rfl
    fall.step B (start g)
  refine ((mean_mono _ fun r _ => le_self_add).trans this).trans (le_of_eq ?_)
  rw [show (start g : Shared ρ).long = False from rfl, ind_neg not_false, zero_add, overTerm,
    show (2 * ρ.Qa * offers ρ * topRate ρ : ℝ) = ρ.Qa * (2 * offers ρ * topRate ρ) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  rfl
end RimeCapped.Reject

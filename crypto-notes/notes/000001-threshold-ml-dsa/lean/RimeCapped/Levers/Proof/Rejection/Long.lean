import RimeCapped.Levers.Proof.Rejection.Potential
import RimeCapped.Levers.Proof.Rejection.Levels
/-! # The chance of a shift over ν_Z -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {L : Reads ρ}

/-- A value times g/k. -/
def steered (G : ρ.Places → ℝ≥0∞) (I : ρ.Places) : ℝ≥0∞ := .ofReal (ρ.g / ρ.k) * G I
theorem sum_steered (G : ρ.Places → ℝ≥0∞) :
    (∑ I, steered G I) / Fintype.card ρ.Places = .ofReal (ρ.g / ρ.k) * ((∑ I, G I) / Fintype.card ρ.Places) := by
  simp only [steered, ← mul_sum, mul_div_assoc]
/-- A bound on the chance that the attempt still meets a long shift. -/
def ahead (G : ρ.Places → ℝ≥0∞) : Option (Rec ρ) → ℝ≥0∞
  | some ⟨_, base, keys, l, .drawn⟩ => choices G base keys l
  | some ⟨_, _, _, _, .kept _ I⟩ => G I
  | _ => 0
theorem falls_long (h0 : ∃ o, ρ.Fits (chal g o)) {δ : ℝ≥0∞}
    (h : ∀ base, mean L.index (fun k => mean (unif ρ.Keys) fun keys => choices (steered (longRate g x)) base keys (low k)) ≤ δ) :
    Falls κ g x L fun b a _ _ v => ind b + (ρ.Qa - a : ℕ) * δ + ahead (steered (longRate g x)) v where
  gone _ _ _ _ _ := add_le_add_right zero_le _
  dropped _ _ _ _ _ _ _ _ _ := le_rfl
  draw b a _ _ ℓ base ha := by
    have e : ((ρ.Qa - a : ℕ) : ℝ≥0∞) = (ρ.Qa - (a + 1) : ℕ) + 1 := by rw [← Nat.cast_add_one]; congr 1; omega
    simp only [ahead, mean_add, mean_const]
    rw [e, add_mul, one_mul, add_zero, ← add_assoc]
    exact add_le_add_right (h base) _
  refine _ _ _ _ _ _ _ _ _ _ _ hI := add_le_add_right (le_choices (steered (longRate g x)) hI) _
  reveal b a _ _ _ _ _ _ _ I _ _ sc := by
    refine le_trans (mean_mono (g' := fun d => ind b + (ρ.Qa - a : ℕ) * δ + (pick (chal g ∘ d.1) (sc (chal g ∘ d.1)) d.2).elim 0 fun n =>
      ind (ρ.Over x (ρ.level ρ.Z) (I, chal g (d.1 n) - ρ.fixed))) _ fun d _ => ?_) ?_
    · generalize pick _ _ _ = z
      rcases z with _ | n
      · exact le_rfl
      simp only [Option.elim_some]
      split_ifs with c
      · simp only [ahead, ind_pos c, ind_pos trivial, add_zero]
        rw [add_comm]; exact add_le_add_left le_add_self _
      · exact add_le_add_right zero_le _
    · rw [mean_add, mean_const]
      exact add_le_add_right (mean_pick h0 sc fun o => ind (ρ.Over x (ρ.level ρ.Z) (I, chal g o - ρ.fixed))) _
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
  have fall := falls_long (κ := κ) (g := g) (x := x) (L := exactReads A x accept) (exists_fit F bal)
    (δ := .ofReal (ρ.g * (2 * offers ρ * topRate ρ))) fun base => by
    refine (((signer_of h F G).index x accept).1.mean_le _).trans ?_
    refine (mul_le_mul_right ((mean_choices h' _ base).trans (mul_le_mul_right ((sum_steered _).trans_le
      (mul_le_mul_right (h'' ρ κ F g x bal key).1 _)) _)) _).trans ?_
    have := one_le_e1 F; have := e1_le F
    have k : (ρ.g / ρ.k : ℝ) ≤ ρ.g := div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 ρ.k.pos)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul o, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.e1 * (1 + 1 / 2 ^ 72) * (ρ.g / ρ.k) * (offers ρ * topRate ρ) := by ring
      _ ≤ 3 / 2 * (4 / 3) * ρ.g * (offers ρ * topRate ρ) := by gcongr; norm_num
      _ = _ := by ring
  have := atOne_sum (touch := touch) (step := step κ A g x (exactReads A x accept).engine)
    (fun t => ind t.long + (ρ.Qa - t.books.att : ℕ) * .ofReal (ρ.g * (2 * offers ρ * topRate ρ)))
    (fun u => ahead (steered (longRate g x)) (u.map Prod.fst)) rfl fall.step B (start g)
  refine ((mean_mono _ fun r _ => le_self_add).trans this).trans (le_of_eq ?_)
  rw [show (start g : Shared ρ).long = False from rfl, ind_neg not_false, zero_add, overTerm,
    show (ρ.g * (2 * ρ.Qa * offers ρ * topRate ρ) : ℝ) = ρ.Qa * (ρ.g * (2 * offers ρ * topRate ρ)) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg ρ.Qa),
    ENNReal.ofReal_natCast]
  rfl
end RimeCapped.Levers.Reject

import LowerBounds.Trapdoor.Sharp.Witness.Whole
/-! # A wrap at ML-DSA-65 that meets the premises

The outer proof is the child's whole proof, and the verifier checks the child itself. Under the zero matrix all premises
of both claims on wraps hold, with loss 2. -/
noncomputable section
namespace LowerBounds.Trapdoor.Sharp.Witness.Wrapped
open Classical Function LowerBounds.Trapdoor.Middle LowerBounds.Trapdoor.Mldsa LowerBounds.Trapdoor.Wrap
open Common hiding ind ind_le_one
open scoped ENNReal
variable {Γ : Scheme} {Pf Salt : Type} [Fintype Salt] [Nonempty Salt] [Nonempty Pf] (ρ : Room Γ Unit Pf Salt)

/-- The outer proof is the child. -/
abbrev S : Wrap.Levels (P := Unit) ((Mldsa.Witness.never Pf).changed ρ) where
  Q := Empty
  A _ := Unit
  oracle := Env.closed
  setup _ := .ret ()
  invent _ := ()
  Out := Pf
  outer _ _ _ π := .ret π
  verify p _ o := .ret (∃ π, o = some π ∧ ((Mldsa.Witness.never Pf).changed ρ).accepts p () π)
/-- The reduction returns the outer proof. -/
abbrev D : Wrap.ShortRecord (S ρ) Unit Empty (fun _ => Unit) (Unit × Pf) :=
  ⟨Unit, fun _ => .ret ((), ()), fun _ => (), fun _ x => x.elim, fun _ _ o => .ret ((), o.getD (Classical.arbitrary _))⟩
omit [Fintype Salt] [Nonempty Salt] in
theorem rest_eq (a : Prog Empty (fun _ => Unit) (Option Pf)) :
    distr ((D ρ).rest () a) = (distr a).map fun o => ((), o.getD (Classical.arbitrary _)) :=
  Mldsa.Witness.distr_serve ((D ρ).host ()) a () fun _ o => ((), o.getD (Classical.arbitrary _))
omit [Fintype Salt] [Nonempty Salt] [Nonempty Pf] in
theorem takes : (S ρ).Takes 0 := by
  intro p o _ r _ π h
  have : ((lawWith (S ρ).oracle.answer ((S ρ).send p r.1 (some π) >>= (S ρ).verify p r.1) r.2).map Prod.fst) =
      PMF.pure (∃ π', some π = some π' ∧ ((Mldsa.Witness.never Pf).changed ρ).accepts p () π') := PMF.pure_map _ _
  rw [this, true_eq_ex, ex_pure, ind_true ⟨_, rfl, h⟩]; simp
theorem proves : Wrap.Proves (ι := Empty) (fun _ => False) (D ρ) (fun i => i.elim) (fun i => i.elim) 0 2 := by
  intro B _ hB
  refine .inl (hB.trans ?_)
  rw [Wrap.forges_eq, Wrap.innerWin, snd_eq]
  refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _) ?_
  refine le_of_eq_of_le (ex_pure () _) (ex_mono _ fun p => le_of_eq_of_le (ex_pure ((), ()) _) ?_)
  have e : Wrap.acc (S ρ) p () (B p ()) () = ex (distr (B p ())) fun o =>
      ind (∃ π, o = some π ∧ ((Mldsa.Witness.never Pf).changed ρ).accepts p () π) := by
    refine (congrArg (· True) ((distr_fst _).symm.trans (distr_bind' (B p ()) _))).trans ?_
    rw [true_eq_ex, ex_bind]; exact congrArg (ex _) (funext fun o => by rw [distr_ret', ex_pure])
  refine le_of_eq_of_le e (le_of_le_of_eq (ex_mono _ fun o => ?_)
    ((ex_map _ _ _).symm.trans (congrArg (ex · _) (rest_eq ρ (B p ())).symm)))
  by_cases h : ∃ π, o = some π ∧ ((Mldsa.Witness.never Pf).changed ρ).accepts p () π
  · obtain ⟨π, rfl, h⟩ := h
    exact (ind_le_one _).trans (ind_true ⟨h, not_false⟩).ge
  · exact (ind_false h).le.trans zero_le
theorem both (hs : Signs Γ (1 / 16)) :
    Wrap.Hard (ι := Empty) (fun _ => False) (D ρ) (fun i => i.elim) (fun i => i.elim) 2 ∧
    (Mldsa.Witness.never Pf).snd (fun _ => False) (Wrap.B₁ (D ρ)) + Γ.suf Env.closed (Wrap.B₂ (D ρ)) ≤ 1 / (2 * 2) := by
  have a1 : (Mldsa.Witness.never Pf).snd (fun _ => False) (Wrap.B₁ (D ρ)) = 0 := by rw [snd_eq]; simp [ind, ex_const]
  have fin : ∀ {a : ℝ≥0∞}, a ≤ 0 + ENNReal.ofReal (1 / 16) → a.toReal ≤ 1 / (2 * 2) := fun h => by
    refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
    rw [zero_add, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have a2 : Γ.euf Env.closed (Wrap.B₂ (D ρ)) ≤ 1 / (2 * 2) := by
    rw [Wrap.B₂, euf_oneRequest]
    refine fin ((ex_le_on _ fun k hk => ?_).trans (ex_const _ _).le)
    simp only [ex_bind, ex_map, ex_pure, distr_ret']
    refine (ex_mono _ fun r => ?_).trans (ex_const _ _).le
    refine Mldsa.Witness.ex_sign hs hk _ _ (ex_le_one _ fun _ => ind_mul_le _ _) fun σ hσ => ?_
    refine ((congrArg (ex · _) (distr_ret' ((), ρ.join r σ))).trans ((ex_pure _ _).trans ?_)).le
    rw [ind_false (by simp [Room.spell, ρ.fits _ _ r σ hσ]), zero_mul]
  have a3 : Γ.suf Env.closed (Wrap.B₂ (D ρ)) ≤ 1 / (2 * 2) := by
    refine (suf_oneRequest _ _ _).trans_le (fin ((ex_le_on _ fun k hk => ?_).trans (ex_const _ _).le))
    simp only [ex_bind, ex_map, ex_pure, distr_ret']
    refine (ex_mono _ fun r => ?_).trans (ex_const _ _).le
    refine Mldsa.Witness.ex_sign hs hk _ _ (ex_le_one _ fun _ => ind_mul_le _ _) fun σ hσ => ?_
    refine ((congrArg (ex · _) (distr_ret' ((), ρ.join r σ))).trans ((ex_pure _ _).trans ?_)).le
    rw [ind_false (by simp [Room.spell, ρ.fits _ _ r σ hσ]), zero_mul]
  exact ⟨⟨by rw [a1, zero_add]; exact a2, fun i => i.elim⟩, by rw [a1, zero_add]; exact a3⟩

/-- **Witness.** At ML-DSA-65 under the zero matrix, this wrap meets all premises of `WrapClaim`, with loss 2. -/
theorem wrap_meets (H : Bytes → Out) (full : Bool) (m : ℕ) :
    ∃ ρ : Room (mldsa H (fun _ => 0) full 1024) Unit (Str (3309 + m)) (Str m),
      GivesUp H (fun _ => 0) 1024 (1 / 16) ∧ (S ρ).Takes 0 ∧ (∀ p pp x π, ((S ρ).outer p pp x π).Calls (fun _ => true) 0) ∧
      Wrap.Proves (ι := Empty) (fun _ => False) (D ρ) (fun i => i.elim) (fun i => i.elim) 0 2 ∧
      Wrap.Hard (ι := Empty) (fun _ => False) (D ρ) (fun i => i.elim) (fun i => i.elim) 2 ∧
      (Mldsa.Witness.never (Str (3309 + m))).snd (fun _ => False) (Wrap.B₁ (D ρ)) +
        (mldsa H (fun _ => 0) full 1024).suf Env.closed (Wrap.B₂ (D ρ)) ≤ 1 / (2 * 2) := by
  obtain ⟨ρ₁, -, g, -⟩ := Mldsa.Witness.whole_meets H full m
  have b := both ρ₁ (signs_claim H _ full 1024 _ g)
  exact ⟨ρ₁, g, takes _, fun _ _ _ _ => trivial, proves _, b.1, b.2⟩

end LowerBounds.Trapdoor.Sharp.Witness.Wrapped

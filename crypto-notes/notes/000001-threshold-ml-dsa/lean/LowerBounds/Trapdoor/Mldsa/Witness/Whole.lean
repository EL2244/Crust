import LowerBounds.Trapdoor.Mldsa.Witness.Zero
/-! # The premises of the middle-layer bound at ML-DSA-65

The middle statement is the child's whole proof, a string of `3309 + m` bytes, and the middle verifier checks the child
itself. For every signature scheme whose signer gives up with chance at most 1/16, all premises of the bound hold with
loss 4. At ML-DSA-65 under the zero matrix the bound asks for `8 m - 4` bits, where the statement has `8 m + 26,472`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa.Witness
open Classical Function Middle
open Common hiding ind ind_le_one
open scoped ENNReal

section General
variable {Γ : Scheme} {Pf Pf₂ Salt : Type} [Fintype Salt] [Nonempty Salt] [Nonempty Pf] [Nonempty Pf₂]
/-- An inner argument that accepts nothing, for a statement that is false. -/
abbrev never (Pf : Type) : Arg Unit := ⟨Unit, PMF.pure (), Pf, fun _ _ _ => False⟩
variable (ρ₁ : Room Γ Unit Pf Salt)
/-- A middle argument whose verifier checks the child itself. -/
abbrev checks (Pf₂ : Type) : Arg (Mid ((never Pf).changed ρ₁) Unit Pf) :=
  ⟨Unit, PMF.pure (), Pf₂, fun _ z _ => ((never Pf).changed ρ₁).accepts z.1 () z.2.2⟩
variable (ρ₂ : Room Γ (Mid ((never Pf).changed ρ₁) Unit Pf) Pf₂ Unit)
abbrev whole : Layers ((never Pf).changed ρ₁) ((checks ρ₁ Pf₂).changed ρ₂) where
  Q := Empty
  A _ := Unit
  oracle := Env.closed
  setup _ _ := .ret ()
  invent _ := ()
  mid _ _ _ π := PMF.pure π
  Rel _ _ _ π s := s = π
  mid_rel _ _ _ _ _ h := by simpa using h
  Out := Pf × Pf₂
  outer _ z π := .ret (z.2.2, π)
  verify p₁ p₂ pp o := .ret (∃ c, o = some c ∧ ((checks ρ₁ Pf₂).changed ρ₂).accepts p₂ (p₁, pp, c.1) c.2)
/-- What the reductions read from the attacker's output. -/
def read (o : Option (Pf × Pf₂)) : Pf × Pf₂ := o.getD (Classical.arbitrary _)
abbrev D₁ : Reduction (whole ρ₁ ρ₂) Empty (fun _ => Unit) (Unit × Pf) :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ o => .ret ((), (read o).1)⟩
abbrev D₂ : Reduction (whole ρ₁ ρ₂) Empty (fun _ => Unit) (Mid ((never Pf).changed ρ₁) Unit Pf × Pf₂) :=
  ⟨Unit × Γ.PK, fun p₁ _ => .ret ((), p₁), fun x => x.elim, fun p₁ o => .ret ((p₁, (), (read o).1), (read o).2)⟩
theorem distr_serve {α β σ : Type} (h : (x : Empty) → σ → Prog Empty (fun _ => Unit) (Unit × σ))
    (p : Prog Empty (fun _ => Unit) α) (s : σ) (f : σ → α → β) :
    distr ((p.serve h s).bind fun r => .ret (f r.2 r.1)) = (distr p).map (f s) := by
  induction p with
  | ret a => exact (distr_ret' _).trans (by rw [distr_ret', PMF.pure_map])
  | draw q k ih =>
    refine (distr_draw' q fun b => ((k b).serve h s).bind fun r => .ret (f r.2 r.1)).trans ?_
    rw [distr_draw', PMF.map_bind]; exact congrArg (PMF.bind q) (funext ih)
  | ask x => exact x.elim

omit [Fintype Salt] [Nonempty Salt] [Nonempty Pf] [Nonempty Pf₂] in
theorem takes : (whole ρ₁ ρ₂).Takes 0 := by
  intro p₁ p₂ o _ r _ π s π₂ _ _ h
  have : ((lawWith (whole ρ₁ ρ₂).oracle.answer ((whole ρ₁ ρ₂).send p₁ p₂ r.1 (some (s, π₂)) >>= (whole ρ₁ ρ₂).verify p₁ p₂ r.1)
      r.2).map Prod.fst) = PMF.pure (∃ c, some (s, π₂) = some c ∧ ((checks ρ₁ Pf₂).changed ρ₂).accepts p₂ (p₁, r.1, c.1) c.2) :=
    PMF.pure_map _ _
  rw [this, true_eq_ex, ex_pure, ind_true ⟨_, rfl, h⟩]; simp

theorem proves : Proves (ι := Empty) (fun _ => False) (D₁ ρ₁ ρ₂) (D₂ ρ₁ ρ₂) (fun i => i.elim) (fun i => i.elim) 0 4 := by
  intro B _ hB
  have key : (whole ρ₁ ρ₂).forges B ≤ innerWin (D₁ ρ₁ ρ₂) (fun _ => False) B + middleWin (D₂ ρ₁ ρ₂) B := by
    rw [forges_eq, innerWin, middleWin, snd_eq, snd_eq]
    refine toReal_le_add ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
      (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    refine le_of_eq_of_le (ex_pure () _) ?_
    refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) (congrArg (ex _) (funext fun p₁ => ex_bind _ _ _))
      ((congrArg (ex _) (funext fun p₂ => ex_bind _ _ _)).trans (ex_swap _ _ _))).symm
    refine le_of_le_of_eq (ex_mono _ fun p₁ => le_of_le_of_eq (ex_mono _ fun p₂ => ?_) (ex_add _ _ _)) (ex_add _ _ _)
    refine le_of_eq_of_le (ex_pure ((), ()) _) ?_
    have e : acc (whole ρ₁ ρ₂) p₁ p₂ () (B p₁ p₂ ()) () = ex (distr (B p₁ p₂ ())) fun o =>
        ind (∃ c, o = some c ∧ ((checks ρ₁ Pf₂).changed ρ₂).accepts p₂ (p₁, (), c.1) c.2) := by
      refine (congrArg (· True) ((distr_fst _).symm.trans (distr_bind' (B p₁ p₂ ()) _))).trans ?_
      rw [true_eq_ex, ex_bind]; exact congrArg (ex _) (funext fun o => by rw [distr_ret', ex_pure])
    have e₁ : distr ((D₁ ρ₁ ρ₂).play B p₁ p₂) = (distr (B p₁ p₂ ())).map fun o => ((), (read o).1) :=
      distr_serve (D₁ ρ₁ ρ₂).answer (B p₁ p₂ ()) () fun _ o => ((), (read o).1)
    have e₂ : distr ((D₂ ρ₁ ρ₂).play B p₁ p₂) = (distr (B p₁ p₂ ())).map fun o => ((p₁, (), (read o).1), (read o).2) :=
      distr_serve (D₂ ρ₁ ρ₂).answer (B p₁ p₂ ()) p₁ fun p o => ((p, (), (read o).1), (read o).2)
    rw [e₁, e₂, ex_map, ex_map]
    refine le_of_eq_of_le e (le_of_le_of_eq (ex_mono _ fun o => ?_) (ex_add _ _ _))
    by_cases h : ∃ c, o = some c ∧ ((checks ρ₁ Pf₂).changed ρ₂).accepts p₂ (p₁, (), c.1) c.2
    · obtain ⟨c, rfl, h⟩ := h
      refine (ind_le_one _).trans ?_
      by_cases h1 : ((never Pf).changed ρ₁).accepts p₁ () c.1
      · exact le_add_right (ind_true ⟨h1, not_false⟩).ge
      · exact le_add_left (ind_true ⟨h, fun ⟨_, _, h2, e⟩ => h1 ((show c.1 = _ from e) ▸ h2)⟩).ge
    · exact (ind_false h).le.trans zero_le
  by_contra hn
  simp only [not_or, not_le] at hn
  linarith [hn.1, hn.2.1]

/-- A mean over a call of the signer that is at most `d` on each signature is at most `d` and the chance to give up. -/
theorem ex_sign {η : ℝ} (hs : Signs Γ η) {k} (hk : k ∈ (distr Γ.keygen).support) (m : Bytes) (F : Option Γ.Sig → ℝ≥0∞)
    {d : ℝ≥0∞} (h1 : F none ≤ 1) (h : ∀ s, some s ∈ (distr (Γ.sign k.2 m)).support → F (some s) ≤ d) :
    ex (distr (Γ.sign k.2 m)) F ≤ d + ENNReal.ofReal η := by
  refine (ex_le_on _ (G := fun o => d + ind (o = none)) fun o ho => ?_).trans ?_
  · cases o with
    | none => exact h1.trans (le_add_left (ind_true rfl).ge)
    | some s => exact le_add_right (h s ho)
  · rw [ex_add, ex_const, ← apply_eq_ind]
    exact add_le_add le_rfl ((ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hs k hk m).1))

theorem hard (hs : Signs Γ (1 / 16)) :
    Hard (ι := Empty) (fun _ => False) (D₁ ρ₁ ρ₂) (D₂ ρ₁ ρ₂) (fun i => i.elim) (fun i => i.elim) 4 := by
  have fin : ∀ {a : ℝ≥0∞}, a ≤ 0 + ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16) → a.toReal ≤ 1 / 8 := fun h => by
    refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
    rw [zero_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have a1 : (never Pf).snd (fun _ => False) (B₁ (D₁ ρ₁ ρ₂)) = 0 := by rw [snd_eq]; simp [ind, ex_const]
  have a3 : (checks ρ₁ Pf₂).snd (whole ρ₁ ρ₂).True₂ (B₃ (D₂ ρ₁ ρ₂)) = 0 := by
    rw [snd_eq]
    have : ∀ (q : Unit) (t : Mid ((never Pf).changed ρ₁) Unit Pf × Pf₂),
        ind ((checks ρ₁ Pf₂).accepts q t.1 t.2 ∧ ¬ (whole ρ₁ ρ₂).True₂ t.1) = 0 := fun _ t => ind_false fun h => h.2 ⟨(), _, h.1, rfl⟩
    exact congrArg ENNReal.toReal ((congrArg (ex _) (funext fun q => (congrArg (ex _) (funext (this q))).trans
      (ex_const _ 0))).trans (ex_const _ 0))
  have a2 : Γ.euf Env.closed (B₂ (D₁ ρ₁ ρ₂)) ≤ 1 / 8 := by
    rw [B₂, euf_oneRequest]
    refine fin ((ex_le_on _ fun k₁ hk₁ => ?_).trans (ex_const _ _).le)
    simp only [ex_bind, ex_map, ex_pure, distr_ret']
    refine (ex_le_on _ fun k₂ hk₂ => (ex_mono _ fun r => ?_).trans (ex_const _ _).le).trans (ex_const _ _).le
    refine ex_sign hs hk₁ _ _ (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _) fun σ hσ => ?_
    simp only [above, signed, ex_map, ex_pure]
    refine ex_sign hs hk₂ _ _ (ex_le_one _ fun _ => ind_mul_le _ _) fun τ _ => ?_
    refine ((congrArg (ex · _) (distr_ret' ((), ρ₁.join r σ))).trans ((ex_pure _ _).trans ?_)).le
    rw [ind_false (by simp [Room.spell, ρ₁.fits _ _ r σ hσ]), zero_mul]
  have a4 : Γ.euf Env.closed (B₄ (D₂ ρ₁ ρ₂)) ≤ 1 / 8 := by
    rw [B₄, euf_oneRequest]
    refine fin ((ex_le_on _ fun k₂ hk₂ => ?_).trans (ex_const _ _).le)
    simp only [ex_bind, ex_map, ex_pure, distr_ret', below]
    refine (ex_le_on _ fun k₁ hk₁ => (ex_mono _ fun r => ?_).trans (ex_const _ _).le).trans (ex_const _ _).le
    refine ex_sign hs hk₁ _ _ (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _) fun σ _ => ?_
    simp only [above, ex_map, ex_pure, Option.map_some]
    refine ex_sign hs hk₂ _ _ (ex_le_one _ fun _ => ind_mul_le _ _) fun τ _ => ?_
    refine ((congrArg (ex · _) (distr_ret' ((((), k₁.1), (), ρ₁.join r σ), ρ₂.join () τ))).trans ((ex_pure _ _).trans ?_)).le
    rw [ind_false (by simp [Room.spell]), zero_mul]
  exact ⟨by rw [a1]; linarith, by rw [a3]; linarith, fun i => i.elim⟩
end General

/-- Values of a finite type have an encoding as bytes. -/
theorem exists_code (X : Type) [Finite X] : ∃ code : X → Bytes, Injective code := by
  obtain ⟨f, hf⟩ := exists_injective_nat X
  exact ⟨fun x => List.replicate (f x) 0, fun a b h => hf (by simpa using congrArg List.length h)⟩

/-- **Witness.** For every hash function and each `m`, all premises of `MiddleClaim` hold at ML-DSA-65 under the zero
matrix, with inner proofs and middle statements of `3309 + m` bytes and loss 4. -/
theorem whole_meets (H : Bytes → Out) (full : Bool) (m : ℕ) :
    ∃ (ρ₁ : Room (mldsa H (fun _ => 0) full 1024) Unit (Str (3309 + m)) (Str m))
      (ρ₂ : Room (mldsa H (fun _ => 0) full 1024) (Mid ((never (Str (3309 + m))).changed ρ₁) Unit (Str (3309 + m))) (Str (3309 + 0)) Unit),
      GivesUp H (fun _ => 0) 1024 (1 / 16) ∧ (whole ρ₁ ρ₂).Takes 0 ∧
      (∀ p z π, ((whole ρ₁ ρ₂).outer p z π).Calls (fun _ => true) 0) ∧
      Proves (ι := Empty) (fun _ => False) (D₁ ρ₁ ρ₂) (D₂ ρ₁ ρ₂) (fun i => i.elim) (fun i => i.elim) 0 4 ∧
      Hard (ι := Empty) (fun _ => False) (D₁ ρ₁ ρ₂) (D₂ ρ₁ ρ₂) (fun i => i.elim) (fun i => i.elim) 4 := by
  have g : GivesUp H (fun _ => 0) 1024 (1 / 16) := fun rho s hs msg => (givesUp_1024 H rho s hs msg).trans (by norm_num)
  obtain ⟨code, hc⟩ := exists_code ((Unit × (Rho × Mat) × Vec 6 Fq) × Unit × Str (3309 + m))
  exact ⟨room H _ full 1024 m (Equiv.refl _) (fun _ => []) fun _ _ _ => rfl, bare H _ full 1024 0 (Equiv.refl _) code hc,
    g, takes _ _, fun _ _ _ => trivial, proves _ _, hard _ _ (signs_claim H _ full 1024 _ g)⟩

end LowerBounds.Trapdoor.Mldsa.Witness

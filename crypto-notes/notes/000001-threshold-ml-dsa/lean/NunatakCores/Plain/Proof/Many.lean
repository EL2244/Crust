import NunatakCores.Plain.Proof.Reader.Top
/-! # Many keys, and the theorem for the signers -/
noncomputable section
namespace NunatakCores.Plain
open Common Common.KeyOnly Function Classical
open LowerBounds.Exact (law)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) {K : ℕ}

/-- All keys. -/
def anyHost (key : Fin K → Key) (x : Fin K × Call p Γ) (st : Fin K → KeyState p Γ) : PMF (x.2.Reply × (Fin K → KeyState p Γ)) :=
  (wholeLaw ω Q H (key x.1) x.2 (st x.1)).map fun r => (r.1, update st x.1 r.2)
/-- All keys but the one at the place `k`. -/
def restHost (k : Fin K) (key : Fin K → Key) (x : Fin K × Call p Γ) (st : Fin K → KeyState p Γ) :
    Prog (Call p Γ) Call.Reply (x.2.Reply × (Fin K → KeyState p Γ)) :=
  if x.1 = k then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> whole ω H Q (key x.1) x.2 (st x.1)
variable (A : AnyNetwork p Γ K)
theorem law_many : law (signingMany ω H expandA Q A) True = mean (each K fun _ => newKey expandA) fun key =>
    mean (lawWith (anyHost ω H Q key) (A fun k => (key k).pub) fun _ => ({}, {}, {})) fun r => won H (key r.1.1) (r.1.2, r.2 r.1.1) := by
  refine (law_draw (each K fun _ => newKey expandA) _).trans (congrArg _ (funext fun key => ?_))
  let f (r : (Fin K × Bytes × Sig) × (Fin K → KeyState p Γ)) : Shut Prop :=
    accepts (LowerBounds.Exact.fixedHash H) 55 (key r.1.1).pub.pk r.1.2.1 r.1.2.2 >>= fun b => pure (b ∧ r.1.2.1 ∉ (r.2 r.1.1).1.signed)
  have e := (Gyre.Online.law_bind ((A fun k => (key k).pub).serve (σ := Fin K → KeyState p Γ)
    (fun x st => (fun r => (r.1, update st x.1 r.2)) <$> whole ω H Q (key x.1) x.2 (st x.1)) fun _ => ({}, {}, {})) f).trans
    (congrArg (PMF.bind · _) (Late.law_served ..))
  refine (congrFun (congrArg _ e) True).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [Gyre.Online.law_map, law_whole, f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul_const,
    mean_ind_true]
  rfl
/-- The run of the guessing adversary at the place `g` is the run with many keys. -/
theorem run_place {α : Type} (D : Prog (Fin K × Call p Γ) (fun x => x.2.Reply) α) (g : Fin K) (k : Fin K → Key) (k₀ : Key)
    (φ : α × (Fin K → KeyState p Γ) → ℝ≥0∞) :
    mean (lawWith (wholeLaw ω Q H k₀) (D.serve (restHost ω H Q g k) fun _ => ({}, {}, {})) ({}, {}, {}))
      (fun r => φ (r.1.1, update r.1.2 g r.2)) = mean (lawWith (anyHost ω H Q (update k g k₀)) D fun _ => ({}, {}, {})) φ := by
  have := lawWith_abs (h := under (wholeLaw ω Q H k₀) (restHost ω H Q g k)) (h' := anyHost ω H Q (update k g k₀))
    (fun u => update u.1 g u.2) (by
      rintro ⟨j, c⟩ ⟨s, t⟩
      simp only [under, restHost, anyHost, PMF.map_comp]
      by_cases e : j = g
      · subst e
        simp only [if_true, lawWith_map, lawWith_call, update_self, PMF.map_comp, comp_def, update_idem]
      · simp only [if_neg e, lawWith_map, lawWith_whole, update_of_ne e, PMF.map_comp, comp_def, update_comm e]) D
    (fun _ => ({}, {}, {}), ({}, {}, {}))
  rw [update_eq_self] at this
  rw [mean_lawWith_serve, ← this, mean_map]

variable [NeZero K]
theorem law_places : law (signingMany ω H expandA Q A) True ≤ K * law (signing ω H expandA Q (anyKey ω H expandA Q A)) True := by
  have one (k₀ : Key) : mean (lawWith (wholeLaw ω Q H k₀) (anyKey ω H expandA Q A k₀.pub) ({}, {}, {})) (won H k₀) =
      mean (unif (Fin K)) fun g => mean (each K fun _ => newKey expandA) fun k =>
        mean (lawWith (anyHost ω H Q (update k g k₀)) (A fun j => (update k g k₀ j).pub) fun _ => ({}, {}, {})) fun r =>
          won H k₀ (r.1.2, r.2 g) := by
    simp only [anyKey, mean_lawWith_sample_seq, mean_lawWith_map]
    refine congrArg _ (funext fun g => congrArg _ (funext fun k => ?_))
    rw [← run_place, show (fun j => (update k g k₀ j).pub) = update (fun j => (k j).pub) g k₀.pub from
      funext fun j => apply_update (fun _ (x : Key) => x.pub) k g k₀ j]
    simp only [update_self]; rfl
  rw [law_many, law_signing]
  simp only [one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => won H (k g) (r.1.2, r.2 g)) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

theorem signersUnforgeable (one : OneReader) (core : Unforgeable) : SignersUnforgeable := by
  intro p Γ ω H expandA Q L K _ A ok ok' hL
  have many := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (PMF.apply_ne_top _ _)) (law_places ω H expandA Q A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at many
  exact many.trans (mul_le_mul_of_nonneg_left ((one p Γ ω H expandA Q _ ok').le.trans (core p ω H expandA Q L _ ok hL)) (Nat.cast_nonneg _))
end NunatakCores.Plain

import Refine.Nilas.Proof.Stock.Calls
import Fips204.Main
import Fips204.Proof.Derived.Lazy
import Common.Hops.Main
import Common.Tools.Prog
import Common.Tools.StatDistBind
/-! # A forgery of an identity key in the model is a forgery against the standard -/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 Fips204.Derived Function MeasureTheory
open Common.Threshold.Witness (fixed_draw Env.Pr_fixed)
open Common.Hop (fixed_bind fixed_map fixed_pure)
set_option maxRecDepth 10000
variable (Λ : Layout) {α : Type}

/-- Block `j` of a long answer. -/
def block (j : Fin 4) (o : Long) : Out := fun i => o (finProdFinEquiv (j, i))
/-- An entry of the table, read from one long answer. -/
def Layout.read (y : Bytes) : Prog Bytes (fun _ => Long) Out := block (Λ.e.symm y).2 <$> call (Λ.e.symm y).1
def Layout.blocks (T : Bytes → Long) (y : Bytes) : Out := block (Λ.e.symm y).2 (T (Λ.e.symm y).1)
theorem long_blocks (T : Bytes → Long) : Λ.long (Λ.blocks T) = T := by
  funext x i
  rw [Layout.long, Layout.blocks, Equiv.symm_apply_apply]
  exact congrArg (T x) ((finProdFinEquiv (m := 4) (n := 256)).apply_symm_apply i)
theorem fixed_read (T : Bytes → Long) (p : Common.P α) : Common.fixed T (p.via Λ.read) = Common.fixed (Λ.blocks T) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _

/-- The parts of uniform answers are a uniform table. -/
theorem lazy_parts {X Z J O L : Type} [Fintype J] [Fintype O] [Nonempty O] [Fintype L] [Nonempty L] (e : X × J ≃ Z)
    (E : L ≃ (J → O)) (p : Prog Z (fun _ => O) α) :
    lazy (fun _ => unif L) (p.via fun y => (E · (e.symm y).2) <$> call (R := fun _ : X => L) (e.symm y).1) (fun _ => none) =
      lazy (fun _ => unif O) p fun _ => none := by
  let ν : (z : Empty) → PMF (Nothing z) := fun z => z.elim
  let _ := Classical.propDecidable
  have a := Hop.tables.1 Z (Empty ⊕ (_ : X) × J) α (fun _ => O) (Two Nothing fun _ => O) (fun _ => unif O)
    (laws ν fun _ => unif O) (fun y => .inr ⟨(e.symm y).1, (e.symm y).2⟩) (fun _ => id) p
    (fun y y' h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
      exact e.symm.injective (Prod.ext h1 (eq_of_heq h2))) fun _ => PMF.map_id _
  have b := Hop.tables.2.1 Empty X α Nothing ν (fun _ => J) (fun _ _ => O)
  rw [← a, ← b]
  refine Eq.trans ?_ (Hop.tables.1 (Empty ⊕ X) X α (Two Nothing fun _ => J → O) (fun _ => L) _ (fun _ => unif L)
    (Sum.elim Empty.elim id) (fun | .inl z => z.elim | .inr _ => E) _
    (by rintro (z | x) (z' | x') h; exacts [z.elim, z.elim, z'.elim, congrArg _ h])
    (by rintro (z | x); exacts [z.elim, unif_map_equiv E]))
  rw [via_via, via_via]
  rfl
theorem lazy_read (p : Common.P α) : lazy (fun _ => unif Long) (p.via Λ.read) (fun _ => none) =
    lazy (fun _ => unif Out) p fun _ => none :=
  lazy_parts Λ.e ((Equiv.arrowCongr (finProdFinEquiv (m := 4) (n := 256)).symm (.refl _)).trans (Equiv.curry _ _ _)) p

variable {Λ} {Y : Setting} {G : Stream}
/-- The forger against the standard around a forger of the model's identity scheme. -/
def around (Λ : Layout) (F : Y.I.Forger (Bytes × Bytes)) : Forger := fun pk => (F pk).via fun
  | .inl y => (fun (o : Long) i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> call (R := RealReplies) (.inl (Λ.e.symm y).1)
  | .inr m => Option.map (.replicate 32 0 ++ ·) <$> call (R := RealReplies) (.inr m)
theorem fixed_serve_two {Q Z Z' σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → σ → Prog Z' V' (R x × σ)}
    (e : ∀ x s, Common.fixed g (h x s) = Common.fixed g' (h' x s)) (p : Prog Q R α) (s : σ) :
    Common.fixed g (p.serve h s) = Common.fixed g' (p.serve h' s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => simp only [Prog.serve, fixed_draw, ih]
  | ask x k ih => simp only [Prog.serve, fixed_bind', e, ih]

theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : Common.fixed g (sample p : Prog Z V α) = p :=
  PMF.bind_pure p
theorem fixed_forge (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (F : Y.I.Forger (Bytes × Bytes)) (T : Bytes → Long) :
    Common.fixed (Λ.blocks T) (forgeProg false Y.bare (blind F)) True ≤
      Common.fixed T (forgeProg false (standardAt G (Mldsa.par Y.ids) T) (around Λ F)) True := by
  obtain ⟨h1, h2, h3⟩ := hK (Λ.blocks T)
  rw [long_blocks] at h1 h2 h3
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [forgeProg, standardAt, Keys.enrol, fixed_bind, fixed_sample, fixed_pure, h1, h3, mean_bind, mean_pure]
  refine mean_mono _ fun seed _ => mean_le _ fun lasting _ => ?_
  rcases e : screened _ (keyGenInternal (Mldsa.par Y.ids) (xofOf T G) Mldsa.used (List.ofFn seed)) with _ | ⟨pk, sk⟩
  · refine (mean_le _ fun r _ => (ind_neg fun c => ?_).le).trans zero_le
    have := (len_of_verify c.1) ▸ (lens_par Y.ids).1
    simp at this
  · rw [(Option.filter_eq_some_iff.1 e).1]
    refine le_of_eq (congrArg (mean · _) ?_)
    rw [around, blind, serve_via, serve_via]
    refine fixed_serve_two ?_ _ _
    rintro (y | m) log
    · rfl
    · simp only [serve_map, serve_call, SigScheme.oracle, fixed_map, Keys.signer, fixed_bind, fixed_sample, fixed_pure,
        Option.map_some, Option.elim_some, h2, List.nil_append, Option.map_id', PMF.pure_map]
      rfl

theorem ofReal_euf (Γ : SigScheme Bytes fun _ => Long) (T : Bytes → Long) (F : Γ.Forger (Bytes × Γ.Sig)) :
    ENNReal.ofReal (Γ.euf (Env.fixed T) F) = Common.fixed T (forgeProg false Γ F) True := by
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ True), ← Env.Pr_fixed]
  exact congrArg _ (forge_eq false Γ (Env.fixed T) F)
/-- **The join.** -/
theorem euf_le (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (F : Y.I.Forger (Bytes × Bytes)) :
    Y.bare.euf (Env.random fun _ => unif Out) (blind F) ≤ againstStandard G (Mldsa.par Y.ids) (around Λ F) := by
  have e1 : Y.bare.euf (Env.random fun _ => unif Out) (blind F) =
      (∫⁻ T, Common.fixed (Λ.blocks T) (forgeProg false Y.bare (blind F)) True ∂tables).toReal := by
    simp only [← fixed_read]
    rw [lintegral_fixed, env0, Env.law_random, lazy_read, ← Env.law_random]
    exact forge_eq false Y.bare _ (blind F)
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  rw [e1, againstStandard]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun T => (fixed_forge hK F T).trans (ofReal_euf _ T _).ge)
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun T => ?_).trans_eq (lintegral_one.trans measure_univ))
  exact (ofReal_euf _ T _).trans_le (PMF.coe_le_one _ _)
theorem standardIsReal : StandardIsReal := fun G F => by
  rw [againstStandard, realChance]
  refine congrArg _ (lintegral_congr fun T => ?_)
  rw [if_neg Bool.false_ne_true]
  refine (ofReal_euf (standardAt G ml65 T) T F).trans
    (Eq.trans ?_ (ofReal_euf (standard false G Mldsa.used T) T fun pk => F pk.1).symm)
  refine congrArg (fun q : PMF Prop => q True) ?_
  simp only [forgeProg, standardAt, standard, fixed_bind, fixed_sample, fixed_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind · _) (fixed_serve_two ?_ _ _))
  rintro (y | m) log <;> rfl
end Refine.Nilas.Code

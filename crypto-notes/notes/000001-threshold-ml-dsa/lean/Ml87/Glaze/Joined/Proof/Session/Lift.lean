import Common.KeyOnly.Proof.Whole
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Joined.Proof.Session.Runs
-- A copy of `Glaze.Joined.Proof.Session.Lift` at the constants of ML-DSA-87.
/-! # Sessions: bounds under each function in place of the hash bound the real chance -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-- The tables of the typed oracles and of the hash as one table. -/
def merged (u : Table Γ × (Bytes → Option Out)) : (x : Bytes ⊕ Ora Γ) → Option (Hashes Γ x)
  | .inl x => u.2 x
  | .inr z => u.1 z
theorem merged_hash {_ : DecidableEq (Bytes ⊕ Ora Γ)} {_ : DecidableEq Bytes} (u : Table Γ × (Bytes → Option Out)) (x v) :
    merged (u.1, update u.2 x v) = update (merged u) (.inl x) v := by
  funext y
  by_cases e : y = .inl x
  · subst e; rw [update_on]; exact update_on
  · rw [update_off e]
    rcases y with y | y
    · exact update_off fun c => e (congrArg _ c)
    · rfl
theorem merged_ora {_ : DecidableEq (Bytes ⊕ Ora Γ)} {_ : DecidableEq (Ora Γ)} (u : Table Γ × (Bytes → Option Out)) (z v) :
    merged (update u.1 z v, u.2) = update (merged u) (.inr z) v := by
  funext y
  by_cases e : y = .inr z
  · subst e; rw [update_on]; exact update_on
  · rw [update_off e]
    rcases y with y | y
    · rfl
    · exact update_off fun c => e (congrArg _ c)
/-- The distributions of the answers of all oracles. -/
def hashLaws (Γ : Setting) : (x : Bytes ⊕ Ora Γ) → PMF (Hashes Γ x)
  | .inl _ => Common.unif Out
  | .inr z => z.law
theorem env_world : (world Γ).env = Env.random (hashLaws Γ) := congrArg Env.random (funext fun x => by cases x <;> rfl)
/-- The typed oracles may be kept by the program, beside the hash. -/
theorem lazy_laws (p : OnHashes Γ α) : lazy (hashLaws Γ) p (fun _ => none) = lazy (fun _ => Common.unif Out) (aside Ora.law p) fun _ => none := by
  have e := lawWith_abs (σ := Table Γ × (Bytes → Option Out)) (h := under (ro fun _ : Bytes => Common.unif Out) (keeps Ora.law)) merged
    (h' := ro (hashLaws Γ)) (fun x u => ?_) p (fun _ => none, fun _ => none)
  · have z : merged (Γ := Γ) (fun _ => none, fun _ => none) = fun _ => none := by funext x; cases x <;> rfl
    rw [z] at e
    refine ext_mean fun φ => ?_
    rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
    refine ((congrArg (mean · fun r => φ r.1) e.symm).trans (mean_map ..)).trans (Eq.symm ?_)
    refine (mean_lawWith_map (ro fun _ : Bytes => Common.unif Out) (fun r => φ r.1) Prod.fst (p.serve (keeps Ora.law) fun _ => none) _).trans ?_
    exact mean_lawWith_serve (ro fun _ : Bytes => Common.unif Out) (keeps Ora.law) p _ _ fun r => φ r.1.1
  · rcases x with x | z
    · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]
      rcases h : u.2 x with _ | v
      · rw [ro_none _ h, ro_none (hashLaws Γ) (z := .inl x) (T := merged u) h]
        rw [PMF.map_comp]; refine congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk v) ?_)
        dsimp only [comp]; convert merged_hash u x (some v)
      · rw [ro_some _ h, ro_some (hashLaws Γ) (z := .inl x) (T := merged u) h, PMF.pure_map]; rfl
    · simp only [under, keeps]
      rcases h : u.1 z with _ | v
      · rw [ro_none (hashLaws Γ) (z := .inr z) (T := merged u) h]
        simp only [lawWith_map, lawWith_sample, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk v) (merged_ora u z _))
      · rw [ro_some (hashLaws Γ) (z := .inr z) (T := merged u) h]
        simp only [lawWith_pure, PMF.pure_map]
/-- Under a function in place of the hash, the kept oracles are the table. -/
theorem fixed_kept (g : Bytes → Out) (p : OnHashes Γ α) (t : Table Γ) :
    fixed (V := fun _ => Out) g (p.serve (keeps Ora.law) t) = lawWith (tabled g) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih =>
    rw [Prog.serve, ← Prog.bind_eq, fixed_bind, lawWith]; simp only [ih]; congr 1
    rcases x with x | z
    · exact (fixed_map ..).trans (PMF.pure_map ..)
    · simp only [keeps, tabled]
      cases t z with
      | none => exact (fixed_map ..).trans (congrArg _ (fixed_sample ..))
      | some v => rfl
instance (x : Bytes ⊕ Ora Γ) : Countable (Hashes Γ x) := by
  rcases x with _ | z
  · infer_instance
  · cases z <;> infer_instance
/-- A bound under each function in place of the hash, for a program with the same chance under all fixed oracles. -/
theorem pr_le {p p' : OnHashes Γ Prop} (same : ∀ G, fixed G p = fixed G p') {q : P Prop} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ g, mean (lawWith (tabled g) p' fun _ => none) (fun r => ind r.1) ≤ fixed (V := fun _ => Out) g q True + .ofReal e) :
    (world Γ).Pr p ≤ Pr q + e := by
  have a : lazy (hashLaws Γ) p (fun _ => none) True ≤ lazy (hashLaws Γ) p' (fun _ => none) True := by
    rw [← mean_ind_true, ← mean_ind_true]; exact averaged _ _ _ _ (hashLaws Γ) p p' ind ind fun G => by rw [same]
  have z (g : Bytes → Out) : fixed (V := fun _ => Out) g (pure False) True = 0 := (mean_ind_true _).symm.trans (by simp [fixed_pure])
  have z' : lazy (fun _ : Bytes => Common.unif Out) (pure False) (fun _ => none) True = 0 :=
    (mean_ind_true _).symm.trans ((mean_pure _ _).trans ind_false)
  have b := Whole.lift (fun _ : Bytes => Common.unif Out) (aside Ora.law p') q (pure False) (pure False) 1 (.ofReal e) fun g => by
    rw [z, add_zero, add_zero, one_mul, aside, fixed_map, fixed_kept, ← mean_ind_true, mean_map]; exact h g
  rw [z', add_zero, add_zero, one_mul, ← lazy_laws, ← law_eq_lazy] at b
  have c : (world Γ).env.law p = lazy (hashLaws Γ) p fun _ => none := (congrArg (Env.law · p) env_world).trans (Env.law_random ..)
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) he ((le_of_eq (congrArg (· True) c)).trans (a.trans b))

variable (U : PieceSet Γ.ρ) (k : Public) (j : Party Γ.ρ)
/-- Early reads change nothing under fixed oracles. -/
theorem fixed_reading (G : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) (p : OnInner Γ α) (s : Left Γ) :
    (fixed G (p.serve (reading U k j) s)).map (fun r => (r.1, r.2.1)) = fixed G (p.serve (watched U k) s.1) := by
  have one (l : PMF Unit) : l = .pure () := by
    rw [← PMF.bind_pure l]; exact PMF.bind_const l (.pure ())
  have step (y : Inner Γ) (s : Left Γ) : (fixed G (reading U k j y s)).map (fun r => (r.1, r.2.1)) = fixed G (watched U k y s.1) := by
    rw [reading, fixed_bind, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_pure _)
    split
    · split
      · split
        · rw [fixed_bind, one (fixed G _), PMF.pure_bind, fixed_pure, PMF.pure_map]
        · rw [fixed_pure, PMF.pure_map]
      · rw [fixed_pure, PMF.pure_map]
    · rw [fixed_pure, PMF.pure_map]
  induction p generalizing s with
  | ret a => exact PMF.pure_map ..
  | draw l f ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask y f ih =>
    rw [Prog.serve, Prog.serve, ← Prog.bind_eq, ← Prog.bind_eq, fixed_bind, fixed_bind, PMF.map_bind, ← step, PMF.bind_map]
    simp only [ih]; rfl
theorem tabled_accepts (g : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) (t : Table Γ) :
    lawWith (tabled g) (accepts (M := OnHashes Γ) (world Γ).hash 75 pk m σ) t = .pure (acc g pk m σ, t) := by
  have all (h : Bytes → OnHashes Γ Out) (e : ∀ x (t : Table Γ), lawWith (tabled g) (h x) t = .pure (g x, t)) :
      lawWith (tabled g) (accepts h 75 pk m σ) t = .pure (acc g pk m σ, t) := by
    simp only [accepts, verify, recompute, digest, lawWith_seq, e, PMF.pure_bind, lawWith_pure, acc, muOf]
  exact all _ fun x t => lawWith_call ..

variable (n : Numbers) (B : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The real run with its watch and its early reads. -/
def readingRun : OnHashes Γ (Result Γ × Watch Γ × Public) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (passing Γ); let K ← sample (Common.unif (Keys Γ))
  let k := (keyOf d a).pub
  let r ← (outer U n.Qa n.Qs k B d K).serve (reading U k j) ((real₀ k d K, watch₀ U K), ∅)
  pure (r.1, r.2.1.2, k)
theorem fixed_run (G : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) : fixed G (watchedRun n U B) = fixed G (readingRun U j n B) := by
  simp only [watchedRun, readingRun, fixed_bind, fixed_sample]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg _ (funext fun K => ?_)))
  rw [← fixed_reading U _ j G _ (_, ∅), PMF.bind_map]; rfl
theorem mean_run (g : Bytes → Out) (φ : (Result Γ × Watch Γ × Public) × Table Γ → ℝ≥0∞) :
    mean (lawWith (tabled g) (readingRun U j n B) fun _ => none) φ = overKeys fun d a K =>
      mean (leftRun n U B g j d a K) fun r => φ ((r.1, r.2.1.1.2, (keyOf d a).pub), r.2.2) := by
  simp only [readingRun, mean_lawWith_sample_seq]
  simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_pure]; rfl

/-- The verdict at the end of a run with no stop. -/
def verdict (r : Result Γ × Watch Γ × Public) : OnHashes Γ Prop := accepts (M := OnHashes Γ) (world Γ).hash 75 r.2.2.pk
  r.1.1.msg r.1.1.sig >>= fun ok => pure (ok ∧ Unsigned r.2.2 r.1 ∧ r.2.1.stop = none)
theorem mean_verdict (g : Bytes → Out) (r : Result Γ × Watch Γ × Public) (t : Table Γ) :
    mean (lawWith (tabled g) (verdict r) t) (fun r => ind r.1) =
      ind (acc g r.2.2.pk r.1.1.msg r.1.1.sig ∧ Unsigned r.2.2 r.1 ∧ r.2.1.stop = none) := by
  rw [verdict, mean_lawWith_seq, tabled_accepts, mean_pure, mean_lawWith_pure]
theorem cleanWin_eq : cleanWin n U B = (world Γ).Pr (watchedRun n U B >>= verdict : OnHashes Γ Prop) := rfl
theorem mean_clean (g : Bytes → Out) :
    mean (lawWith (tabled g) (readingRun U j n B >>= verdict) fun _ => none) (fun r => ind r.1) =
      overKeys fun d a K => mean (leftRun n U B g j d a K) fun r => ind (LeftWin g (keyOf d a).pub r) := by
  rw [mean_lawWith_seq]; simp only [mean_verdict]; rw [mean_run]; rfl

theorem stopped_eq (c : Cause Γ) : stopped n U B c =
    (world Γ).Pr ((fun r => r.2.1.stop = some c) <$> watchedRun n U B : OnHashes Γ Prop) := rfl
theorem mean_stopped (g : Bytes → Out) (c : Cause Γ) :
    mean (lawWith (tabled g) ((fun r => r.2.1.stop = some c) <$> readingRun U j n B) fun _ => none) (fun r => ind r.1) =
      overKeys fun d a K => mean (leftRun n U B g j d a K) fun r => ind (r.2.1.1.2.stop = some c) := by
  rw [mean_lawWith_map, mean_run]

theorem lift : Lift := by
  intro Γ n U B _ j p e he
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · rw [cleanWin_eq]
    refine pr_le (p' := readingRun U j n B >>= verdict) (fun G => by rw [fixed_bind, fixed_bind, fixed_run U j]) he fun g => ?_
    rw [mean_clean]; exact h g
  · rw [stopped_eq]
    refine pr_le (p' := (fun r => r.2.1.stop = some c) <$> readingRun U j n B)
      (fun G => by rw [fixed_map, fixed_map, fixed_run U j]) he fun g => ?_
    rw [mean_stopped]; exact h g

end Glaze.Game.Joined.Sess

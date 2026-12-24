import AllLive.Proof.Sessions.Shared
import Rime.Proof.OpenSessions.RenewLaw
/-! # Draws of Sample: first whether all succeed, then the values -/
noncomputable section
namespace AllLive.Proof.Redraw
open Classical Function Common Common.Hop Couple
open scoped ENNReal
open Rime (B Strings gaussianSample)
open Rime.Sess.Renew (rate mean_each_given mean_each_map each_unif mean_succ)
variable {G : Setting} {Q σ α β : Type} {R : Q → Type} (h : Host R σ) (t : σ)

theorem avg_draws (l : PMF α) (g : α → β) (n : ℕ) (F : (Fin n → β) × σ → ℝ≥0∞) :
    avg (lawWith h (each n fun _ => g <$> sample l) t) F = avg (each n fun _ => l.map g) fun x => F (x, t) := by
  induction n with
  | zero => exact (avg_pure ..).trans (avg_pure (Fin.elim0 : Fin 0 → β) fun x => F (x, t)).symm
  | succ n ih =>
    have e : avg (each (n + 1) fun _ => l.map g) (fun x => F (x, t)) =
        avg l fun a => avg (each n fun _ => l.map g) fun w => F (Fin.cons (g a) w, t) := (mean_succ _ _).trans (mean_map l g _)
    refine (avg_bind' l _ F).trans (Eq.trans (congrArg _ (funext fun a => ?_)) e.symm)
    refine (congrArg (avg · F) (lawWith_bind (each n fun _ => g <$> sample l) _ t)).trans ((avg_bind' ..).trans ?_)
    exact (congrArg _ (funext fun r => avg_pure _ F)).trans (ih _)
/-- The values of `n` calls of Sample, given that none fails. -/
def many (n : ℕ) (v₁ v₂ : ℕ × ℕ) : PMF (Fin n → Pair) := each n fun _ => sampLaw v₁ v₂
theorem avg_whole (n : ℕ) (v₁ v₂ : ℕ × ℕ) (c : ℝ≥0∞) (F : (Fin n → Pair) → ℝ≥0∞) :
    avg (each n fun _ => (unif Strings).map (gaussianSample v₁ v₂)) (fun y => (whole y).elim c F) =
      avg (Outer.succeeds n v₁ v₂) fun ok => if ok then avg (many n v₁ v₂) F else c := by
  let μ := (unif Strings).map (gaussianSample v₁ v₂)
  have split (F : (Fin n → Pair) → ℝ≥0∞) : avg (each n fun _ => μ) (fun y => (whole y).elim c F) =
      rate μ (·.isSome) ^ n * avg (many n v₁ v₂) F + mean (each n fun _ => μ) fun y => if ∀ k, (y k).isSome then 0 else c := by
    have e : avg (many n v₁ v₂) F = mean (each n fun _ => given μ (·.isSome)) fun y => F fun k => (y k).getD 0 := mean_each_map _ _ F
    rw [e, ← mean_each_given, ← mean_add]
    exact congrArg _ (funext fun y => by unfold whole; split <;> simp)
  have e := split fun _ => avg (many n v₁ v₂) F
  rw [Hop.avg_const] at e
  rw [split, ← e, Outer.succeeds, avg_map', ← each_unif]
  refine (mean_each_map _ _ _).trans (congrArg _ (funext fun X => ?_))
  cases whole fun k => gaussianSample v₁ v₂ (X k) <;> rfl
/-- The pads and coins of a Flag, or nothing if a draw fails. -/
def tests (G : Setting) (exact : Bool) : Prog Q R (Option (Fin G.r.K → ℤ × B 8)) := do
  if ← sample (Outer.succeeds G.r.padDraws (2 ^ 31, 1) (1, 1)) then some <$> sample (testLaw G.r exact) else pure none
/-- The mean of `F` over these. -/
def testMean (G : Setting) (F : Option (Fin G.r.K → ℤ × B 8) → ℝ≥0∞) : ℝ≥0∞ :=
  avg (Outer.succeeds G.r.padDraws (2 ^ 31, 1) (1, 1)) fun ok => if ok then avg (testLaw G.r false) (fun u => F (some u)) else F none
theorem testMean_mono {F F' : Option (Fin G.r.K → ℤ × B 8) → ℝ≥0∞} (e : ∀ x, F x ≤ F' x) : testMean G F ≤ testMean G F' :=
  avg_le_avg fun ok _ => by cases ok <;> [exact e _; exact avg_le_avg fun _ _ => e _]
theorem avg_tests (F) : avg (lawWith h (tests G false) t) F = testMean G fun x => F (x, t) :=
  (avg_bind' ..).trans (congrArg _ (funext fun
    | false => avg_pure ..
    | true => (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))))
theorem avg_early (h : Host (Low.Ans (G := G)) σ) (b gid i a lb F) :
    avg (lawWith h (early.test b gid i a lb) t) F = testMean G fun x => F (x, t) := by
  refine (congrArg (avg · F) (lawWith_bind (each G.r.padDraws fun _ => gaussianSample (2 ^ 31, 1) (1, 1) <$> sample (unif Strings)) _ t)).trans
    ((avg_bind' ..).trans ((avg_draws ..).trans ?_))
  have one (y : Fin G.r.padDraws → Option Pair) : avg (lawWith h (sample (unif (Fin G.r.K → B 8)) >>= fun coins =>
      pure ((whole y).map fun g k => (padOf G.r g k, coins k))) t) F =
      (whole y).elim (F (none, t)) fun g => avg (unif (Fin G.r.K → B 8)) fun coins => F (some fun k => (padOf G.r g k, coins k), t) := by
    refine (avg_bind' ..).trans ((congrArg _ (funext fun _ => avg_pure ..)).trans ?_)
    cases whole y with
    | none => exact Hop.avg_const _ (F (none, t))
    | some g => rfl
  refine (congrArg _ (funext one)).trans ((avg_whole ..).trans (congrArg _ (funext fun
    | false => rfl
    | true => ?_)))
  refine Eq.symm ((avg_bind' ..).trans ((avg_map' ..).trans (congrArg _ (funext fun g => (avg_bind' ..).trans ?_))))
  exact congrArg _ (funext fun _ => avg_pure ..)
theorem avg_late (h : Host (Low.Ans (G := G)) σ) (b gid i n F) : avg (lawWith h (late.close b gid i n) t) F =
    avg (Outer.succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)) fun ok => if ok then avg (many G.r.K (32 * G.r.V, 1) (G.r.V, 1)) fun y =>
      avg (unif (Dig × G.r.Wraps)) fun v => F (some ⟨n, 0, y, 0, v.1, cellsOf b.k.a.2 y + v.2⟩, t) else F (none, t) := by
  refine (congrArg (avg · F) (lawWith_bind (nonces byDraw b gid i n 0) _ t)).trans ((avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (lawWith_map ..)).trans ((avg_map' ..).trans
    ((avg_draws h t (unif Strings) (gaussianSample (32 * G.r.V, 1) (G.r.V, 1)) G.r.K _).trans (Eq.trans ?_ (avg_whole ..))))
  refine congrArg _ (funext fun y => ?_)
  cases whole y with
  | none => exact avg_pure ..
  | some x => exact (avg_bind' ..).trans (congrArg _ (funext fun v => avg_pure ..))
theorem avg_pairs {γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (p : PMF γ) (F : γ → α × β → ℝ≥0∞) :
    avg p (fun x => avg (unif (α × β)) (F x)) = avg (unif α) fun a => avg p fun x => avg (unif β) fun b => F x (a, b) :=
  (congrArg (mean p) (funext fun x => mean_unif_prod (F x))).trans (mean_comm ..)
end AllLive.Proof.Redraw

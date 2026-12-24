import Common.Hops.Proof.Tools
import Moulin.Proof.Lines.Chain.DitherStep
import Moulin.Proof.Lines.Chain.Plan
open Common Common.Hop Shared.Games.Lifted Shared.Gauss
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal

namespace OnCore
def start : Common.P (Mat × Pair × State) := do
  let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (image A s))
def host (C : Caps) (m : Mode) (x : Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2
def last (good : Bool) (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good n.1 σ.2.A))) <$> ending o σ.2
theorem core_eq (C m good) : core C m good = Game.on (fun _ : Bytes => unif Out) start (host C m) (last good) := rfl
variable (C : Caps) (m : Mode) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (t : Attempts) (set : Cover)
def run (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) := fixed g (host C m x σ)
theorem run_f (y σ) : run C m g (.f y) σ = PMF.pure ((σ.2.set y).getD (g y), σ) := by
  simp only [run, host, reply, read]
  cases σ.2.set y <;> rfl
theorem run_opens (cls rho) : run C m g (.opens cls rho) (s, ⟨A, T, none, t, set⟩) =
    PMF.pure (some T, s, ⟨A, T, some (cls, rho), t, set⟩) := by
  simp only [run, host, reply, if_true]; rfl
theorem run_named (cls rho n) : run C m g (.opens cls rho) (s, ⟨A, T, some n, t, set⟩) =
    PMF.pure (none, s, ⟨A, T, some n, t, set⟩) := by
  simp only [run, host, reply, reduceCtorEq, if_false]; rfl
theorem run_unnamed (u) : run C m g (.use u) (s, ⟨A, T, none, t, set⟩) = PMF.pure (none, s, ⟨A, T, none, t, set⟩) := rfl
theorem run_use (u n) : run C m g (.use u) (s, ⟨A, T, some n, t, set⟩) =
    (ans (code C m s n.1.row ⟨n.2, A, high T⟩ T) g u (t, set)).map fun o => (o.1, s, ⟨A, T, some n, o.2.1, o.2.2⟩) := by
  obtain ⟨cls, rho⟩ := n
  simp only [run, host, reply, ans, fixed_map', PMF.map_comp, State.pk]
  congr 1
  funext o; cases o <;> rfl

def Dead (σ : Pair × State) : Prop := ∃ n, σ.2.named = some n ∧ ¬ Good n.1 σ.2.A
theorem stay (x σ) (d : Dead σ) : ∀ r ∈ (run C m g x σ).support, Dead r.2 := by
  obtain ⟨s, A, T, _, t, set⟩ := σ
  obtain ⟨n, rfl, bad⟩ := d
  intro r hr
  cases x with
  | f y => rw [run_f] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | opens cls rho => rw [run_named] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | use u => rw [run_use] at hr; obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨n, rfl, bad⟩
theorem lost (o σ) (d : Dead σ) : fixed g (last true o σ) true = 0 := by
  obtain ⟨n, e, bad⟩ := d
  rw [last, decide_eq_false fun h => bad ((h n e).2 rfl), fixed_map', PMF.apply_eq_zero_iff]
  intro h
  obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp at hb

variable (κ : Row → Pair → Mat → Kernel)
def filled (j : Pair × State) : PMF (Pair × State) := match j.2.named with
  | some n => (fillT (κ n.1.row j.1 j.2.A) j.2.tries).map fun t => (j.1, { j.2 with tries := t })
  | none => PMF.pure j
def Inv (j : Pair × State) : Prop :=
  (j.2.named = none → j.2.tries = ⟨[], [], []⟩) ∧ (keys j.2.tries.blocks).Nodup ∧ j.2.T = image j.2.A j.1
theorem mean_named (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, t, set⟩)) G =
    mean (fillT (κ n.1.row s A) t) fun u => G (s, ⟨A, T, some n, u, set⟩) := mean_map _ _ _
theorem mean_unnamed (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, none, t, set⟩)) G =
    G (s, ⟨A, T, none, t, set⟩) := mean_pure _ _
theorem mean_empty (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩)) G =
    G (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩) := by
  simp only [mean_named, fillT, fillL, mean_map, mean_pure]
theorem mean_last (good o j) : mean (filled κ j) (fun σ => fixed g (last good o σ) true) = fixed g (last good o j) true := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j
  · exact mean_pure _ _
  · rw [mean_named, fillT, mean_map]
    exact (mean_congr _ fun _ _ => (rfl : _ = fixed g (last good o (s, ⟨A, T, some n, t, set⟩)) true)).trans (mean_const _ _)
theorem mean_f (y j) (F : (Ask.f y).Reply × Pair × State → ℝ≥0∞) :
    mean (filled κ j) (fun σ => mean (run C m g (.f y) σ) F) =
    mean (filled κ j) fun σ => F ((j.2.set y).getD (g y), σ) := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j <;> simp only [run_f, mean_pure, mean_named, mean_unnamed]
end OnCore
open Moulin.Proof.Lines.Chain.Dither.OnCore

theorem core_le (T : Tools) (C : Caps) (m m' : Mode) (κ κ' : Row → Pair → Mat → Kernel) (W : Weight)
    (one : ∀ n k, 1 ≤ W n k) (top : W 0 0 ≠ ⊤)
    (step : ∀ g (cls : Class) rho A s u, Good cls A → Step (κ cls.row s A) (κ' cls.row s A) W
      (ans (code C m s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C m' s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)) (B : Inner) :
    (core C m true).chance B ≤ (W 0 0).toReal * (core C m' true).chance B := by
  have a := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m) (last true) B
  have b := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m') (last true) B
  have := a.2.2 (play start (host C m) (last true) B) (play start (host C m') (last true) B) (pure false)
    (W 0 0) 0 top ENNReal.zero_ne_top fun g => by
    rw [a.1 g, b.1 g, ← Core.avg_mul]
    refine le_add_right (le_add_right (Core.avg_mono_on fun y hy => ?_))
    simp only [start, fixed_bind', fixed_sample', fixed_pure', PMF.mem_support_bind_iff] at hy
    obtain ⟨A, -, s, -, hy⟩ := hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    have := val_fill (h := run C m g) (h' := run C m' g)
      (fin := fun o σ => fixed g (last true o σ) true) (fin' := fun o σ => fixed g (last true o σ) true)
      (filled κ) (filled κ') (fun j => W j.2.tries.blocks.length j.2.tries.mus.length) Dither.OnCore.Inv Dead (stay C m g) (lost g)
      (fun o j _ => by rw [mean_last, mean_last]; exact le_mul_of_one_le_left' (one _ _)) ?_ (B A)
      (s, State.start A (image A s)) ⟨fun _ => rfl, List.nodup_nil, rfl⟩
    · rwa [State.start, mean_unnamed, mean_unnamed] at this
    rintro x F F' dead H ⟨s, A, T, n, t, set⟩ ⟨empty, k, (rfl : T = image A s)⟩
    cases x with
    | f y => rw [mean_f, mean_f]; exact H _ _ ⟨empty, k, rfl⟩
    | opens cls rho =>
      rcases n with _ | n
      · obtain rfl := empty rfl
        have := H (some (image A s)) (s, ⟨A, image A s, some (cls, rho), ⟨[], [], []⟩, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_empty, mean_unnamed, run_opens, mean_pure] using this
      · have := H none (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named, run_named, mean_pure] using this
    | use u =>
      rcases n with _ | n
      · have := H none (s, ⟨A, image A s, none, t, set⟩) ⟨empty, k, rfl⟩
        simpa only [mean_unnamed, run_unnamed, mean_pure] using this
      simp only [mean_named, run_use, mean_map]
      by_cases G : Good n.1 A
      · refine step g n.1 n.2 A s u G (fun o => F (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩))
          (fun o => F' (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩)) (fun v t set k => ?_) t set k
        have := H v (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named] using this
      · refine le_trans (mean_le _ fun _ _ => mean_le _ fun o _ => ?_) zero_le
        exact (dead (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩) ⟨n, rfl, G⟩).le
  rw [core_eq, core_eq, a.2.1, b.2.1]
  simpa [lazy_pure] using this
end Moulin.Proof.Lines.Chain.Dither

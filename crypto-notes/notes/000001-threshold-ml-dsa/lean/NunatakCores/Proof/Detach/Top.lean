import NunatakCores.Proof.Detach.Laws
/-! # Each attempt in turn moves to copies of its items -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} (Q : ℕ) (A : Adversary p (Bytes × Sig))

theorem fixed_draw_seq {α : Type} (g : Bytes → Out) (l : PMF α) (f : α → P Prop) :
    fixed (V := fun _ => Out) g (sample l >>= f) True = mean l fun a => fixed (V := fun _ => Out) g (f a) True := by
  simp only [fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
theorem mean_ideal (φ : Key → ℝ≥0∞) :
    mean (ideal Stock.key) φ = mean (unif (Rho × Mat)) fun a => mean Stock.key fun s => φ (a, s) := by
  simp only [ideal, mean_bind', mean_pure']
/-- A term of MLWE in the random oracle model, as a difference of two chances. -/
theorem mlwe_eq (χ : PMF Pair) (D : Rho × Mat → Vec 6 Fq → P Prop) : World.rom.mlwe χ D =
    Pr (sample (unif (Rho × Mat)) >>= fun a => sample χ >>= fun e => D a (image a.2 e)) -
      Pr (sample (unif (Rho × Mat)) >>= fun a => sample (unif _) >>= D a) := by
  rw [← World.rom_pr, ← World.rom_pr]; rfl

/-- The game in which attempts before `k` read copies. -/
def hybrid (k : ℕ) : P Prop := do
  let key ← sample (ideal Stock.key)
  play Q A key (mix key.1.2 k (trueEntry key.1.2)) fun _ => True
theorem mix_zero (M : Mat) : mix (p := p) M 0 (trueEntry M) = fun _ => trueEntry M := by
  funext j; simp [mix]
theorem mix_succ (M : Mat) (k : ℕ) : mix (p := p) M (k + 1) (trueEntry M) = mix M k (copyEntry M) := by
  funext j
  simp only [mix, Nat.lt_succ_iff_lt_or_eq, ite_self]
  by_cases h : j < k <;> by_cases h' : j = k <;> simp [h, h']
/-- The solver, as a program on the hash. -/
def detachP (copies : Bool) (k : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) : P Prop := detach Q A copies k a b
theorem fixed_detach (g : Bytes → Out) (copies : Bool) (k : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    fixed (V := fun _ => Out) g (detachP Q A copies k a b) True = mean Stock.key fun s =>
      value Q (direct g (a, s) (mix a.2 k (probeEntry a.2 copies b))) {} (shut g A) (onLost k (wins g (Key.pub (a, s)).pk)) := by
  exact (fixed_draw_seq g Stock.key fun s => play Q A (a, s) (mix a.2 k (probeEntry a.2 copies b)) (·.Lost k)).trans
    (congrArg _ (funext fun s => play_eq g Q A (a, s) _ _))

theorem fixed_uniform (hu : UniformViews) (hs : StepBlind) (g : Bytes → Out) (k : ℕ) (a : Rho × Mat) :
    fixed (V := fun _ => Out) g (sample (unif _) >>= detachP Q A false k a) True =
      fixed (V := fun _ => Out) g (sample (unif _) >>= detachP Q A true k a) True := by
  simp only [fixed_draw_seq, fixed_detach]
  rw [mean_comm, mean_comm (unif _)]
  refine congrArg _ (funext fun s => ?_)
  rw [value_uniform g (a, s) false _ hu (wins_le_one g _), value_uniform g (a, s) true _ hu (wins_le_one g _)]
  exact hs p Q k g (a, s) _ _ _ (wins_le_one g _)
theorem detachedClaim (hu : UniformViews) (hs : StepBlind) : Detached := fun _ Q A k a _ =>
  le_antisymm (pr_le _ _ fun g => (fixed_uniform Q A hu hs g k a).le) (pr_le _ _ fun g => (fixed_uniform Q A hu hs g k a).ge)

theorem hybrid_hop (hb : Behind) (hu : UniformViews) (hr : StepRedraw) (hs : StepBlind) (ok : p.Ok) (k : ℕ) :
    Pr (hybrid Q A k) - Pr (hybrid Q A (k + 1)) ≤
      World.rom.mlwe p.mask (detach Q A false k) - World.rom.mlwe p.mask (detach Q A true k) := by
  have h1 := pr_add_le (hybrid Q A k)
    (sample (unif (Rho × Mat)) >>= fun a => sample p.mask >>= fun e => detachP Q A true k a (image a.2 e)) (hybrid Q A (k + 1))
    (sample (unif (Rho × Mat)) >>= fun a => sample p.mask >>= fun e => detachP Q A false k a (image a.2 e)) le_rfl fun g => by
      simp only [hybrid, fixed_draw_seq, fixed_detach, mean_ideal, play_eq, ind_pos trivial, mul_one, mix_succ,
        ENNReal.ofReal_zero, add_zero, ← mean_add]
      refine mean_mono _ fun a _ => ?_
      rw [mean_comm p.mask, mean_comm p.mask, ← mean_add, ← mean_add]
      exact mean_mono _ fun s _ => value_hop g (a, s) _ hb hu hr ok (wins_le_one g _)
  have h2 := pr_le (sample (unif (Rho × Mat)) >>= fun a => sample (unif _) >>= detachP Q A false k a)
    (sample (unif (Rho × Mat)) >>= fun a => sample (unif _) >>= detachP Q A true k a) fun g => by
      rw [fixed_draw_seq, fixed_draw_seq]
      exact mean_mono _ fun a _ => (fixed_uniform Q A hu hs g k a).le
  have e1 := mlwe_eq p.mask (detachP Q A false k)
  have e2 := mlwe_eq p.mask (detachP Q A true k)
  change _ ≤ World.rom.mlwe p.mask (detachP Q A false k) - World.rom.mlwe p.mask (detachP Q A true k)
  linarith

theorem hybrid_last : Pr (hybrid Q A Q) ≤ Pr (detached Q A) := pr_le _ _ fun g => by
  simp only [hybrid, detached, fixed_draw_seq, play_eq]
  refine mean_mono _ fun key _ => value_le' (Rel := fun _ V V' => V = V') ?_ rfl _ fun r => mul_le_one' (wins_le_one g _ r) (ind_le_one _)
  rintro x s V _ - h rfl
  have : direct g key (mix key.1.2 Q (trueEntry key.1.2)) x s V = direct g key (fun _ => copyEntry key.1.2) x s V := by
    cases x with
    | enter a π R => simp only [direct_enter, mix, if_pos h.2.1]
    | _ => rfl
  exact (Coupled.of_eq this).mono (by rintro r _ rfl; exact ⟨rfl, rfl⟩) le_rfl le_rfl

theorem detachPhase (hb : Behind) (hu : UniformViews) (hr : StepRedraw) (hs : StepBlind) : DetachPhase := fun p Q A ok => by
  have h0 : game Q A = hybrid Q A 0 := by simp only [game, hybrid, mix_zero]
  have h1 := sum_le_sum fun k (_ : k ∈ range Q) => hybrid_hop Q A hb hu hr hs ok k
  rw [sum_range_sub' fun k => Pr (hybrid Q A k)] at h1
  have h2 := hybrid_last Q A
  rw [h0]; linarith
end NunatakCores

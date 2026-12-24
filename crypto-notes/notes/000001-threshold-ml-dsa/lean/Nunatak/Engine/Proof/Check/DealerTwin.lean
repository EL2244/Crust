import Common.Tools.Same
import Common.Tools.Mean
/-! # Two programs that read one uniform draw through a bijection

Two programs draw a uniform value and then make calls that read it. Suppose that along each sequence of answers some
bijection of the draw turns the calls and the result of the first program into those of the second. Then the two programs
agree under every host, although the bijection depends on answers that come after the first call that reads the draw. The
proof weighs each draw by the chance of the answers so far, and changes the variable once, at the end. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Function Common
open scoped ENNReal

variable {Q Ω α β : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω]

/-- The two families of programs have one mean over a uniform draw, under any two weights that each bijection with the
property `Ok` carries onto each other. -/
def Twin (P P' : Ω → Prog Q R β) (Ok : (Ω ≃ Ω) → Prop) : Prop :=
  ∀ (τ : Type) (h : (x : Q) → τ → PMF (R x × τ)) (s : τ) (G : β × τ → ℝ≥0∞) (W W' : Ω → ℝ≥0∞),
    (∀ e, Ok e → ∀ σ, W' (e σ) = W σ) →
    mean (unif Ω) (fun σ => W σ * mean (lawWith h (P σ) s) G) =
      mean (unif Ω) (fun σ => W' σ * mean (lawWith h (P' σ) s) G)

theorem mean_mul_tsum {ι : Type} (p : PMF Ω) (c : Ω → ℝ≥0∞) (f g : Ω → ι → ℝ≥0∞) :
    mean p (fun σ => c σ * ∑' r, f σ r * g σ r) = ∑' r, mean p (fun σ => c σ * f σ r * g σ r) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun r => tsum_congr fun σ => by ring

namespace Twin

theorem mono {P P' : Ω → Prog Q R β} {Ok Ok' : (Ω ≃ Ω) → Prop} (t : Twin P P' Ok) (i : ∀ e, Ok e → Ok' e) :
    Twin P P' Ok' := fun τ h s G W W' hW => t τ h s G W W' fun e he => hW e (i e he)

/-- A step that reads the draw: the bijection must carry the first program's step onto the second's. -/
theorem bind {x x' : Ω → Prog Q R α} {K K' : Ω → α → Prog Q R β} {Ok : (Ω ≃ Ω) → Prop}
    (t : ∀ a, Twin (fun σ => K σ a) (fun σ => K' σ a) fun e => Ok e ∧ ∀ σ, x' (e σ) = x σ) :
    Twin (fun σ => x σ >>= K σ) (fun σ => x' σ >>= K' σ) Ok := by
  intro τ h s G W W' hW
  simp only [mean_lawWith_seq]
  have e1 : ∀ (y : Ω → Prog Q R α) (L : Ω → α → Prog Q R β) (V : Ω → ℝ≥0∞),
      mean (unif Ω) (fun σ => V σ * mean (lawWith h (y σ) s) fun r => mean (lawWith h (L σ r.1) r.2) G) =
      ∑' r : α × τ, mean (unif Ω) (fun σ => V σ * lawWith h (y σ) s r * mean (lawWith h (L σ r.1) r.2) G) :=
    fun y L V => mean_mul_tsum (unif Ω) V (fun σ r => lawWith h (y σ) s r) fun σ r => mean (lawWith h (L σ r.1) r.2) G
  rw [e1, e1]
  exact tsum_congr fun r => t r.1 τ h r.2 G _ _ fun e he σ => by rw [hW e he.1 σ, he.2 σ]

/-- A step that does not read the draw. -/
theorem bind_const (x : Prog Q R α) {K K' : Ω → α → Prog Q R β} {Ok : (Ω ≃ Ω) → Prop}
    (t : ∀ a, Twin (fun σ => K σ a) (fun σ => K' σ a) Ok) :
    Twin (fun σ => x >>= K σ) (fun σ => x >>= K' σ) Ok :=
  bind (x := fun _ => x) (x' := fun _ => x) fun a => (t a).mono fun _ he => ⟨he, fun _ => rfl⟩

/-- The end: one bijection that carries every step also carries the result. -/
theorem pure {out out' : Ω → β} {Ok : (Ω ≃ Ω) → Prop} (e : Ω ≃ Ω) (he : Ok e) (ho : ∀ σ, out' (e σ) = out σ) :
    Twin (fun σ => (Pure.pure (out σ) : Prog Q R β)) (fun σ => Pure.pure (out' σ)) Ok := by
  intro τ h s G W W' hW
  simp only [mean_lawWith_pure]
  rw [← mean_unif_equiv e fun σ => W' σ * G (out' σ, s)]
  exact congrArg _ (funext fun σ => by rw [hW e he σ, ho σ])

/-- The two programs that draw the value first agree under every host. -/
theorem same {P P' : Ω → Prog Q R β} (t : Twin P P' fun _ => True) :
    (sample (unif Ω) >>= P).Same (sample (unif Ω) >>= P') := fun τ h s => ext_mean fun G => by
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  simpa only [one_mul] using t τ h s G (fun _ => 1) (fun _ => 1) fun _ _ _ => rfl

end Twin
end Nunatak.Engine.Check

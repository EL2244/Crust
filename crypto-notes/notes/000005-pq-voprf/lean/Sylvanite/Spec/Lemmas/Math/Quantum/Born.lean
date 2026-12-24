import Sylvanite.Spec.Lemmas.Math.Quantum.Wp
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-!
Relates the Born-rule law of measuring a state with an instrument to the weakest precondition of its Kraus program via
`Rep`, closed under pure, bind and sampling. Defines `permLin`.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum
variable {W : Type} [Fintype W] {α β : Type}
theorem Homog.normalize {f : Vec W → ℝ≥0∞} (hf : Homog f) (φ : Vec W) (ψ : Ket W) :
    nsq φ * f (normalize φ ψ).1 = f φ := by
  by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
  · have : nsq φ = 0 := by rw [nsq_eq_ofReal, h, ofReal_zero]
    rw [this, zero_mul, nsq_eq_zero.1 this, hf.zero]
  · have h0 : 0 ≤ ∑ w, ‖φ w‖ ^ 2 := by positivity
    have h1 : √(∑ w, ‖φ w‖ ^ 2) ≠ 0 := by rwa [ne_eq, Real.sqrt_eq_zero h0]
    have e : nsq φ = ‖((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ 2 := by
      rw [nsq_eq_ofReal, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
    have e' : (Quantum.normalize φ ψ).1 = fun w => φ w / (√(∑ w, ‖φ w‖ ^ 2) : ℝ) :=
      congrArg Subtype.val (dif_neg h)
    rw [e, e', ← hf]
    congr 1
    funext w
    have : ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

variable [DecidableEq W]

theorem Instr.ex_born (I : Instr W) (ψ : Ket W) {f : Fin I.n → Vec W → ℝ≥0∞}
    (hf : ∀ i, Homog (f i)) :
    Ex (I.born ψ) (fun o => f o.1 o.2.1) = ∑ i, f i (I.K i *ᵥ ψ.1) := by
  rw [Instr.born, ex_map, Ex, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [PMF.ofFintype_apply, ← nsq_eq_ofReal, (hf i).normalize]

/-- The Kraus program of an instrument. -/
noncomputable def Instr.kraus (I : Instr W) : KProg W (Fin I.n) :=
  .query ⟨I.n, fun i => (I.K i).mulVecLin⟩ .pure

omit [DecidableEq W]

/-- The law `p` of a result and a unit vector is that of the program `m` run on `ψ`. -/
def Rep (p : PMF (α × Ket W)) (m : KProg W α) (ψ : Vec W) : Prop :=
  ∀ f : α → Vec W → ℝ≥0∞, (∀ a, Homog (f a)) → Ex p (fun o => f o.1 o.2.1) = wp m f ψ

namespace Rep

theorem pure (a : α) (ψ : Ket W) : Rep (PMF.pure (a, ψ)) (.pure a) ψ.1 := fun _ _ => ex_pure _ _

theorem born [DecidableEq W] (I : Instr W) (ψ : Ket W) : Rep (I.born ψ) I.kraus ψ.1 :=
  fun _ hf => I.ex_born ψ hf

theorem bind {p : PMF (α × Ket W)} {m : KProg W α} {ψ} (h : Rep p m ψ)
    {q : α × Ket W → PMF (β × Ket W)} {k : α → KProg W β} (hk : ∀ a φ, Rep (q (a, φ)) (k a) φ.1) :
    Rep (p.bind q) (m >>= k) ψ := fun f hf => by
  rw [ex_bind, wp_bind, ← h _ fun a => .wp _ hf]
  exact ex_congr _ fun o _ => hk o.1 o.2 f hf

theorem sample (p : PMF β) {q : β → PMF (α × Ket W)} {k : β → KProg W α} {ψ}
    (h : ∀ b, Rep (q b) (k b) ψ) : Rep (p.bind q) (.sample p k) ψ := fun f hf => by
  rw [ex_bind, wp_sample]; exact ex_congr _ fun b _ => h b f hf

/-- The law of the result alone. -/
theorem ex_out {p : PMF (α × Ket W)} {m : KProg W α} {ψ} (h : Rep p m ψ) (g : α → ℝ≥0∞) :
    Ex p (fun o => g o.1) = wp m (out g) ψ := by
  rw [← h _ (Homog.out g)]; simp only [out, Ket.nsq_eq, mul_one]

end Rep

/-- The unitary of a permutation of the basis. -/
noncomputable def permLin (e : Equiv.Perm W) : Lin W := LinearMap.funLeft ℂ ℂ e.symm

theorem permLin_ket (e : Equiv.Perm W) (ψ : Ket W) : permLin e ψ.1 = (ψ.perm e).1 := rfl

end Sylvanite.Quantum

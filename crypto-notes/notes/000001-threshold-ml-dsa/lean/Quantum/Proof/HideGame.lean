import Quantum.Proof.HideGameState
import Common.Laws
import Common.Prog
import Common.Oracle
/-! # GameHide

Tables turns each chance of the game into an integral over fixed tables. At each table gameAt writes it as a mean over
the host's first states, where perState bounds it. The integrals of the naming programs are chances of naming a point
of the set, each at most μ. -/
noncomputable section
namespace Quantum.Hiding.Game
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q X Z α β : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type} {S : Regs}

theorem avg_ind (p : PMF Bool) : avg p (fun c => if c then 1 else 0) = p true := by
  simp [avg]

/-- The program of the game Hide, run on tables drawn as they are read. -/
def gameProg (C : Hide.Host R Y V) (b : Bool) (P : Hide.Player R Y β) (out : β → C.σ → Prog Z V Bool) : Prog Z V Bool :=
  do let r ← P.serve (C.answer b) (← C.start); out r.1 r.2
theorem chance_eq (C : Hide.Host R Y V) (b : Bool) (P : Hide.Player R Y β) (out : β → C.σ → Prog Z V Bool) :
    Hide.chance C b P out = (lazy C.ν (gameProg C b P out) (fun _ => none) true).toReal := rfl
theorem names_eq (C : Hide.Host R Y V) (P : Hide.Player R Y (Option X)) :
    Hide.names C P = (lazy C.ν (gameProg C false P fun o s => o.elim (pure false) (C.hit s)) (fun _ => none) true).toReal := rfl

/-- A chance of the game at fixed tables, as a mean over the host's first states. -/
theorem gameAt (C : Hide.Host R Y V) (g : (z : Z) → V z) (b : Bool) (P : Hide.Player R Y β)
    (out : β → C.σ → Prog Z V Bool) :
    fixed g (gameProg C b P out) true = ∑' s, fixed g C.start s * mean (H C g b) P s fun r => fixed g (out r.1 r.2) true := by
  show fixed g (C.start.bind fun s => (P.serve (C.answer b) s).bind fun r => out r.1 r.2) true = _
  rw [fixed_bind', PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [fixed_bind', fixed_serve, PMF.bind_apply]
  rfl

/-- A bound at each state carries to a weighted sum over states. -/
theorem tsum_combo {ι : Type} (w x y : ι → ℝ≥0∞) (u : ℕ → ι → ℝ≥0∞) (v : ℕ → ℕ → ι → ℝ≥0∞) (A B a : ℝ≥0∞) (N q J : ℕ)
    (h : ∀ s, x s ≤ A * (y s + ∑ c ∈ Finset.range N, u c s) + B * (a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, v c i s)) :
    ∑' s, w s * x s ≤ A * (∑' s, w s * y s + ∑ c ∈ Finset.range N, ∑' s, w s * u c s) +
      B * (a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, ∑' s, w s * v c i s) := by
  calc ∑' s, w s * x s
      ≤ ∑' s, w s * (A * (y s + ∑ c ∈ Finset.range N, u c s) +
          B * (a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, v c i s)) := ENNReal.tsum_le_tsum fun s => by gcongr; exact h s
    _ = _ := by
      simp only [mul_add, Finset.mul_sum, mul_left_comm (w _)]
      rw [ENNReal.tsum_add, ENNReal.tsum_add]
      simp only [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ENNReal.tsum_mul_left]

/-- A bound at each table carries to the integral. -/
theorem lintegral_combo {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (x y : Ω → ℝ≥0∞) (u : ℕ → Ω → ℝ≥0∞)
    (v : ℕ → ℕ → Ω → ℝ≥0∞) (A B a : ℝ≥0∞) (N q J : ℕ) (hy : Measurable y) (hu : ∀ c, Measurable (u c))
    (hv : ∀ c i, Measurable (v c i))
    (h : ∀ g, x g ≤ A * (y g + ∑ c ∈ Finset.range N, u c g) + B * (a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, v c i g)) :
    ∫⁻ g, x g ∂m ≤ A * (∫⁻ g, y g ∂m + ∑ c ∈ Finset.range N, ∫⁻ g, u c g ∂m) +
      B * (a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, ∫⁻ g, v c i g ∂m) := by
  refine (lintegral_mono h).trans (le_of_eq ?_)
  have m1 : Measurable fun g => ∑ c ∈ Finset.range N, u c g := Finset.measurable_sum _ fun c _ => hu c
  have mi (c : ℕ) : Measurable fun g => ∑ i ∈ Finset.range J, v c i g := Finset.measurable_sum _ fun i _ => hv c i
  have m2 : Measurable fun g => ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, v c i g :=
    Finset.measurable_sum _ fun c _ => mi c
  have m4 : Measurable fun g => y g + ∑ c ∈ Finset.range N, u c g := hy.add m1
  have m3 : Measurable fun g => A * (y g + ∑ c ∈ Finset.range N, u c g) := m4.const_mul A
  have m5 : Measurable fun g => a * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, v c i g := m2.const_mul a
  rw [lintegral_add_left m3, lintegral_const_mul A m4, lintegral_add_left hy, lintegral_const_mul B m5,
    lintegral_const_mul a m2, lintegral_finsetSum _ fun c _ => hu c, lintegral_finsetSum _ fun c _ => mi c]
  simp only [lintegral_finsetSum _ fun i _ => hv _ i]

/-- GameHide from the steps of its proof. -/
theorem gameHide_of (hc : Core) (hn : Names) (ht : Tables) (hf : Formed) : GameHide := by
  intro Q X α R Y S t ψ stem J q d N μ hψ hcap Z V C out ok hstem hid b lam hlam
  have hμ : 0 ≤ μ := ENNReal.toReal_nonneg.trans (hid (.ret none))
  obtain ⟨Ω, _, m, _, gv, _, hT⟩ := ht Z V C.ν
  have hI (p : Prog Z V Bool) : lazy C.ν p (fun _ => none) true = ∫⁻ g, fixed (gv g) p true ∂m := by
    have := (hT Bool p fun c => if c then 1 else 0).2
    simpa only [avg_ind] using this
  have hM (p : Prog Z V Bool) : Measurable fun g => fixed (gv g) p true := by
    have := (hT Bool p fun c => if c then 1 else 0).1
    simpa only [avg_ind] using this
  have hname (P : Hide.Player R Y (Option X)) :
      ∫⁻ g, fixed (gv g) (gameProg C false P fun o s => o.elim (pure false) (C.hit s)) true ∂m ≤ .ofReal μ := by
    rw [← hI]
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hμ).2 ((names_eq C P).symm ▸ hid P)
  have key := lintegral_combo m (fun g => fixed (gv g) (gameProg C b (t.shadow ψ) out) true)
    (fun g => fixed (gv g) (gameProg C (!b) (t.shadow ψ) out) true)
    (fun c g => fixed (gv g) (gameProg C false (atCall (fun c => !c matches .send _) nameOf t ψ c)
      fun o s => o.elim (pure false) (C.hit s)) true)
    (fun c i g => fixed (gv g) (gameProg C false (atSlot (fun f => pick stem f [] i) t ψ c)
      fun o s => o.elim (pure false) (C.hit s)) true)
    (.ofReal (1 + lam)) (.ofReal (1 + 1 / lam)) (4 * d) N q J (hM _) (fun c => hM _) (fun c i => hM _) (fun g => by
      simp only [gameAt]
      exact tsum_combo (fun s => fixed (gv g) C.start s) (fun s => mean (H C (gv g) b) (t.shadow ψ) s fun r => fixed (gv g) (out r.1 r.2) true)
        (fun s => mean (H C (gv g) !b) (t.shadow ψ) s fun r => fixed (gv g) (out r.1 r.2) true)
        (fun c s => mean (H C (gv g) false) (atCall (fun c => !c matches .send _) nameOf t ψ c) s (score C (gv g)))
        (fun c i s => mean (H C (gv g) false) (atSlot (fun f => pick stem f [] i) t ψ c) s (score C (gv g)))
        _ _ _ N q J fun s =>
        perState hc hn hf C ok (gv g) stem hstem t ψ hψ hcap _ (fun _ => PMF.coe_le_one _ _) s lam hlam b)
  have bound : ∫⁻ g, fixed (gv g) (gameProg C b (t.shadow ψ) out) true ∂m ≤ .ofReal (1 + lam) *
      (∫⁻ g, fixed (gv g) (gameProg C (!b) (t.shadow ψ) out) true ∂m + N * .ofReal μ) +
      .ofReal (1 + 1 / lam) * (4 * d * (q * (J * .ofReal μ))) := by
    refine key.trans ?_
    gcongr
    · exact (Finset.sum_le_sum fun c _ => hname _).trans (by simp)
    · calc _ ≤ ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, ENNReal.ofReal μ :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hname _
        _ = _ := by simp
  have fin : ∫⁻ g, fixed (gv g) (gameProg C (!b) (t.shadow ψ) out) true ∂m ≠ ⊤ := by rw [← hI]; exact PMF.apply_ne_top _ _
  rw [chance_eq, chance_eq, hI, hI]
  have lam1 : 0 ≤ 1 + lam := by linarith
  have lam2 : 0 ≤ 1 + 1 / lam := by positivity
  refine (ENNReal.toReal_mono (by finiteness) bound).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add fin (by finiteness)]
  simp only [ENNReal.toReal_ofReal lam1, ENNReal.toReal_ofReal lam2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hμ, ENNReal.toReal_ofNat]
  ring
end Quantum.Hiding.Game

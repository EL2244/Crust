import Sylvanite.Spec.Lemmas.Math.Quantum.ChainOnline
import Sylvanite.Spec.Math.Quantum.Alg
/-! A program over two oracles when the second one is a fixed function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ V Y σ α β : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  {M : Reg (Q₁ ⊕ Q₂)}

/-- Each call when the second oracle is `H` and `k` answers the calls `Y`. -/
noncomputable def fixC (H : ∀ q, R₂ q) (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) :
    ∀ x : Op (SumR R₁ R₂) M ⊕ ((Q₁ ⊕ Q₂) ⊕ (V ⊕ Y)), σ →
    Prog R₁ M.left (Q₁ ⊕ V) (SumR R₁ fun _ => β)
      (SumR OpR (SumR (SumR R₁ R₂) (SumR (fun _ => β) RY)) x × σ)
  | .inl (.act I), s => (·, s) <$>
      ask (Q := _ ⊕ _) (R := SumR OpR _) (.inl (.act (M := M.left) I))
  | .inl (.query q), s => (·, s) <$> ask (Q := _ ⊕ _) (R := SumR OpR _) (.inl (.query (q.left H)))
  | .inr (.inl (.inl q)), s => (·, s) <$>
      ask (Q := _ ⊕ _) (R := SumR OpR (SumR R₁ fun _ => β)) (.inr (.inl q))
  | .inr (.inl (.inr q)), s => pure (H q, s)
  | .inr (.inr (.inl v)), s => (·, s) <$>
      ask (Q := _ ⊕ _) (R := SumR OpR (SumR R₁ fun _ => β)) (.inr (.inr v))
  | .inr (.inr (.inr y)), s => coin ((k y s).eval H)

/-- The server over both oracles. -/
def serveTwo (ver : V → Comp Q₁ R₁ β) (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) :
    ∀ x : (Q₁ ⊕ Q₂) ⊕ (V ⊕ Y), σ → Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂)
      (SumR (SumR R₁ R₂) (SumR (fun _ => β) RY) x × σ)
  | .inl q, s => (·, s) <$> ask q
  | .inr (.inl v), s => (·, s) <$> liftL (ver v)
  | .inr (.inr y), s => liftR (k y s)

def fixQ (H : ∀ q, R₂ q) : ∀ q : Q₁ ⊕ Q₂, Comp Q₁ R₁ (SumR R₁ R₂ q)
  | .inl q => ask q
  | .inr q => pure (H q)

variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [∀ q, Nonempty (SumR R₁ R₂ q)]

theorem mean_right (C : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1)
    (L : Log Q₂ R₂) :
    Mean (fun H => Ex (Sylvanite.out (unif R₁) (C.subst (fixQ (L.overlay H))) []) f)
      (Ex (C.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], L)) fun o => f o.1) := by
  have := mean_out (Prod.fst <$> C.sim (keepR (ro (unif R₁))) []) hf L
  rw [Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp, ex_map] at this
  refine this.congr fun H => ?_
  rw [eval_map, eval_sim, Sylvanite.out, run_subst]
  congr 3
  funext q s
  cases q <;> simp [keepR, fixQ, PMF.pure_map]

theorem out_fixC (ver : V → Comp Q₁ R₁ β) (H : ∀ q, R₂ q) (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ))
    (A : Prog (SumR R₁ R₂) M ((Q₁ ⊕ Q₂) ⊕ (V ⊕ Y)) (SumR (SumR R₁ R₂) (SumR (fun _ => β) RY)) α) (s) :
    Sylvanite.out (unif R₁) (((den (fun q => ask (R := SumR _ (SumR (fun _ => β) RY)) (.inl q)) A).sim
      (serveTwo ver k) s).subst (fixQ H)) [] =
    Sylvanite.out (unif R₁) ((den hashL (A.sim (fixC H k) s)).subst (serveBy ver)) [] := by
  refine out_congr_eval fun G => pmf_ext_ex fun f _ => ?_
  have ev : ∀ {γ} (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) γ), (c.subst (fixQ H)).eval G = c.eval (joinH G H) :=
    fun c => eval_subst_of _ G _ (fun q => by cases q <;> simp [fixQ, joinH]) c
  rw [Log.overlay_nil, ev, eval_sim, eval_subst_eq_run, ex_map, ex_den, ex_den]
  generalize M.init.1 = ψ
  induction A generalizing s ψ with
  | pure a => rfl
  | sample p c ih => simp only [sim_sample, wp_sample, ih]
  | query x c ih =>
    rw [wp_sim_query, sim_query, wp_sim_bind]
    simp only [ih]
    rcases x with (I | q) | (q | q) | v | y
    · simp only [fixC, sim_map, sim_ask, kstep, wp_map]
    · rw [wp_kstep_query (H := joinH G H) fun q => by simp [serveTwo, PMF.pure_map]]
      simp only [fixC, sim_map, sim_ask, wp_map]
      rw [wp_kstep_query (H := G) fun q => by simp [hashL, serveBy, PMF.pure_map]]
      rfl
    · simp [fixC, kstep, wp_map, wp_coin, serveTwo, serveBy, joinH, PMF.pure_map, ex_pure]
    · simp [fixC, kstep, wp_coin, serveTwo, joinH, PMF.pure_map, ex_pure, wp]
    · have : (liftL (ver v) : Comp _ (SumR R₁ R₂) β).eval (joinH G H) = (ver v).eval G :=
        eval_subst_of _ _ _ (fun q => by simp [joinH]) _
      simp [fixC, kstep, wp_map, wp_coin, serveTwo, serveBy, this, ex_map]
    · have : (liftR (k y s) : Comp _ (SumR R₁ R₂) _).eval (joinH G H) = (k y s).eval H :=
        eval_subst_of _ _ _ (fun q => by simp [joinH]) _
      simp [fixC, kstep, wp_map, wp_coin, serveTwo, this]

end Sylvanite.Nizk

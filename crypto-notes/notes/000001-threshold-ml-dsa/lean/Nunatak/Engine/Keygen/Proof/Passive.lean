import Nunatak.Engine.Keygen.Statement.Passive
import Nunatak.Engine.Keygen.Proof.Wire.Hybrids
/-! # The answers of the decapsulation oracle do not matter

In the mean over the planted values, the game with the uniform secret is the game with the challenge planted, whatever answers
the calls of decapsulation (`kem_step`). The answers may depend on the planted values, so the same holds at each value. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal

/-- If a mean does not depend on the choice of a parameter at each point, then no value does. -/
theorem pointwise {Z Γ : Type} [Fintype Z] [Nonempty Z] (V : Z → Γ → ℝ≥0∞) (le : ∀ z a, V z a ≤ 1)
    (h : ∀ g g' : Z → Γ, (mean (unif Z) fun z => V z (g z)) = mean (unif Z) fun z => V z (g' z)) (z : Z) (a b : Γ) :
    V z a = V z b := by
  have e := h (update (fun _ => b) z a) fun _ => b
  rw [mean_unif, mean_unif, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_left_inj (by simp) (by simp), ← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_univ z), update_self,
    sum_congr rfl fun y hy => by rw [update_of_ne (ne_of_mem_erase hy)]] at e
  exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun y _ => ne_top_of_le_ne_top ENNReal.one_ne_top (le y b))).1 e

variable {G : FieldQ} {κ : Kem}
/-- A game with the challenge planted: its calls are the oracles and decapsulation. -/
abbrev Planted (G : FieldQ) (κ : Kem) :=
  κ.EK → κ.CT → Str32 → Prog (Call G κ ⊕ κ.CT) (Two Call.Reply fun _ => Option Str32) Prop
/-- The solver that runs such a game, with the oracles drawn as they are asked. -/
def solver (p : Planted G κ) (y : κ.drawn.EK × κ.drawn.CT × Str32) :
    Prog (Empty ⊕ κ.drawn.CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop :=
  aside Call.law ((p y.1 y.2.1 y.2.2).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inr x)
    | .inr d => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inl (.inr d)))
theorem solver_muted (p : Planted G κ) (X : ℝ≥0∞)
    (step : ∀ g : Plant κ → (y : κ.CT) → Unit → PMF (Option Str32 × Unit), X = mean (unif (Plant κ)) fun z =>
      wins (both (ro Call.law) (g z)) (p z.ek z.ct z.2.2) (fun _ => none, ())) :
    κ.drawn.cca .closed (solver p) = κ.drawn.cca .closed (muted (solver p)) := by
  have pt := pointwise (fun (z : Plant κ) g => wins (both (ro Call.law) g) (p z.ek z.ct z.2.2) (fun _ => none, ()))
    (fun _ _ => wins_le_one _ _) fun g g' => (step g).symm.trans (step g')
  have one (z : Plant κ) (K : Str32)
      (v : (x : Empty ⊕ κ.CT) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Str32) x)) :
      mean (lawWith shut ((solver p (z.ek, z.ct, K)).via v) ()) (fun r => ind r.1) =
        mean (lawWith shut ((muted (solver p) (z.ek, z.ct, K)).via v) ()) (fun r => ind r.1) := by
    refine (congrArg (fun p => mean p fun r => ind r.1) (lawWith_via v _ ())).trans (Eq.trans ?_
      (congrArg (fun p => mean p fun r => ind r.1) ((congrArg (lawWith shut · ()) (via_via _ v _)).trans (lawWith_via _ _ ()))).symm)
    exact (wins_aside Call.law _ _ (fun _ => rfl) (fun _ => rfl) _ _).trans
      ((pt (z.1, z.2.1, K) _ _).trans (wins_aside Call.law _ _ (fun _ => rfl) (fun _ => rfl) _ _).symm)
  simp only [Common.Kem.cca, pr_closed, wins, Kem.drawn, bind_map_left, mean_lawWith_sample_seq, mean_unif_prod]
  refine congrArg₂ (· - ·) (congrArg ENNReal.toReal ?_) (congrArg ENNReal.toReal ?_) <;>
    refine mean_congr _ fun a _ => mean_congr _ fun b _ => mean_congr _ fun u _ => ?_
  · exact one (a, b, u) _ _
  · exact one (a, b, u) _ _

theorem passive : Passive := by
  refine ⟨fun G κ Yb _ _ F expandA c A k => ?_, fun G κ Yb _ _ L C nm Mac F expandA c B k => ?_, fun Z CT D z => ?_⟩
  · refine solver_muted (fun ek ct K => playWith F c expandA (ccaModes k ek ct K) A)
      (wins (both (ro Call.law) noCalls) (playWith F c expandA (modeL k .uniform) A) (fun _ => none, ())) fun g => ?_
    obtain ⟨f, f₁, -, f₃⟩ := Hybrids.kem_step c F expandA (ro Call.law) k .uniform (fun z => z.2.2) g A fun _ => none
    rw [f₁, funext fun z => f₃ z (.inr ⟨rfl, rfl⟩)]
  · refine solver_muted (fun ek ct K => Wire.play C nm Mac F c expandA (ccaModes k ek ct K) (fun _ => .byRecord) B)
      (wins (both (ro Call.law) noCalls) (Wire.play C nm Mac F c expandA (modeL k .uniform) (fun _ => .byRecord) B)
        (fun _ => none, ())) fun g => ?_
    obtain ⟨f, f₁, -, f₃⟩ := Wire.kem_step C nm Mac F c expandA (ro Call.law) k .uniform (fun z => z.2.2) g B fun _ => none
    rw [f₁, funext fun z => f₃ z (.inr ⟨rfl, rfl⟩)]
  · exact Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (by rintro (e | _); exacts [e.elim, trivial]) (.none _ 0)
theorem via_muted {CT α : Type}
    (h : (x : Empty ⊕ CT) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Str32) x))
    (p : Prog (Empty ⊕ CT) (Two (fun _ => Unit) fun _ => Option Str32) α) :
    (p.via (Q' := Empty ⊕ CT) (R' := Two (fun _ => Unit) fun _ => Option Str32)
      fun | .inl e => e.elim | .inr _ => pure none).via h = p.via fun | .inl e => e.elim | .inr _ => pure none := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, ih]
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr c => exact ih none
theorem muted_cpa (κ : Kem)
    (D : κ.drawn.EK × κ.drawn.CT × Str32 → Prog (Empty ⊕ κ.drawn.CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop) :
    κ.drawn.cca .closed (muted D) = cpa κ.drawn .closed (alone D) := by
  have h : ∀ z (h : (x : Empty ⊕ κ.drawn.CT) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Str32) x)),
      (muted D z).via h = alone D z := fun z h => via_muted h (D z)
  unfold Common.Kem.cca cpa
  simp only [h]
theorem cpa_of (hp : Passive) : Cpa :=
  ⟨fun G κ Yb _ _ F expandA c A k => (hp.1 G κ Yb F expandA c A k).trans (muted_cpa κ _),
    fun G κ Yb _ _ L C nm Mac F expandA c B k => (hp.2.1 G κ Yb L C nm Mac F expandA c B k).trans (muted_cpa κ _)⟩

end Nunatak.Engine.Keygen

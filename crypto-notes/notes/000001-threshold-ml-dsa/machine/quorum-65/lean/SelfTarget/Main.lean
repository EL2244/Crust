import SelfTarget.Sim
import SelfTarget.PayDeg
import SelfTarget.Search
/-! The two theorems, for each bound ζ. -/
namespace Threshold.Target
open Skel Skel.Q Skel.Dist Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT succSTM)
open MM (univ card)
open Fields (Fq)
attribute [local irreducible] MM.FinT.elems MM.card unifT matLaw flatT pay Fills Good chal Plan.table
variable {J : Type} [MM.FinT J] [Nonempty J]

noncomputable def variant (ζ : Nat) (B : Sb → Mat → List Fq → Prog Bytes Y Sol) : Rat :=
  (unifT Sb).E fun sb => matLaw.E fun M => flatT.E fun t => pay (B sb M t) fun x y => ind (decide (Good ζ M t (chal (sb (cut y))) x))
noncomputable def full (ζ : Nat) (M : Mat) (t : List Fq) (x : Sol) (y : Y) (sb : Sb) : Rat :=
  ind (decide (Fills (sb (cut y)) ∧ Good ζ M t (chal (sb (cut y))) x))
noncomputable def short (_ : Sol) (y : Y) (sb : Sb) : Rat := ind (decide (¬ Fills (sb (cut y))))

theorem E_add_le {α : Type} (d : Dist α) {f g : α → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ x, d.Supp x → f x ≤ g x + c) :
    d.E f ≤ d.E g + c := by
  have a := E_mono_supp h
  have b := E_le_const d (f := fun _ => c) hc fun _ _ => Rat.le_refl
  rw [E_add] at a
  grind
theorem sum_le {x y z w a b : Rat} (h1 : x ≤ y + z) (h2 : y ≤ w + b) (h4 : z ≤ a) : x ≤ w + (a + b) := by grind
/-- a bounds the wins on streams that run out, and b the cost of the passage to the tables of D. -/
theorem assemble {ζ : Nat} (D : Dist (Maps J)) (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (V : Wide → Plan J → Rat) {F a b : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hout : ∀ M t, (unifT Sb).E (fun sb => pay (B sb M t) (short · · sb)) ≤ a)
    (hsw : ∀ A, (unifT Sb).E (fun sb => pay (B sb (left A) (right A)) (full ζ (left A) (right A) · · sb)) ≤
      F * (planLaw D).E (V A) + b) :
    variant ζ B ≤ F * (unifT Wide).E (fun A => (planLaw D).E (V A)) + (a + b) := by
  have e : variant ζ B = (unifT Wide).E fun A => (unifT Sb).E fun sb => pay (B sb (left A) (right A)) fun x y =>
      ind (decide (Good ζ (left A) (right A) (chal (sb (cut y))) x)) := by
    unfold variant
    rw [E_comm (unifT Wide)]
    exact E_congr _ fun sb => (split_law fun M t => pay (B sb M t) fun x y => ind (decide (Good ζ M t (chal (sb (cut y))) x))).symm
  rw [e, ← E_mul_left]
  refine E_add_le _ (Rat.add_nonneg ha hb) fun A _ => ?_
  have s1 := E_mono (unifT Sb) (g := fun sb => pay (B sb (left A) (right A)) (full ζ (left A) (right A) · · sb) +
      pay (B sb (left A) (right A)) (short · · sb)) fun sb => Rat.le_trans (pay_mono (B sb (left A) (right A))
    (w := fun x y => ind (decide (Good ζ (left A) (right A) (chal (sb (cut y))) x)))
    (w' := fun x y => full ζ (left A) (right A) x y sb + short x y sb) fun x y => by
      unfold full short
      by_cases f : Fills (sb (cut y)) <;> by_cases g : Good ζ (left A) (right A) (chal (sb (cut y))) x <;> simp [f, g] <;> decide +kernel)
    (le_of_eq' (pay_add ..))
  rw [E_add] at s1
  exact sum_le s1 (hsw A) (hout (left A) (right A))
theorem table_eq (m : Maps J) (s : Sb) : Plan.table ⟨m.1, m.2, s⟩ = fun k => replant (s k) (m.1 k).1 := by unfold Plan.table; rfl
/-- The passage to the tables of a law that fits. -/
theorem fits_le {D : Dist (Maps J)} {F : Rat} (h : Fits D F) (φ : Sb → Rat) (V : Plan J → Rat) (h1 : Test φ) (h0 : ∀ P, 0 ≤ V P)
    (hsim : ∀ P : Plan J, Inverse P.ι P.inv → φ P.table ≤ F * V P) :
    (unifT Sb).E φ ≤ F * (planLaw D).E V + 1 / 2 ^ 400 := by
  have f0 := size_nonneg h.size
  rw [Pl.mix_law replant replant_law φ, E_comm, planLaw, E_bind, ← E_mul_left]
  refine Rat.le_trans (h.law (fun f => (unifT Sb).E fun s => φ fun k => replant (s k) (f k)) fun f =>
    ⟨E_test_nonneg _ fun _ => h1 _, E_test_le_one _ fun _ => h1 _⟩) (Rat.add_le_add_right.2 (E_mono _ fun ι => ?_))
  rw [E_map, ← E_mul_left]
  split
  · next hι => exact E_mono _ fun s => table_eq ι s ▸ hsim ⟨ι.1, ι.2, s⟩ hι
  · exact E_nonneg _ fun s => Rat.mul_nonneg f0 (h0 _)

theorem wins_coin {β : Type} (ζ A) (d : Dist β) (k : β → Prog Pt Ball ((Nat → Int) × Octets)) :
    wins ζ A (.coin d k) = d.E fun b => wins ζ A (k b) := by
  simp only [wins, Prog.bind, Prog.out, Prog.run, Dist.Pr, E_map, E_bind, E_pure]
theorem wins_den_coin {β : Type} {R : Reg Pt Ball} (ζ A) (d : Dist β) (k : β → QP R Pt Ball ((Nat → Int) × Octets)) :
    wins ζ A ((QP.coin d k).den id) = d.E fun b => wins ζ A ((k b).den id) := by
  simp only [wins, Prog.out, Dist.Pr, E_map, E_bind, E_pure, Prog.E_run_bind]
  exact run_den_coin id d k _ _ _
theorem wins_nonneg (ζ A P) : 0 ≤ wins ζ A P := E_nonneg _ fun _ => ind_nonneg _
/-- The value of the reductions on the plan P. -/
noncomputable def onPlan (ζ : Nat) (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (A : Wide) (P : Plan J) : Rat :=
  wins ζ A (((B P.table (left A) (right A)).via (step parse P) []).bind fun r => finish r.1)
noncomputable def onPlanQ (ζ : Nat) (B : QRed) (A : Wide) (P : Plan J) : Rat :=
  (fill (univ (Aux J)) (B.R.pts.map (keyOf B.inH)) []).E fun τ => wins ζ A
    (((compile hotOf (keyOf B.inH) B.R P (B.solve P.table (left A) (right A)) τ).bind fun x => .ofProg (finish x)).den id)
theorem succ_reduce (ζ) (D : Dist (Maps J)) (B) : succ ζ (reduce D B) = (unifT Wide).E fun A => (planLaw D).E (onPlan ζ B A) :=
  (succ_eq ..).trans (E_congr _ fun _ => wins_coin ..)
theorem succ_reduceQ (ζ) (D : Dist (Maps J)) (B) : succ ζ (reduceQ D B).den = (unifT Wide).E fun A => (planLaw D).E (onPlanQ ζ B A) :=
  (succ_eq ..).trans (E_congr _ fun _ => (wins_den_coin ..).trans (E_congr _ fun _ => wins_den_coin ..))
theorem out_le {φ : Sb → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ sb, φ sb ≤ c * (unifT Y).Pr fun y => decide (¬ Fills (sb (cut y)))) :
    (unifT Sb).E φ ≤ c * (1 / 2 ^ 400) :=
  Rat.le_trans (E_mono _ h) (by rw [E_mul_left]; exact Rat.mul_le_mul_of_nonneg_left short_mean hc)
theorem lossQ_ar {d e : Rat} (h : 1 ≤ d) (h0 : 0 ≤ e) : 4 * d ^ 2 * e + e ≤ 5 * d ^ 2 * e := by
  have a := Rat.mul_le_mul_of_nonneg_right (one_le_pow h 2) h0
  grind

variable {ζ : Nat} (hζ : 1 ≤ ζ) {D : Dist (Maps J)} {F : Rat} (hD : Fits D F)
include hζ hD
theorem variant_le (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (q : Nat) (h : ∀ sb M t, (B sb M t).Budget (fun _ => 1) q) :
    variant ζ B ≤ F * succ ζ (reduce D B) + loss q := by
  have q0 : (0 : Rat) ≤ (q : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have a := assemble (ζ := ζ) D B (onPlan ζ B) (Rat.mul_nonneg q0 (by decide +kernel)) (by decide +kernel)
    (fun M t => out_le q0 fun sb => pay_rareC (h sb M t) _ Rat.le_refl)
    fun A => fits_le hD _ _ (fun _ => pay_test _ fun _ _ => ⟨ind_nonneg _, ind_le_one _⟩) (fun _ => wins_nonneg ..)
      fun P hι => simC hζ A hι hD.size _
  rw [succ_reduce]
  refine Rat.le_trans a (Rat.add_le_add_left.2 (le_of_eq' ?_))
  rw [loss, Rat.div_def, Rat.div_def]
  generalize ((2 : Rat) ^ 400)⁻¹ = e
  grind
theorem variant_leQ (B : QRed) (q : Nat) (h : ∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) :
    variant ζ B.den.solve ≤ F * succ ζ (reduceQ D B).den + lossQ q := by
  have q1 : (1 : Rat) ≤ 2 * (q : Rat) + 1 := by have : (0 : Rat) ≤ q := Rat.natCast_nonneg; grind
  have q0 : (0 : Rat) ≤ 4 * (2 * (q : Rat) + 1) ^ 2 := Rat.mul_nonneg (by decide) (Rat.pow_nonneg (Rat.le_trans (by decide) q1))
  have a := assemble (ζ := ζ) D B.den.solve (onPlanQ ζ B) (Rat.mul_nonneg q0 (by decide +kernel)) (by decide +kernel)
    (fun M t => out_le q0 fun sb => pay_rareQ (h sb M t) B.inH _ Rat.le_refl)
    fun A => fits_le hD _ _ (fun _ => pay_test _ fun _ _ => ⟨ind_nonneg _, ind_le_one _⟩)
      (fun _ => E_nonneg _ fun _ => wins_nonneg ..) fun P hι => simQ hζ A hι hD.size B.inH _
  rw [succ_reduceQ]
  refine Rat.le_trans a (Rat.add_le_add_left.2 ?_)
  rw [lossQ, Rat.div_def, Rat.div_def, Rat.one_mul]
  exact lossQ_ar q1 (by decide +kernel)
end Threshold.Target

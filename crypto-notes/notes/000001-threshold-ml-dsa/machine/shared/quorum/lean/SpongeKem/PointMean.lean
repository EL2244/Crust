import SpongeKem.Def
import SpongeJoin.Law
/-! The means over E and the tables. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
attribute [local irreducible] envLaw tblLaw tables

noncomputable def mean (d : Dist Pad) (f : Env → Tbl → Rat) : Rat := envLaw.E fun E => (tblLaw d E).E (f E)
theorem mean_add (d : Dist Pad) (f g : Env → Tbl → Rat) : (mean d fun E O => f E O + g E O) = mean d f + mean d g := by
  simp only [mean, E_add]
theorem mean_const (d : Dist Pad) {c : Rat} (h : 0 ≤ c) : (mean d fun _ _ => c) ≤ c :=
  E_le_const _ h fun _ _ => E_le_const _ h fun _ _ => Rat.le_refl
theorem mean_mono {d : Dist Pad} {f g : Env → Tbl → Rat} (h : ∀ E O, envLaw.Supp E → (tblLaw d E).Supp O → f E O ≤ g E O) :
    mean d f ≤ mean d g := E_mono_supp fun E hE => E_mono_supp fun O hO => h E O hE hO
theorem mean_good {f : Env → Tbl → Rat} (h : ∀ E O, 0 ≤ f E O) : mean goodPads f ≤ mean padLaw f := E_mono _ fun E => good_leT E (h E)
theorem arM {g r a a' i i' p p' c c' x y z : Rat} (h1 : g ≤ r + a') (h2 : r ≤ i + p + c' + x) (h3 : a' ≤ a) (h4 : i ≤ i') (h5 : p ≤ p' + z)
    (h6 : c' ≤ c) (h7 : x ≤ y) : g ≤ i' + p' + c + (a + z) + y := by grind
/-- G: the game; R: after the move of J; V: on the store of the model; I: over ideal channels; P: the term of the KEM. -/
theorem mean_chain {G R V I P : Env → Tbl → Rat} {bad : Tbl → Bool} {a b c β ε : Rat} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (β0 : 0 ≤ β ∧ β ≤ 2)
    (h1 : ∀ E τ, envLaw.Supp E → Fed E τ → G E τ ≤ (tables.E fun j => R E (mixJ τ j)) + a) (h2 : ∀ E O, R E O ≤ V E O + b)
    (h3 : ∀ E O, envLaw.Supp E → bad O = false → V E O ≤ I E O + (P E O + c)) (hV : ∀ E O, V E O ≤ 1) (hI : ∀ E O, 0 ≤ I E O)
    (hP : ∀ E O, 1 - β ≤ P E O) (hε : tables.Pr bad ≤ ε) :
    mean goodPads G ≤ mean padLaw I + (tables.E fun O => envLaw.E fun E => P (envOf O E) O) + (c + b) + (a + 1 / 2 ^ 279) + β * ε := by
  have s1 : mean goodPads G ≤ mean goodPads R + mean goodPads fun _ _ => a := by
    rw [show mean goodPads R = mean goodPads fun E τ => tables.E fun j => R E (mixJ τ j) from E_congr _ fun E => (mix_law _ E _).symm, ← mean_add]
    exact mean_mono fun E τ hE hτ => h1 E τ hE (fed_of hτ)
  have s2 : mean goodPads R ≤ mean goodPads I + mean goodPads P + (mean goodPads fun _ _ => c + b) + mean goodPads fun _ O => β * ind (bad O) := by
    rw [← mean_add, ← mean_add, ← mean_add]
    refine mean_mono fun E O hE _ => ?_
    have := h2 E O; have := hV E O; have := hI E O; have := hP E O
    cases e : bad O
    · have := h3 E O hE e
      rw [ind_false]; grind
    · rw [ind_true]; grind
  refine arM s1 s2 (mean_const _ a0) (mean_good hI) (read_law P fun E O => by have := hP E O; grind) (mean_const _ (Rat.add_nonneg c0 b0)) ?_
  refine Rat.le_trans (mean_good fun _ _ => Rat.mul_nonneg β0.1 (ind_nonneg _)) (Rat.le_trans (le_of_eq' (plant_law _)) ?_)
  rw [E_mul_left]
  exact Rat.mul_le_mul_of_nonneg_left hε β0.1

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (E : Env) (τ j : Tbl)
theorem askR_mix : askR E (mixJ τ j) = askR E τ := by funext p; unfold askR; rw [answerT_mix]
theorem red_mix (W U) : red code room W U E (mixJ τ j) = red code room W U E τ := by funext s c; unfold red; rw [askR_mix]
theorem padR_mix (W U A) : padR code room W U E (mixJ τ j) A = padR code room W U E τ A := by unfold padR; rw [red_mix]
theorem padA_mix (W A) : padA code room E (mixJ τ j) W A = padA code room E τ W A := by
  have e : redA code room E (mixJ τ j) = redA code room E τ := by funext x c; unfold redA redC redF; rw [red_mix, askR_mix]
  unfold padA; rw [e]
end Threshold.Moulin.Ora

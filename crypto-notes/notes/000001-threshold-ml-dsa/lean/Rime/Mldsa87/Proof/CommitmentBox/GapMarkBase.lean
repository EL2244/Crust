import Rime.Mldsa87.Proof.CommitmentBox.GapRoles
import Rime.Mldsa87.Proof.MarkRate
open Rime.Lemmas.Binding Rime.Lemmas.Hybrids Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm piPMF_map)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

theorem bool_ext {p q : PMF Bool} (h : p true = q true) : p = q := by
  have s (r : PMF Bool) : r false = 1 - r true := by
    have := r.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (r.apply_ne_top _) ((add_comm ..).trans this)
  refine PMF.ext fun b => ?_
  cases b
  · rw [s p, s q, h]
  · exact h
theorem bias_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Tok.bias p true = ENNReal.ofReal p := by
  show coin (ENNReal.ofReal p) true = _
  simp [coin, min_eq_left (ENNReal.ofReal_le_one.2 h1)]
theorem unif_marks (M z : ℕ) (hz : z ≤ M + 1) :
    (unif (Fin (M + 1))).map (fun k => decide (k.val < z)) = Tok.bias (z / (M + 1)) := by
  have le : (z : ℝ) / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hz)
  refine bool_ext ?_
  rw [bias_true (by positivity) le, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  congr 1
  have := (Mark.rated.2 (M + 1) z hz)
  rw [this]; push_cast; ring
variable {K α β γ δ : Type} [Fintype K]
theorem Ex_pi_three (P : PMF α) (Q : PMF β) (R : PMF γ) (g : α → β → γ → δ) (F : (K → δ) → ℝ≥0∞) :
    Lemmas.Binding.Ex (piPMF fun _ : K => P) (fun a => Lemmas.Binding.Ex (piPMF fun _ : K => Q) fun b => Lemmas.Binding.Ex (piPMF fun _ : K => R) fun c =>
                     F fun k => g (a k) (b k) (c k)) = Lemmas.Binding.Ex (piPMF fun _ : K => P.bind fun a => Q.bind fun b => R.map (g a b)) F := by
  rw [← Tok.Ex_pi_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [← Tok.Ex_pi_bind (fun _ => Q) fun k b => R.map (g (a k) b)]
  refine congrArg _ (funext fun b => ?_)
  exact Tok.Ex_pi_map (fun _ => R) (fun k c => g (a k) (b k) c) F
theorem Ex_pi_pairs {L : Type} [Fintype L] (P : PMF α) (F : (K × L → α) → ℝ≥0∞) :
    Lemmas.Binding.Ex (piPMF fun _ : K × L => P) F = Lemmas.Binding.Ex (piPMF fun _ : K => piPMF fun _ : L => P) fun g => F fun x => g x.1 x.2 := by
  have e : (piPMF fun _ : K × L => P) = (piPMF fun _ : K => piPMF fun _ : L => P).map fun g x => g x.1 x.2 := by
    refine PMF.ext fun f => ?_
    have inj : Function.Injective (fun (g : K → L → α) (x : K × L) => g x.1 x.2) :=
      fun g g' h => funext fun k => funext fun l => congrFun h (k, l)
    rw [show f = (fun (g : K → L → α) (x : K × L) => g x.1 x.2) (fun k l => f (k, l)) from rfl,
      map_apply_inj (piPMF fun _ : K => piPMF fun _ : L => P) inj (fun k l => f (k, l))]
    simp only [Lemmas.GadgetBinding.piPMF_apply, Fintype.prod_prod_type]
  rw [e, Ex_map]

theorem unif_sub {X : Type} [Fintype X] (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q x)
    (h : (Finset.univ.filter P).Nonempty) [Fintype {x // Q x}] [Nonempty {x // Q x}] :
    (unif {x // Q x}).map Subtype.val = PMF.uniformOfFinset _ h := by
  refine PMF.ext fun x => ?_
  rw [PMF.map_apply]
  have card : Fintype.card {x // Q x} = (Finset.univ.filter P).card := by
    rw [Fintype.card_subtype]; congr 1; ext y; simp [hPQ]
  by_cases hx : Q x
  · rw [tsum_eq_single ⟨x, hx⟩ fun b hb => if_neg fun e => hb (Subtype.ext e.symm),
      if_pos rfl, PMF.uniformOfFinset_apply_of_mem h (by simpa [hPQ] using hx), PMF.uniformOfFintype_apply, card]
  · rw [PMF.uniformOfFinset_apply_of_notMem h (by simpa [hPQ] using hx)]
    exact ENNReal.tsum_eq_zero.2 fun b => if_neg fun e => hx (by rw [e]; exact b.2)
variable {ρ : Row} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat)
theorem entry_shadow (M z : ℕ) (hz : z ≤ M + 1) (pass : Dig → Prop) [DecidablePred pass] (hpass : ∀ y, pass y ↔ low ρ.wb y = true)
    (hp : (Finset.univ.filter pass).Nonempty) (D : Cols ρ) (d : Tops ρ) (u : Mldsa87.Mixes ρ) (ans : Option (Cores ρ × Cores ρ)) :
    (unif (Pack ρ Cn M)).map (entryOf O z A (.shadow D d u ans)) = (Tok.bias (z / (M + 1))).bind fun b =>
      (Tok.Hop.blank (U := Mldsa87.Mixes ρ) (Y := Dig) (X := Cores ρ) (Hn := Cores ρ)).bind fun e =>
        (PMF.uniformOfFinset (Finset.univ.filter pass) hp).map fun yv => (if b then ((u, yv), ans) else e, b) := by
  refine Lemmas.Tokens.pmf_ext fun F => ?_
  have split (G : Pack ρ Cn M → ℝ≥0∞) : Lemmas.Binding.Ex (unif (Pack ρ Cn M)) G = Lemmas.Binding.Ex (unif (Mldsa87.Mixes ρ × Dig)) fun uy =>
      Lemmas.Binding.Ex (unif (Fin ρ.K → Cn)) fun c => Lemmas.Binding.Ex (unif (Fin (M + 1))) fun k => Lemmas.Binding.Ex (unif (Pass ρ)) fun ps => G (uy, c, k, ps) := by
    rw [Tok.Ex_unif_prod]
    refine congrArg _ (funext fun uy => ?_)
    rw [Tok.Ex_unif_prod]
    refine congrArg _ (funext fun c => ?_)
    rw [Tok.Ex_unif_prod]
  rw [Ex_map, split]
  conv_lhs => simp only [entryOf, Ex_const]
  rw [Ex_comm]
  rw [show (fun k : Fin (M + 1) => Lemmas.Binding.Ex (unif (Mldsa87.Mixes ρ × Dig)) fun uy => Lemmas.Binding.Ex (unif (Pass ρ)) fun ps =>
      F (if k.val < z then (((u, ps.val), ans), true) else ((uy, none), false))) = fun k =>
      (fun b : Bool => Lemmas.Binding.Ex (unif (Mldsa87.Mixes ρ × Dig)) fun uy => Lemmas.Binding.Ex (unif (Pass ρ)) fun ps =>
        F (if b then (((u, ps.val), ans), true) else ((uy, none), false))) (decide (k.val < z)) from
    funext fun k => by by_cases hk : k.val < z <;> simp only [hk, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]]
  rw [← Ex_map (unif (Fin (M + 1))) (fun k : Fin (M + 1) => decide (k.val < z)) (fun b : Bool =>
    Lemmas.Binding.Ex (unif (Mldsa87.Mixes ρ × Dig)) fun uy => Lemmas.Binding.Ex (unif (Pass ρ)) fun ps =>
                     F (if b then (((u, ps.val), ans), true) else ((uy, none), false))), unif_marks M z hz, Ex_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [Ex_bind, Tok.Hop.blank, Ex_map]
  refine congrArg₂ Lemmas.Binding.Ex ?_ (funext fun uy => ?_)
  · exact unif_inst _ _
  rw [Ex_map, ← unif_sub pass (fun y : Dig => low ρ.wb y = true) hpass hp, Ex_map]
  cases b <;> rfl
end Rime.Mldsa87.Tokens.Gapping

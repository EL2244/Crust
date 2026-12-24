import Rime.Proof.Lemmas.Gadget.Open

open scoped ENNReal Classical
open Finset

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding

section pi
variable {κ α β : Type*}

theorem map_apply_inj (p : PMF α) {f : α → β} (hf : Function.Injective f) (a : α) : p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    rw [if_neg]
    exact fun h => hb (hf h).symm

theorem piPMF_map [Fintype κ] (p : κ → PMF α) (g : κ → α → β) :
    (piPMF p).map (fun f a => g a (f a)) = piPMF fun a => (p a).map (g a) := by
  ext y
  rw [PMF.map_apply, piPMF_apply]
  simp only [PMF.map_apply]
  rw [← tsum_pi_prod]
  refine tsum_congr fun f => ?_
  rw [piPMF_apply]
  by_cases h : y = fun a => g a (f a)
  · rw [if_pos h]
    refine prod_congr rfl fun a _ => ?_
    rw [if_pos (congrFun h a)]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact (prod_eq_zero (mem_univ a) (if_neg ha)).symm

theorem prod_pi_apply [Fintype κ] (p : PMF α) (q : PMF β) (w : (κ → α) × (κ → β)) :
    prodPMF (piPMF fun _ : κ => p) (piPMF fun _ : κ => q) w = ∏ a, prodPMF p q (w.1 a, w.2 a) := by
  obtain ⟨x, g⟩ := w
  simp only [prodPMF_apply, piPMF_apply, prod_mul_distrib]

theorem prod_pi_eq_map [Fintype κ] (p : PMF α) (q : PMF β) :
    prodPMF (piPMF fun _ : κ => p) (piPMF fun _ : κ => q)
      = (piPMF fun _ : κ => prodPMF p q).map fun f => (fun a => (f a).1, fun a => (f a).2) := by
  ext w
  have hi : Function.Injective fun f : κ → α × β => (fun a => (f a).1, fun a => (f a).2) := by
    intro f f' h
    funext a
    exact Prod.ext (congrFun (congrArg Prod.fst h) a) (congrFun (congrArg Prod.snd h) a)
  rw [prod_pi_apply]
  exact (map_apply_inj (piPMF fun _ : κ => prodPMF p q) hi (fun a => (w.1 a, w.2 a))).symm

theorem prod_le_pow_mul [Fintype κ] {f g : κ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, f a ≤ c * g a) :
    ∏ a, f a ≤ c ^ Fintype.card κ * ∏ a, g a := by
  calc ∏ a, f a ≤ ∏ a, c * g a := prod_le_prod' fun a _ => h a
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]

end pi

end Rime.Lemmas.Binding

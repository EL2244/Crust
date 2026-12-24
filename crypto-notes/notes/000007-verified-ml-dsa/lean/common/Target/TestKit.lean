import Target.Numbers
import Target.Real
/-! Lemmas for the controls. -/
namespace MlDsa.Target.Test
open Skel Skel.Q Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)

theorem unif_const {α : Type} [FinT α] (a : α) (c : Rat) : (unifT α).E (fun _ => c) = c := by
  rw [E_const, show (unifT α).mass = 1 from mass_unif (List.ne_nil_of_mem (FinSum.mem_univ a)), Rat.one_mul]
theorem at_most_one {α : Type} [FinT α] (p : α → Bool) (h : ∀ a b, p a = true → p b = true → a = b) :
    (unifT α).E (fun a => ind (p a)) ≤ ((card α : Nat) : Rat)⁻¹ := by
  by_cases e : ∃ a, p a = true
  · obtain ⟨a, ha⟩ := e
    rw [← Orc.unifT_point a]
    refine E_mono _ fun b => ?_
    cases hb : p b
    · split <;> decide +kernel
    · rw [if_pos (h b a hb ha)]; exact Rat.le_refl
  · refine E_le_const _ (inv_nonneg' Rat.natCast_nonneg) fun b _ => ?_
    cases hb : p b
    · exact inv_nonneg' Rat.natCast_nonneg
    · exact absurd ⟨b, hb⟩ e
/-- A program without queries leaves the state as it is. -/
theorem run_quiet {Q A α σ : Type} {P : Prog Q A α} (h : P.Budget (fun _ => 1) 0) (st : Step σ Q A) (s : σ) {g : α × σ → Rat} {c : Rat}
    (hc : 0 ≤ c) (hg : ∀ x, g (x, s) ≤ c) : (P.run st s).E g ≤ c := by
  induction P with
  | ret x => rw [Prog.run, E_pure]; exact hg x
  | ask q k ih => exact absurd h.1 (Nat.not_succ_le_zero _)
  | coin d k ih => rw [Prog.run, E_bind]; exact E_le_const d hc fun b hb => ih b (h b hb)
theorem lazy_head {X Y : Type} [DecidableEq X] (u : List Y) {x x' : X} (e : x = x') (y : Y) (g : Y × Table X Y → Rat) :
    (lazy u [(x, y)] x').E g = g (y, [(x, y)]) := E_lazy_some (τ := [(x, y)]) (by rw [look, if_pos e]) g
end MlDsa.Target.Test

import Refine.MoulinMajorityFull.Solvers.Coordinator.Statement
import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
/-! # One search decides, the stop grows with the batches, and classical attackers lift -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Blame
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level
variable {G : Setup}

theorem cover_same (z z' : Search G) (l n) : (z.cover l n).isSome = (z'.cover l n).isSome := by
  have one (a b : Search G) (h : (a.cover l n).isSome = true) : (b.cover l n).isSome = true := by
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨c, s⟩ := (a.least l n).1 U hU
    cases e : b.cover l n with
    | some _ => rfl
    | none => exact absurd ((b.least l n).2 e U c.1) (by omega)
  exact Bool.eq_iff_iff.2 ⟨one z z', one z' z⟩
theorem leave_same (p : Selector G) (z z' : Search G) (e : ℤ) (l : List (Party G)) (out) : leave p z e l out = leave p z' e l out := by
  induction l generalizing out with
  | nil => rfl
  | cons i l ih => simp only [leave, cover_same z z', ih]
theorem pick_same (ρ : ℕ) (p : Selector G) (z z' : Search G) : (p.pick ρ z).2.isSome = (p.pick ρ z').2.isSome := by
  have key {β : Type} (l : List ℕ) (f f' : ℕ → Option β) (h : ∀ j, (f j).isSome = (f' j).isSome) :
      (l.findSome? f).isSome = (l.findSome? f').isSome := by
    rw [Bool.eq_iff_iff, List.findSome?_isSome_iff, List.findSome?_isSome_iff]; simp only [h]
  have fin {β γ δ : Type} (y y' : Option β) (b : Bool) (h : y.isSome = y'.isSome) (a a' : δ) (f f' : β → δ × γ) :
      ((y.filter fun _ => b).elim (a, none) fun v => ((f v).1, some (f v).2)).2.isSome =
      ((y'.filter fun _ => b).elim (a', none) fun v => ((f' v).1, some (f' v).2)).2.isSome := by
    cases y <;> cases y' <;> cases b <;> simp_all [Option.filter]
  unfold Selector.pick
  simp only [leave_same _ z z']
  refine fin _ _ _ (key _ _ _ fun j => ?_) _ _ (fun y => (_, _)) (fun y => (_, _))
  simp only [Option.isSome_map, cover_same z z']
theorem one_search : OneSearch := fun _ ρ p z₀ =>
  ⟨fun ⟨z, h⟩ => by have := pick_same ρ p z z₀; rw [h] at this; simpa using this.symm, fun h => ⟨z₀, h⟩⟩
theorem mu_ge : 2 / 2 ^ 255 ≤ spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 := by
  have a : ∀ m, 0 ≤ spentChance m := fun m => by unfold spentChance; positivity
  have b : 0 ≤ ballChance := by unfold ballChance; positivity
  have c : 0 ≤ auditChance := by unfold auditChance; positivity
  have := a Moulin.P; have := a q; linarith
set_option exponentiation.threshold 600 in
theorem stop_at (n : ℕ) (x : ℝ) (h : x * 2 ^ 254 ≤ (looksAt (2 ^ 35) (33 * 2 ^ 35) (2 ^ 73) n : ℝ)) :
    x ≤ stopBound (Mix.mixed 0 0 0) (2 ^ 35) (33 * 2 ^ 35) (2 ^ 73) n := by
  have g := mu_ge
  unfold stopBound
  generalize looksAt (2 ^ 35) (33 * 2 ^ 35) (2 ^ 73) n = l at *
  generalize spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 = μ at g
  refine le_add_of_le_of_nonneg (le_max_of_le_right ?_) (le_max_left ..)
  simp only [Mix.mixed, Gains.quantum]
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have m0 : 0 ≤ μ := le_trans (by norm_num) g
  have e : (l : ℝ) * (2 / 2 ^ 255) ≤ l * μ := mul_le_mul_of_nonneg_left g l0
  simp
  rw [mul_pow, Real.sq_sqrt l0, Real.sq_sqrt m0]
  nlinarith
set_option exponentiation.threshold 600 in
theorem stop_grows : StopGrows := ⟨stop_at _ _ (by unfold looksAt; norm_num), stop_at _ _ (by unfold looksAt; norm_num)⟩
theorem lifts : Lifts := fun G A h c => by
  let S : Quantum.Regs := { X := Unit, V := ZMod 2, W := Unit, K := 0 }
  refine ⟨⟨S, fun _ => 1, fun i => Quantum.after (A i) .ret⟩, funext fun i => Solvers.shadow_after _ _, ?_,
    fun i => Solvers.caps_after _ _ _ _ (c i)⟩
  show ∑ z : S.Basis, ‖(1 : ℂ)‖ ^ 2 = 1
  have : Fintype.card S.Basis = 1 := Fintype.card_eq_one_iff.2 ⟨(Fin.elim0, Fin.elim0, ()), fun ⟨a, b, ()⟩ =>
    Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
  simp [this]
end Refine.MoulinMajorityFull.Blame

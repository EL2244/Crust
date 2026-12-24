import Graupel.KeySeed.Solvers
import Graupel.Proof.Strong.Release.Seeded
import Graupel.Witness.Strong.Release.Honest
import Graupel.Witness.Strong.Release.SeededSpec
/-! # Graupel: the controls with a dealer on seeds -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.KeySeed (Expand unseeded loss probe converse quantumMet probe_mass probe_silent leaves_then)
open Graupel.Release
section
variable {Q α : Type} {R : Q → Type} {c : Q → Bool} {c' : Q ⊕ Expand → Bool} {P : α → Prop} (p : Prog Q R α)
theorem calls_silent (e : ∀ x, c' (.inl x) = c x) : ∀ n, Law.Calls c p n →
    Law.Calls c' (p.via (R' := Two R Expand.Ans) fun x => call (Sum.inl x)) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih => exact fun n h => ⟨(e x).symm ▸ h.1, fun r => (e x).symm ▸ ih r _ (h.2 r)⟩
theorem leaves_silent : Leaves P p → Leaves P (p.via (R' := Two R Expand.Ans) fun x => call (Sum.inl x)) := by
  induction p with
  | ret a => exact id
  | draw l k ih => exact fun h b => ih b (h b)
  | ask x k ih => exact fun h r => ih r (h r)
end
section
open Quantum
variable {Q α : Type} {R : Q → Type} {S : Regs}
/-- The tree, in the interface with the expansion. -/
def widened : Tree S Q R α → Tree S (Q ⊕ Expand) (Two R Expand.Ans) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => widened (k b)
  | .ask x k => .ask (Sum.inl x) fun r => widened (k r)
  | .act m op k => .act m op fun o => widened (k o)
  | .layer l f k => .layer l (fun x => (f x).via fun x => call (Sum.inl x)) (widened k)
theorem shadow_widened (t : Tree S Q R α) : ∀ ψ, (widened t).shadow ψ = (t.shadow ψ).via fun x => call (Sum.inl x) := by
  induction t with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun ψ => congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => exact fun ψ => congrArg (Prog.ask (Sum.inl x)) (funext fun r => ih r ψ)
  | act m op k ih => exact fun ψ => congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f k ih =>
    intro ψ
    simp only [widened, Tree.shadow, via_bind, every, via_map, via_each]
    exact congrArg _ (funext fun v => ih _)
theorem caps_widened (o : Q → Bool) (j : ℕ) (t : Tree S Q R α) : ∀ q d h, t.Caps o (Law.Plain o · j) q d h →
    (widened t).Caps (Sum.elim o fun _ => true) (Law.Plain (Sum.elim o fun _ => true) · j) q d h := by
  have plain {β : Type} (p : Prog Q R β) : ∀ j, Law.Plain o p j →
      Law.Plain (Sum.elim o fun _ => true) (p.via (R' := Two R Expand.Ans) fun x => call (Sum.inl x)) j := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw l k ih => exact fun _ h => h.elim
    | ask x k ih => exact fun j h => ⟨h.1, h.2.1, fun r => ih r _ (h.2.2 r)⟩
  induction t with
  | ret a => exact fun _ _ _ _ => trivial
  | draw p k ih => exact fun _ _ _ u b m => ih b _ _ _ (u b m)
  | ask x k ih => exact fun _ _ _ u => ⟨u.1, fun r => ih r _ _ _ (u.2 r)⟩
  | act m op k ih => exact fun _ _ _ u => ⟨u.1, fun i => ih i _ _ _ (u.2 i)⟩
  | layer l f k ih => exact fun _ _ _ u => ⟨fun x => plain _ _ (u.1 x), u.2.1, u.2.2.1, ih _ _ _ u.2.2.2⟩
end
theorem carriesQuantum : CarriesQuantum := fun _ F T N _ B q d h M caps sends => by
  let A : Marks.QuantumSeeker F T N _ := ⟨B.S, B.start, fun i => widened (B.tree i)⟩
  have e : A.shadow = silent B.shadow := funext fun i => shadow_widened (B.tree i) B.start
  exact ⟨A, ⟨⟨caps.1, fun i => caps_widened _ _ _ _ _ _ (caps.2 i)⟩, e ▸ fun i => calls_silent _ (fun _ => rfl) _ (sends i)⟩, e⟩
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} (B : Threshold.Adversary (scheme F T N) α)
theorem silent_none (i) : Law.Calls Sum.isRight (silent B i) 0 := calls_silent _ (fun _ => rfl) 0 (calls_none _)
theorem unseeded_silent : unseeded (silent B) = B := funext fun _ => Standard.aside_up _ _
set_option exponentiation.threshold 300 in
theorem loss_le : loss 0 128 ≤ 1 / 2 ^ 247 := by
  have low := Proof.Sign.Stock.rate
  have high : keyTestRate ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [chance, ← mean_ind, ENNReal.ofReal_one]; exact mean_ind_le_one ..)
  have c : (1 - keyTestRate) ^ 128 ≤ (1 / 4) ^ 128 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have up : ((0 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / keyTestRate ≤ ((0 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / (3 / 4) := by gcongr
  exact (add_le_add up c).trans (by norm_num)
theorem reached (C win) : Marks.success F T N win C B - 1 / 2 ^ 247 ≤ 1 - (Marks.keyed F T N C win).neg.seeded 128 (silent B) := by
  have := (converse _ _ _ _ _ _ (Marks.keyed F T N C win) (silent B) 0 128 (silent_none B)).1
  rw [unseeded_silent, (((Marks.seeded E F T N C α win).1 B).1)] at this
  linarith [loss_le]
theorem carries : Carries := ⟨loss_le, fun E F T N C α win B => ⟨fun D => by
    obtain ⟨t, up⟩ := Marks.seeded E F T N C α win
    obtain ⟨a, b⟩ := up (silent B) 0 D (silent_none B)
    obtain ⟨c, c'⟩ := converse _ _ _ _ _ _ (Marks.keyed F T N C win) (silent B) 0 D (silent_none B)
    obtain ⟨d, d'⟩ := converse _ _ _ _ _ _ (Marks.keyedClear F T N C win) (silent B) 0 D (silent_none B)
    rw [(t _).1] at c; rw [(t _).2] at d
    erw [unseeded_silent] at a b c d
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩,
  unseeded_silent B, fun _ h i => ⟨calls_silent _ (fun _ => rfl) _ (h i), silent_none B i⟩,
  fun _ h i => calls_silent _ (fun _ => rfl) _ (h i), fun _ _ => leaves_silent _⟩⟩
theorem seededTwinsWin : SeededTwinsWin := fun E F T N C t I msg few many good any has passes lie => by
  obtain ⟨u, v⟩ := twinsWin E F T N C t I msg few many good any has passes lie
  exact ⟨by linarith [u.ge.trans (sub_le_iff_le_add.1 (reached _ C _))], by linarith [v.ge.trans (sub_le_iff_le_add.1 (reached _ C _))]⟩
set_option exponentiation.threshold 300 in
theorem seededHonestLoses : SeededHonestLoses :=
  let ⟨E, ok, alike, h⟩ := honestLosesOften
  ⟨E, ok, alike, fun hash T N C t I msg few many most good any has => (h hash T N C t I msg few many most good any has).imp
    fun _ u => le_trans (by norm_num) ((sub_le_sub_right u _).trans (reached _ C _))⟩
attribute [local irreducible] Law.Calls Leaves in
theorem seededMet : SeededMet := fun _ _ _ _ _ => ⟨fun _ _ => Marks.pointwise, fun _ a =>
  ⟨⟨probe_mass, fun i => (quantumMet.2.2 _ _ _ _ Move.isOracle i a).1.2 i⟩, probe_silent Move.isOracle a⟩,
  fun h msg _ => leaves_then _ fun _ => show Leaves _ (Prog.ret (h, msg, [])) by unfold Leaves; exact le_rfl⟩
end Graupel.Control

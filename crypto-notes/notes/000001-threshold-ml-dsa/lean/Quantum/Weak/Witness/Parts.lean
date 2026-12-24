import Quantum.Weak.Proof.LuckTwoTop
import Quantum.Weak.Statement.Sharp
import Quantum.Weak.Witness.Examples
/-! # One part of a tested set, and two hosts -/
noncomputable section
namespace Quantum.Weak.Witness
open Classical Common Matrix Reset Puncture Puncture.Witness
open Textbook (M pr pr_nonneg)
open Textbook.Witness (spot)
open scoped ENNReal

/-- The marked point. -/
def isMark (w : Fin 8) (x : Fin 8) : Prop := x ∈ spot.S w
/-- One query on eight points, all of them tested. The part W is the marked point and the rest is all other points. The
premises of LuckTwo hold. The reporter finds with chance 1 - w², and in W with chance (1 - w²)/8, while the run under the
host that ignores the mark has weight 1/8 on W. -/
def Part : Prop := let L := game spot true Bool; let h₀ : Host L := (game spot false Bool).host
  let hit s x := isMark s x ∨ ¬ isMark s x
  Fits L .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 ∧
  Law.Pointwise (fun _ => true) (Sum.elim (fun _ : Empty => true) fun _ => true) 0 h₀ ∧ (∀ s x, ¬ isMark s x → h₀ x s = L.host x s) ∧
  ∀ w : ℝ, 0 ≤ w → w ≤ 1 → chance L .closed () (reporter L probe false hit none' w) (Shows hit) = 1 - w ^ 2 ∧
    chance L .closed () (reporter L probe false hit none' w) (Shows isMark) = (1 - w ^ 2) / 8 ∧
    partWeight (withHost L h₀) .closed () probe isMark (fun s x => ¬ isMark s x) (fun s x => hit s x ∨ none' s x) w 1 = 1 / 8
/-- The two worlds of one marked point give 0 and 7/16 with no test, and the costs with no step add up to 2 sqrt (1/8). So
the bound of TwoHosts on roots, 0.661 against 0.707, cannot be lowered by a tenth. -/
def Hosts : Prop := let L := game spot false Bool; let h : Host L := (game spot true Bool).host
  let V (v : Verdict (Fin 8 × Bool)) := ∃ b, v = .done b ∧ b.2 = true
  outcome L .closed () probe isMark none' 1 V = 0 ∧ outcome (withHost L h) .closed () probe isMark none' 1 V = 7 / 16 ∧
  ∀ s, cost L .closed () probe isMark none' 1 s 0 + cost (withHost L h) .closed () probe isMark none' 1 s 0 = 2 * √(1 / 8)
def PartsClaim : Prop := Part ∧ Hosts

theorem sits (b : Bool) : Sits (game spot b Bool) .closed probe (fun _ => true) (fun _ => true) (fun _ => true) 0 1 1 0 :=
  ⟨Hiding.Wit.probe_meets fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, fun x w _ => ⟨.ret (spot.F b w x), trivial, rfl⟩, fun x => x.elim⟩
theorem over_eq {β : Type} {L : Layer Unit (fun _ : Fin 8 => Bool) Bool Unit (fun _ : Empty => Unit) (Fin 8 × Bool)} (B : Over L β)
    (V : β → Prop) (c : ℝ≥0∞) (at' : ∀ g e, (⟨B.shadow (), Textbook.ind V⟩ : Term _ L.V).at .closed g e = c) :
    chance L .closed () B V = c.toReal := by
  have le := lift Env.closed L.ν (∅ : Finset Unit) ⟨B.shadow (), Textbook.ind V⟩ (fun _ => ⟨.ret (), 0⟩) 0 0 c fun g e => by simp [at']
  have ge := lift Env.closed L.ν ({()} : Finset Unit) ⟨.ret (), 0⟩ (fun _ => ⟨B.shadow (), Textbook.ind V⟩) 1 c 0 fun g e => by
    rw [Finset.sum_singleton, at']; simp [Term.at]
  simp only [Finset.sum_empty, Finset.sum_singleton, add_zero, zero_add, Pi.one_apply, one_mul] at le ge
  rw [← le_antisymm le (le_add_self.trans ge), val_pr, ENNReal.toReal_ofReal (pr_nonneg _ _)]; rfl
theorem cut_mark (u : Fin 8) : M (cut (S := Hiding.Wit.regs 8) (Meets (isMark u) {0} Hiding.Wit.single)
    (Hiding.Wit.vec (Hiding.Wit.flat 8))) = .ofReal (1 / 8) := by
  have c : cut (S := Hiding.Wit.regs 8) (Meets (isMark u) {0} Hiding.Wit.single) (Hiding.Wit.vec (Hiding.Wit.flat 8)) =
      Hiding.Wit.vec (Hiding.Wit.mix u 0 1) := funext fun z => by
    have : Meets (S := Hiding.Wit.regs 8) (isMark u) {0} Hiding.Wit.single z ↔ z.1 0 = u :=
      ⟨fun ⟨v, _, x, k, e, hx⟩ => by cases e; rw [Subsingleton.elim 0 v]; exact hx, fun h => ⟨0, by simp, _, _, rfl, h⟩⟩
    simp only [cut, this, Hiding.Wit.vec, Hiding.Wit.mix, Hiding.Wit.flat]; split_ifs <;> simp
  have m : mass (Hiding.Wit.vec (Hiding.Wit.mix u 0 1)) = 1 / 8 := by
    rw [Hiding.Wit.mass_vec, Finset.sum_eq_single u (fun x _ hx => by simp [Hiding.Wit.mix, hx]) (by simp)]
    simp [Hiding.Wit.mix]
  rw [M, c, m]
theorem report_probe (W T : Fin 8 → Fin 8 → Prop) (hW : ∀ s x, W s x → T s x) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (c : ℝ≥0∞)
    (hc : ∀ u, M (cut (S := Hiding.Wit.regs 8) (Meets (W u) {0} Hiding.Wit.single) (Hiding.Wit.vec (Hiding.Wit.flat 8))) = c) :
    chance (game spot true Bool) .closed () (reporter (game spot true Bool) probe false T none' w) (Shows W) =
      (ENNReal.ofReal (1 - w ^ 2) * c).toReal := over_eq _ _ _ fun g e => by
  refine (at_report (sits true) false T none' h0 h1 (met W) g e).trans ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
  refine (report_two _ _ _ hW (by nlinarith) _ _ _ _).trans ?_
  rw [if_neg Bool.false_ne_true, zero_mul, add_zero, ← hc r.1.2]
  congr 1
  exact (congrArg (_ + ·) (Finset.sum_eq_zero fun _ _ => rfl)).trans (add_zero _)
theorem found_probe (b : Bool) : found (game spot b Bool) .closed () probe isMark none' 0 = 1 / 8 := by
  refine (over_eq _ _ (.ofReal (1 / 8)) fun g e => ?_).trans (ENNReal.toReal_ofReal (by norm_num))
  refine (at_weak (sits b) isMark none' le_rfl zero_le_one (isFound true) g e).trans
    ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
  refine (fm_found _ _ _ _ (by norm_num) _ _ _ _ _ _).trans ?_
  rw [← cut_mark r.1.2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, ENNReal.ofReal_one, one_mul]
  exact (congrArg (_ + ·) (Finset.sum_eq_zero fun _ _ => rfl)).trans (add_zero _)

theorem part : Part := by
  unfold Part
  intro L h₀ hit
  refine ⟨(sits true).fits, (sits false).pointwise, fun s x hx => congrArg (fun v => Prog.ret (v, s)) (spot.agree s x hx).symm, fun w h0 h1 =>
    ⟨?_, ?_, ?_⟩⟩
  · refine (report_probe hit hit (fun _ _ u => u) h0 h1 1 fun u => ?_).trans (by rw [mul_one, ENNReal.toReal_ofReal (by nlinarith)])
    rw [cut_true _ fun z => ⟨0, by simp, _, _, rfl, Classical.em _⟩, M]
    exact (congrArg ENNReal.ofReal (sits true).counts.1).trans ENNReal.ofReal_one
  · refine (report_probe isMark hit (fun _ _ u => .inl u) h0 h1 _ cut_mark).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal (by norm_num)]; ring
  · unfold partWeight
    rw [Finset.sum_range_one]
    refine (over_eq _ _ (.ofReal (1 / 8)) fun g e => ?_).trans (ENNReal.toReal_ofReal (by norm_num))
    refine (at_survey (sits true) _ _ h0 h1 (some 0) (met isMark) g e (sits false).pointwise).trans
      ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
    exact (survey_zero _ _ _ _ _ _ _ _ _ _ _ _ _).trans (cut_mark r.1.2)
theorem hosts : Hosts := by
  unfold Hosts
  intro L h V
  have En (b : Bool) := ends _ _ _ _ _ _ _ _ (game spot b Bool) .closed () probe _ _ _ _ _ _ _ (sits b).fits isMark none' (·.2 = true)
    fun _ _ u => u.elim
  have st : stops (game spot true Bool) .closed () probe isMark none' 1 = 0 := by
    refine (over_eq _ _ 0 fun g e => ?_).trans ENNReal.toReal_zero
    refine (at_weak (sits true) isMark none' zero_le_one le_rfl _ g e).trans ((tsum_congr fun r => congrArg _ ?_).trans (psum_const _ _))
    refine (fm_weak_layer _ _ _ _ (by norm_num) _ _ _ _ _ _ _ _ _).trans ?_
    unfold fm
    simp [Hiding.Wit.last, weak, Puncture.game, Tree.form, Textbook.ind]
  refine ⟨le_antisymm ((En false).2.2.2.1.trans marked.2.2.2.1.le) (pr_nonneg _ _), le_antisymm ((En true).2.2.2.1.trans
    marked.2.2.2.2.1.le) (marked.2.2.2.2.1.ge.trans ((En true).2.2.2.2.1.trans (by rw [st, add_zero]; rfl))), fun s => ?_⟩
  have f1 : found L .closed () probe isMark none' 0 = 1 / 8 := found_probe false
  have f2 : found (withHost L h) .closed () probe isMark none' 0 = 1 / 8 := found_probe true
  simp only [cost, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero,
    Real.tanh_zero, Nat.cast_one, Real.sqrt_one, mul_one, one_mul, f1, f2]
  ring
theorem parts : PartsClaim := ⟨part, hosts⟩
end Quantum.Weak.Witness

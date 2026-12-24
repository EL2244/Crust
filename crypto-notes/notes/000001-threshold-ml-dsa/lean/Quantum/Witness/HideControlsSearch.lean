import Quantum.Witness.HideControls
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Controls on the parts of the value of SearchRule -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Quantum.Wit
open scoped ENNReal

abbrev Answers := Search.Call.Reply (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (3 + 1)
abbrev Reads := Prog (Search.Call Empty (Fin 4) ⊕ Empty) (Two Answers fun _ => Unit) (Fin (3 + 1))
/-- The relay answers a call at x by a x, and looks at the point that a message names. -/
def via (a : Fin 4 → Reads) : Relay (Reply 3) Answers :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .inl x, _ => (·, ()) <$> a x
    | .inr x, _ => .ask (.inl (.look x)) fun _ => .ret ((), ())⟩
def play (a : Fin 4 → Reads) (p : Prog (Fin 4 ⊕ Fin 4) (Reply 3) Unit) : Prog (Empty ⊕ Fin 4) (Cells 3) Bool := do
  let r ← ((fun _ => ()) <$> (via a).go p () fun _ => none).serve Search.answer []
  r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others ((needle 3).rare () y.1)
theorem play_eq (a p) : Search.chance (needle 3) (fun _ => (fun _ => ()) <$> (via a).run p) =
    avg (lazy (Wit.laws 3) (play a p) fun _ => none) fun b => if b then 1 else 0 := by
  unfold Search.chance avg
  rw [Relay.run_eq, tsum_fintype]
  simp only [Fintype.sum_bool, if_true, mul_one, Bool.false_eq_true, if_false, mul_zero, add_zero]
  refine (congrArg (fun ν => lazy ν _ _ true) (funext fun c => by cases c <;> rfl : _ = Wit.laws 3)).trans ?_
  exact congrArg (fun q : PMF Bool => q true) (PMF.pure_bind () fun _ => lazy (Wit.laws 3) (play a p) fun _ => none)
theorem mean_four (F : (Fin 4 → ZMod 2) → ℝ) (hF : ∀ v, 0 ≤ F v) :
    avg (lazy (Wit.laws 3) Quantum.Wit.four fun _ => none) (fun v => .ofReal (F v)) =
      .ofReal (Quantum.Wit.mix 3 fun a => Quantum.Wit.mix 3 fun b => Quantum.Wit.mix 3 fun c => Quantum.Wit.mix 3 fun d => F ![a, b, c, d]) := by
  have h (x) : Wit.laws 3 (.inr x) = unif (Fin (3 + 1)) := rfl
  rw [← tsum_mark fun _ => mix_nonneg fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hF _,
    Quantum.Wit.four, lazy_ask_none _ rfl, avg_bind, h]
  refine tsum_congr fun a => congrArg _ ?_
  rw [← tsum_mark fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hF _, lazy_ask_none _ (by simp), avg_bind, h]
  refine tsum_congr fun b => congrArg _ ?_
  rw [← tsum_mark fun _ => mix_nonneg fun _ => hF _, lazy_ask_none _ (by simp), avg_bind, h]
  refine tsum_congr fun c => congrArg _ ?_
  rw [← tsum_mark fun _ => hF _, lazy_ask_none _ (by simp), avg_bind, h]
  exact tsum_congr fun d => congrArg _ (avg_pure _ _)
/-- A run that wins if one of the first i values is 0 beats each value under its chance. -/
theorem beats (a : Fin 4 → Reads) (t : Tree (one 1) (Fin 4 ⊕ Fin 4) (Reply 3) Unit) (h k : ℕ) (i : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hc : t.Caps Sum.isLeft (Law.Plain Sum.isLeft · 0) 0 0 h)
    (ha : ∀ x, Law.Plain (Sum.elim (fun c => !c matches .look _) fun _ => true) (a x) k)
    (ho : Law.Own Sum.isLeft (Sum.elim (fun c => !c matches .other _) fun _ => false) (via a).answer (t.shadow (vec (flat 1))) () 1)
    (hw : ∀ g, fixed g (play a (t.shadow (vec (flat 1)))) = .pure (decide (∃ x : Fin 4, x.1 < i ∧ g (.inr x) = (0 : Fin (3 + 1)))))
    (hv : e < Quantum.Wit.mix 3 fun a => Quantum.Wit.mix 3 fun b => Quantum.Wit.mix 3 fun c => Quantum.Wit.mix 3 fun d =>
      if (0 < i ∧ a = 1) ∨ (1 < i ∧ b = 1) ∨ (2 < i ∧ c = 1) ∨ (3 < i ∧ d = 1) then 1 else 0) : Beats 0 0 0 h k 1 (1 / 4) e := by
  refine ⟨_, _, ⟨one 1, vec (flat 1), fun _ => t⟩, Sum.isLeft, ⟨mass_flat, fun _ => hc⟩, fun r => ?_⟩
  have := r Unit (Fin 4) Empty _ _ (needle 3) _ (fun _ => via a) (finds 3).2.1 (by
    simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num) fun _ => by
      convert fits_of_own (via a) (fun | .inl x, _, _ => ⟨a x, ha x, rfl⟩) ho using 1 <;>
        first | rfl | (funext c; cases c <;> rfl)
  have m (y : Fin (3 + 1)) : mark y = 1 ↔ y = 0 := by revert y; decide
  let F : (Fin 4 → ZMod 2) → ℝ := fun v =>
    if (0 < i ∧ v 0 = 1) ∨ (1 < i ∧ v 1 = 1) ∨ (2 < i ∧ v 2 = 1) ∨ (3 < i ∧ v 3 = 1) then 1 else 0
  have fx (g : (z : Empty ⊕ Fin 4) → Cells 3 z) : avg (fixed g (play a (t.shadow (vec (flat 1))))) (fun b => if b then 1 else 0) =
      avg (fixed g Quantum.Wit.four) fun v => .ofReal (F v) := by
    rw [hw, avg_pure]
    refine Eq.symm ((avg_pure _ _).trans ?_)
    have iff : (∃ x : Fin 4, x.1 < i ∧ g (.inr x) = (0 : Fin (3 + 1))) ↔ (0 < i ∧ mark (g (.inr 0)) = 1) ∨
        (1 < i ∧ mark (g (.inr 1)) = 1) ∨ (2 < i ∧ mark (g (.inr 2)) = 1) ∨ (3 < i ∧ mark (g (.inr 3)) = 1) := by
      simp only [m]
      refine ⟨fun ⟨x, u⟩ => ?_, fun u => by
        rcases u with u | u | u | u
        exacts [⟨0, u⟩, ⟨1, u⟩, ⟨2, u⟩, ⟨3, u⟩]⟩
      fin_cases x
      exacts [.inl u, .inr (.inl u), .inr (.inr (.inl u)), .inr (.inr (.inr u))]
    by_cases u : ∃ x : Fin 4, x.1 < i ∧ g (.inr x) = (0 : Fin (3 + 1))
    · rw [decide_eq_true u, if_pos rfl]; exact (congrArg ENNReal.ofReal (if_pos (iff.1 u))).trans ENNReal.ofReal_one
    · rw [decide_eq_false u, if_neg (by simp)]
      exact (congrArg ENNReal.ofReal (if_neg fun w => u (iff.2 w))).trans ENNReal.ofReal_zero
  have v := (play_eq a _).trans ((avg_eq _ _ _ _ _ fx).trans (mean_four F fun _ => by unfold F; split <;> norm_num))
  exact absurd hv (not_lt.2 ((ENNReal.ofReal_le_ofReal_iff he).1 (v.symm.trans_le this)))
def lay (G : Fin 4 → Fin (3 + 1)) : (z : Empty ⊕ Fin 4) → Cells 3 z | .inl e => e.elim | .inr x => G x
theorem lay_inr (G x) : lay G (.inr x) = G x := rfl
theorem exists_lay (g : (z : Empty ⊕ Fin 4) → Cells 3 z) : ∃ G, g = lay G :=
  ⟨fun x => g (.inr x), funext fun | .inl e => e.elim | .inr _ => rfl⟩
def passes : Fin 4 → Reads := fun x => .ask (.inl (.ask x)) .ret
def twoReads : Fin 4 → Reads := fun _ => .ask (.inl (.ask 0)) fun a => .ask (.inl (.ask 1)) fun b =>
  .ret (if a = 0 then 0 else if b = 0 then 1 else 2)
theorem needsParts : NeedsParts := by
  have z : (0 : ZMod 2) ≠ 1 := by decide
  refine ⟨beats passes (.ask (.inr 0) .ret) 0 1 1 0 le_rfl ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩)
      ((if_neg (by simp)).mpr ⟨le_rfl, fun _ => trivial⟩) (fun g => ?_) (by simp [Quantum.Wit.mix, z]; norm_num),
    beats passes (.ask (.inl 0) fun r => .ask (.inr (if r = 0 then 0 else 1)) .ret) 1 1 2 _ (by norm_num)
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩)
      ((if_pos rfl).mpr fun _ => (if_neg (by simp)).mpr ⟨le_rfl, fun _ => trivial⟩) (fun g => ?_) (by simp [Quantum.Wit.mix, z]; norm_num),
    beats twoReads (.ask (.inl 0) fun r => .ask (.inr r) .ret) 1 2 3 _ (by norm_num)
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (fun _ => ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩)
      ((if_pos rfl).mpr fun _ => (if_neg (by simp)).mpr ⟨le_rfl, fun _ => trivial⟩) (fun g => ?_) (by simp [Quantum.Wit.mix, z]; norm_num), ?_⟩
  · obtain ⟨G, rfl⟩ := exists_lay g
    by_cases h : G 0 = 0 <;>
      simp [play, Tree.shadow, Relay.go, via, down, needle, Search.answer, Search.others, Prog.bind, Prog.serve, List.anyM, pure, bind,
        Functor.map, call, Common.fixed, lay_inr, h]
  · obtain ⟨G, rfl⟩ := exists_lay g
    by_cases h : G 0 = 0 <;> by_cases h' : G 1 = 0 <;>
      simp [play, passes, Tree.shadow, Relay.go, via, down, needle, Search.answer, Search.others, Prog.bind, Prog.serve, List.anyM, pure, bind,
        Functor.map, call, Common.fixed, lay_inr, h, h', Fin.exists_fin_succ]
  · obtain ⟨G, rfl⟩ := exists_lay g
    by_cases h : G 0 = 0 <;> by_cases h' : G 1 = 0 <;>
      by_cases h'' : G 2 = 0 <;>
      simp [play, twoReads, Tree.shadow, Relay.go, via, down, needle, Search.answer, Search.others, Prog.bind, Prog.serve, List.anyM, pure, bind,
        Functor.map, call, Common.fixed, lay_inr, h, h', h'', Fin.exists_fin_succ]
  · obtain ⟨Q, R, A, o, enc, u, r, _⟩ := searchGains
    exact ⟨Q, R, A, o, usualCaps _ _ _ _ A o enc _ _ _ u, fun s => r fun W X Z Y V Γ ε' H a b c =>
      (s W X Z Y V Γ ε' H a b c).trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
theorem controls : ReturnsBy ∧ NeedsCalls ∧ NeedsParts := ⟨returnsBy, needsCalls, needsParts⟩
end Quantum.Hiding.Wit

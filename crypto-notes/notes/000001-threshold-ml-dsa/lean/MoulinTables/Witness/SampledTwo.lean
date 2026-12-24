import MoulinTables.Witness.Sampled
import MoulinTables.Witness.Two.Play

/-! # Witnesses for the chains: the game in two rounds can be won, and the widths of two chains -/
noncomputable section
namespace MoulinTables.Witness.Chained
open Common Common.KeyOnly Finset Function Classical Sampled Sampled.InTwo Moulin.Sampler
open MoulinCores (width)
variable {p : Two.Profile} {α : Type} {C C' : Finset p.Party} {Q : ℕ}

/-- The adversary makes no commit. -/
def Uncommitted : Two.Adversary p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Uncommitted (k b)
  | .ask x k => (∀ a s, x ≠ .inr (.commit a s)) ∧ ∀ r, Uncommitted (k r)
theorem Uncommitted.serve {A : Two.Adversary p α} (h : Uncommitted A) (ν key s) :
    A.serve (InTwo.whole C C' Q (Two.Vault.sampled ν key)) s = A.serve (InTwo.whole C C' Q (Two.Vault.answer key)) s := by
  induction A generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have e : InTwo.whole C C' Q (Two.Vault.sampled ν key) x s = InTwo.whole C C' Q (Two.Vault.answer key) x s := by
      rcases x with x | x
      · rfl
      · simp only [InTwo.whole, ((quiet_step (C := C) (C' := C') (Q := Q) (fun a t e => h.1 a t (congrArg _ e)) s.1).serve key ν s.2).1]
    show InTwo.whole C C' Q _ x s >>= _ = InTwo.whole C C' Q _ x s >>= _
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
/-- The joined game in two rounds can be won. -/
theorem two_shown_winnable (ν : Shares → PMF Pair) :
    0.66 ≤ Pr (Two.gameShown ν C C' Q fun _ => Two.Witness.thief (pure () : Two.Adversary p Unit)) := by
  have u : Uncommitted (Two.Witness.thief (pure () : Two.Adversary p Unit)) := by
    refine ⟨fun _ _ e => (nomatch e), fun k => ?_⟩
    cases k with
    | none => trivial
    | some k => exact ⟨fun _ _ e => (nomatch e), fun _ => ⟨fun _ _ e => (nomatch e), fun _ => ⟨fun _ _ e => (nomatch e), fun _ =>
        ⟨fun _ _ e => (nomatch e), fun _ => trivial⟩⟩⟩⟩
  refine (Two.Witness.winnable C C' Q (pure ()) trivial).2.trans_eq (MoulinCores.Hash.pr_same ?_)
  rw [shown_eq, game_eq]
  exact Prog.Same.right _ fun key => .trans (.of_eq (by rw [u.serve])) (Prog.Same.sample_const _ _).symm

theorem width_sq (d : ℕ × ℕ) : width d ^ 2 = 13.2 ^ 2 * ((weights d.1 d.2).map fun k : ℕ => (k : ℝ) ^ 2).sum := by
  rw [MoulinCores.width, Moulin.Sampler.spread, mul_pow, Real.sq_sqrt (List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨k, -, rfl⟩; positivity))]
theorem ws11 (a : ℕ) (h : a ≠ 0) : weights 11 a = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 29134601, 199691526, a] := by
  rw [weights, if_neg h]; rfl
theorem ws10 (a : ℕ) (h : a ≠ 0) : weights 10 a = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 29134601, a] := by
  rw [weights, if_neg h]; rfl
theorem ws9 (a : ℕ) (h : a ≠ 0) : weights 9 a = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, a] := by
  rw [weights, if_neg h]; rfl
/-- A chain that fits lies between the least widths of the row 17 of 25 and the caps of `Rate`. -/
theorem priced_chain : let d : Chains := ⟨(11, 175000000), (9, 11400000)⟩
    ChainsFit d ∧ Row.three.smooth₁ + 32 * 1183 ^ 2 ≤ 4 * (devs 17 d).1 ^ 2 ∧ Row.three.smooth₂ + 1200 ^ 2 ≤ 9 * (devs 17 d).2 ^ 2 ∧
      12 * (devs 17 d).1 ^ 2 ≤ 94000 ^ 2 ∧ 17 * (devs 17 d).2 ^ 2 ≤ 10500 ^ 2 := by
  intro d
  refine ⟨by unfold ChainsFit; decide, ?_⟩
  simp only [devs, div_pow, width_sq, d, ws11 _ (show 175000000 ≠ 0 by decide), ws9 _ (show 11400000 ≠ 0 by decide), Row.smooth₁, Row.smooth₂,
    Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, q]
  norm_num
/-- The widest chains fit too. On that row the sum of the wide noise then has a deviation above 480,000, where z must stay under 2^19 - 196 at 1,280 places. -/
theorem wide_chain : let d : Chains := ⟨(11, 1368706081), (10, 199691526)⟩
    ChainsFit d ∧ 480000 ^ 2 ≤ 12 * (devs 17 d).1 ^ 2 ∧ 160000 ^ 2 ≤ 17 * (devs 17 d).2 ^ 2 := by
  intro d
  refine ⟨by unfold ChainsFit; decide, ?_⟩
  simp only [devs, div_pow, width_sq, d, ws11 _ (show 1368706081 ≠ 0 by decide), ws10 _ (show 199691526 ≠ 0 by decide)]
  norm_num

end MoulinTables.Witness.Chained

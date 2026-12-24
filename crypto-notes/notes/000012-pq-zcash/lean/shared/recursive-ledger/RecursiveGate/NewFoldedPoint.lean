import RecursiveGate.RareStep
/-! Beside the fold: the folded point is new. -/
open Finset Classical
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.Rg
open TowerProofs TowerProofs.IP TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
variable (R : Rg) in
/-- no child's accumulator starts as its parent's does -/
def IsNew (B : Log Wi Cell) : Prop := ∀ i ∈ R.ids, ∀ ks m, List.Forall₂ (R.Kid B) (R.kids i) ks → R.Fold B i ks m → ∀ y ∈ ks, dE (y.m.drop 10) 0 ≠ dE (m.drop 10) 0
def fN (_ : ℕ) (d : List Nm × List K) (a : FF × List FF × FF) : Prop := ∀ y ∈ d.1, dE (y.m.drop 10) 0 ≠ a.2.1.headD 0
variable {R : Rg}
theorem np_succ (i) : R.np i = R.np i - 1 + 1 := by unfold np; omega
theorem fN_safe [Fintype HiddenFolds.Cl] {i} {d : List Nm × List K} (l : d.1.length ≤ 64) : (R.fV i d).Safe (1 / 2 ^ 184) (fun _ => fN i d) [] := by
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 184 := by positivity
  have dr : Draw (1 / 2 ^ 184) (64 * (1 / Fintype.card FF)) ch := ch_le (by rw [HiddenFolds.card_FF]; norm_num)
  refine Safe.andThen (φ := fN i d) (safe_chal0 e0 fun μ => Safe.bind (φ := fun o : List FF × FF => ∀ y ∈ d.1, dE (y.m.drop 10) 0 ≠ o.1.headD 0) ?_ fun _ y => y) fun _ y => y
  rw [np_succ]; intro e
  refine safe_chal dr (fun x => ∃ y ∈ d.1.toFinset, dE (y.m.drop 10) 0 = x + dE d.2 0) (le_trans (HiddenFolds.pr_fin (n := 64) _ (by positivity) ((List.toFinset_card_le _).trans l) fun y _ => (Deg.const _).pr (Deg.id.add (Deg.const _)) fun z => by simpa using (congrFun z 0).symm.trans (congrFun z 1)) (by norm_num)) fun x n =>
    (safe_true e0 _ fun _ => trivial).bind fun o _ y m z => n ⟨y, List.mem_toFinset.2 m, z⟩
variable (h : R.Ok)
include h
theorem new_of {D} (n : ¬ (R.lr (k64 h)).R R.fV fN (1 / 2 ^ 184) D) : R.IsNew (· ∈ D) := fun i m ks w k ⟨p, t, o, G, a, f1, f2, f3, f4, _⟩ => by
  have := (Lr.good (fun i m _ _ _ k => fN_safe (k.1.length_eq ▸ k64 h i (List.mem_toFinset.1 m))) n).2 i (List.mem_toFinset.2 m) o (ks, p) G a ⟨k, t, f1, f2⟩ f3
  dsimp only [fN] at this; rwa [f4, np_succ, Rn, List.range_succ_eq_map] at this
theorem new_rare (Q : ℕ) : let n : ℝ := #R.ids.toFinset; (rf Wi Cell).Rare (fun D => ¬ R.IsNew (· ∈ D)) ∅ Q (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) := fun β A a =>
  (Ideal.PrC_mono _ fun ω _ => by
    generalize (∅ : Finset _) = D; clear a; induction A generalizing D with
    | ret => exact fun e => by_contra fun n => e (new_of h n)
    | ask q k i => exact Or.imp (fun e => by_contra fun n => e (new_of h n)) (i _ _)).trans (Lr.rare (N := R.lr (k64 h)) (p := R.fV) (Φ := fN) (by positivity) Q β A a)
#print axioms new_rare
end RecursiveGate.Rg

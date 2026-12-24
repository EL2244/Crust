import RobustTables.Proof.Joined.Game.GuessesBlind
import RobustTables.Proof.Joined.Game.Counts
import RobustTables.Proof.Sworn.Guesses

/-! # A call rarely holds the key of an honest pair -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open MoulinCores (Costs)
open RobustTables.Sworn.Guessing (merge mean_merge mean_entry)
namespace Guessing

/-! ## The number of calls for pads -/
/-- A call of the oracle for pads costs 1. -/
def padCost : J.More C → ℕ | .pad .. => 1 | _ => 0
def cost : J.Inner C → ℕ | .inr (.inl z) => padCost z | _ => 0
/-- The number of such calls in the record. -/
def pads (N : Note J C) : ℕ := (N.map fun x => padCost x.1).sum
theorem pads_noted (z : J.More C) (v N) : pads (noted z v N) ≤ pads N + padCost z := by
  cases z <;> simp [noted, pads, padCost, add_comm]
theorem pads_le {α σ : Type} (H : (z : J.Inner C) → σ → PMF (Inner.Val z × σ)) {c : Prog (J.Inner C) Inner.Val α} {n} (h : Costs cost c n) (N s) :
    ∀ r ∈ (lawWith H (c.serve noting N) s).support, pads r.1.2 ≤ pads N + n := by
  induction c generalizing n N s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right ..
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) N s r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have a : pads y.1.2 ≤ pads N + cost z := by
      rcases z with z | z | u <;> obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
      exacts [le_rfl, pads_noted .., le_rfl]
    have := ih _ (h.2 y.1.1) _ _ r hr
    have := h.1
    omega
theorem core_costs (U : Sets p.Party p.f) {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (t : PairKeys X) :
    Costs cost ((core U A).via (plantIn t)) h' := by
  refine Costs.via (c := cost) ?_ ((Counting.costs_core U (a := 0) (b := 0) (d := 0) (e := 0) (u := 1) ?_ (fun _ => le_rfl) ?_ (Counting.weighed hA 1 0)).le (by omega))
  · rintro (z | z | u)
    exacts [Costs.call le_rfl, Costs.call le_rfl, trivial]
  · refine ⟨fun _ => Nat.zero_le _, rfl, fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun z => ?_, Nat.zero_le _⟩
    cases z <;> simp [cost, padCost]
  · intro x; dsimp only; cases x.Tries <;> simp
theorem mean_simOn (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (ν : Laws) (key : Key) {α : Type} {test : X.Test α} {c : Prog (J.Inner C) Inner.Val α} {n} (h : Costs cost c n)
    {F : Note J C → ℝ≥0∞} {B : ℝ≥0∞} (hF : ∀ N, pads N ≤ n → F N ≤ B) : mean (drawn ν (simOn U w Q key test c)) (fun r => F r.2) ≤ B := by
  rw [drawn, MoulinCores.Blur.lazy_ro, mean_map, simOn, mean_lawWith_seq, mean_lawWith_serve]
  refine mean_le _ fun r hr => ?_
  rw [mean_lawWith_map]
  exact mean_le _ fun _ _ => hF _ ((pads_le _ h [] _ r hr).trans_eq (zero_add n))

/-! ## The keys of honest pairs are uniform beside the others -/
theorem guess_le (t : PairKeys X) (N : Note J C) : mean (unif (PairKeys X)) (fun u => ind (Guess (merge C t u) N)) ≤ pads N / Fintype.card X.R.K := by
  induction N with
  | nil => exact (mean_le _ fun u _ => (ind_neg fun ⟨_, _, _, h, _⟩ => nomatch h).le).trans zero_le
  | cons x N ih =>
    have split (u) : Guess (merge C t u) (x :: N) → (∃ l e, x.1 = .pad l e (u e)) ∨ Guess (merge C t u) N := by
      rintro ⟨l, e, v, h, far⟩
      rcases List.mem_cons.1 h with rfl | h
      exacts [.inl ⟨l, e, by rw [Sworn.Guessing.merge, if_neg far]⟩, .inr ⟨l, e, v, h, far⟩]
    refine (mean_ind_mono _ fun u _ => split u).trans ((mean_ind_or_le ..).trans ?_)
    rw [pads, List.map_cons, List.sum_cons, Nat.cast_add, ENNReal.add_div]
    refine add_le_add ?_ ih
    obtain ⟨z, v⟩ := x
    cases z with
    | pad l e k =>
      refine (mean_ind_mono _ (E' := fun u => u e = k) fun u _ ⟨_, _, h⟩ => by cases h; rfl).trans ?_
      rw [mean_entry, padCost, Nat.cast_one, one_div]
    | _ => exact (mean_le _ fun u _ => (ind_neg fun ⟨_, _, h⟩ => nomatch h).le).trans zero_le
end Guessing
open Guessing

theorem guesses : Guesses := fun p X J _ _ C U w Q ν key α A test h h' m hA => by
  rw [mean_merge]
  refine mean_le _ fun t _ => ?_
  have e (u : PairKeys X) : (simRun U w Q key A test).via (plant (merge C t u)) = simOn U w Q key test ((core U A).via (plantIn t)) := by
    rw [simRun_plant, core_even (t := merge C t u) (t' := t) (fun _ h => if_pos h) U A]
  refine (mean_congr _ fun u _ => by rw [e u]).trans_le ((mean_comm ..).trans_le ?_)
  exact mean_simOn U w Q ν key (core_costs U hA t) (F := fun N => mean (unif (PairKeys X)) fun u => ind (Guess (merge C t u) N)) fun N hN =>
    (guess_le t N).trans (by gcongr)

end RobustTables.Knitting

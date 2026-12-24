import RobustTables.Proof.Joined.Whole.GuessesBlind
import RobustTables.Proof.Joined.Whole.Counts
import RobustTables.Proof.Sworn.Guesses

/-! # A call rarely holds the key of an honest pair -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinCores (Costs)
open RobustTables.Sworn.Guessing (merge mean_merge mean_entry)
namespace Guessing

/-! ## The number of calls for pads -/
/-- A call of the oracle for pads costs 1. -/
def padCost : More J C → ℕ | .pad .. => 1 | _ => 0
def cost : Lower E J → ℕ | .inr (.inl z) => padCost z | _ => 0
/-- The number of such calls in the record. -/
def pads (N : Note C J) : ℕ := (N.map fun x => padCost x.1).sum
theorem pads_noted (z : More J C) (v N) : pads (noted z v N) ≤ pads N + padCost z := by
  cases z <;> simp [noted, pads, padCost, add_comm]
theorem pads_le {α σ : Type} (H : (z : Lower E J) → σ → PMF (Lower.Val z × σ)) {c : Prog (Lower E J) Lower.Val α} {n} (h : Costs cost c n) (N s) :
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
open Counting in
theorem core_costs (X : Rules F C C') (many : ℕ) {α : Type} {A : Player E J α} {h h' h'' m b a g : ℕ} (hA : A.Calls h h' h'' m b a g) (t : PairKeys Y.firm) :
    Costs cost ((core X many A).via (plantIn t)) h' := by
  refine Costs.via (c := cost) ?_ ((pays_core X many (a := 0) (b := 0) (r := 0) (d := 0) (e := 0) (u := 1) ?_ (fun _ => le_rfl) (fun x => by simp [cost]) ?_
    (weighed hA 1 0 0)).le (by omega)).costs
  · rintro (z | z | u)
    exacts [Costs.call le_rfl, Costs.call le_rfl, trivial]
  · refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, rfl,
      fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun z => ?_, Nat.zero_le _⟩
    cases z <;> simp [cost, padCost]
  · intro x hx; rw [onDeed_deed _ _ _ hx]; simp
theorem mean_simOn (S : Setup E J) (e : Hid E) (ν : Shares → PMF Pair) {c : Prog (Lower E J) Lower.Val (Bytes × Sig)} {n} (h : Costs cost c n)
    {φ : Note C J → ℝ≥0∞} {B : ℝ≥0∞} (hF : ∀ N, pads N ≤ n → φ N ≤ B) : mean (drawn ν (simOn S e c)) (fun r => φ r.2) ≤ B := by
  rw [drawn, MoulinCores.Blur.lazy_ro, mean_map, simOn, mean_lawWith_seq, mean_lawWith_serve]
  refine mean_le _ fun r hr => ?_
  rw [mean_lawWith_map]
  exact mean_le _ fun _ _ => hF _ ((pads_le _ h [] _ r hr).trans_eq (zero_add n))

/-! ## The keys of honest pairs are uniform beside the others -/
theorem guess_le (t : PairKeys Y.firm) (N : Note C J) : mean (unif (PairKeys Y.firm)) (fun u => ind (Guess (merge C t u) N)) ≤ pads N / Fintype.card F.R.K := by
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

theorem guesses : Guesses := fun p F Y C C' E J _ _ S _ _ ν e A h h' h'' m b a g hA => by
  rw [mean_merge]
  refine mean_le _ fun t _ => ?_
  have c (u : PairKeys Y.firm) : (simRun S e A).via (plant (merge C t u)) = simOn S e ((core S.X S.many A).via (plantIn t)) := by
    rw [simRun_plant, core_even (t := merge C t u) (t' := t) (fun _ h => if_pos h) S.X S.many A]
  refine (mean_congr _ fun u _ => by rw [c u]).trans_le ((mean_comm ..).trans_le ?_)
  exact mean_simOn S e ν (core_costs S.X S.many hA t) (φ := fun N => mean (unif (PairKeys Y.firm)) fun u => ind (Guess (merge C t u) N)) fun N hN =>
    (guess_le t N).trans (by gcongr)

end RobustTables.Whole.Knit.Hop

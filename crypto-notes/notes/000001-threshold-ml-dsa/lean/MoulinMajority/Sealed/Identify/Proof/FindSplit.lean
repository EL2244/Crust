import MoulinMajority.Sealed.Identify.Proof.FindSplitAll
import MoulinMajority.Sealed.Identify.Proof.FindRowJudge
import MoulinMajority.Sealed.Proof.World
import Common.Threshold.Proof.Fixed
import Moulin.Proof.Chain.OneBase
/-! # An empty finding comes from a clean replay -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open Common.Hop (eval eval_bind eval_pure eval_map eval_each fixed_eval noDraw_bind noDraw_map noDraw_each noDraw_pure)
open Common.Threshold.Witness (fixed_bind fixed_map mem_support_fixed_bind)
open scoped ENNReal
variable (o : (z : Oracle G) → Oracle.Ans G z)
/-- The replies that the game can give at the table o. -/
def fairAt : Fair D := fun x r => ∃ g g', (r, g') ∈ (fixed o ((model D).answer x g)).support
theorem oracular : Oracular (fairAt (D := D) o) o := fun z a ⟨g, g', m⟩ => by
  have : fixed o ((model D).answer (.oracle z) g) = .pure (o z, g) := rfl
  rw [this, PMF.mem_support_pure_iff] at m; exact congrArg Prod.fst m
theorem refusing : Refusing (fairAt (D := D) o) := fun j p t s r ⟨g, g', m⟩ bad => by
  rw [Model.answer] at m
  split_ifs at m
  · have e : (g.state j).2.step j D (g.state j).1.1 (.inr (.start p t s)) = pure ((.nothing, none), (g.state j).2) := if_neg fun u => bad u.2.1
    obtain ⟨u, -, m⟩ := (mem_support_fixed_bind _).1 m
    dsimp only [layered] at m
    rw [e] at m
    cases (PMF.mem_support_pure_iff _ _).1 m
    rfl
  · cases (PMF.mem_support_pure_iff _ _).1 m; rfl
theorem lift {P : Trace G → α → Prop} (p : Opened D α) : ∀ L g, Along (fairAt o) P p L →
    ∀ y ∈ (fixed o ((p.via fun | .inl x => call x | .inr _ => sample (unif Dig)).serve (model D).answer g)).support, ∃ L', P L' y.1 := by
  induction p with
  | ret a => intro L g u y m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨L, u⟩
  | draw q k ih =>
    intro L g u y m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ih b L g (u b mb) y m
  | ask x k ih =>
    intro L g u y m
    rcases x with x | x
    · obtain ⟨r, mr, m⟩ := (mem_support_fixed_bind _).1 m
      exact ih r.1 L r.2 (u r.1 ⟨g, r.2, mr⟩) y m
    · obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
      exact ih b _ g (u b) y m
theorem find_at {l : List (Shown G)} (u : l.Pairwise (·.h.no > ·.h.no)) {d} (m : d ∈ l) : l.find? (·.h.no = d.h.no) = some d := by
  induction u with
  | nil => cases m
  | cons k _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · rw [List.find?_cons_of_neg (by simpa using (k d m).ne'), ih m]
/-- The goals of the union. -/
def part : Option (ℕ × Bool) → Goal (layered D) (RunSummary G × Held G) | none => loose | some (k, true) => hit k | some (k, false) => row k
theorem still_part (i y g) : Row.Dry (part (D := D) i y g) := by
  rcases i with _ | ⟨k, _ | _⟩
  exacts [.map _ (.mapM _ Row.dry_binds), Row.dry_entry _ _ _, .bind (Row.dry_entry _ _ _) fun _ => .pure _]
theorem some_part (hG : G.Ok) {n : ℕ} {y : RunSummary G × Held G} {g : Config (layered D)} {L : Trace G} (u : (Logs y.2 L L.length ∧ L.length ≤ n) ∧
    ∀ x ∈ y.1.2.2.1, Backed (fairAt (D := D) o) y.2 x.2) (bad : Silent y.1) (budget : Budget g.log) :
    ∃ i ∈ insertNone (range n ×ˢ univ), eval o (part i y g) := by
  obtain ⟨x, mx, none⟩ := bad
  obtain ⟨d, md, meets, batch, few, why⟩ := u.2 x mx none o hG (oracular o) (refusing o)
  by_cases binds : eval o d.binds
  swap
  · refine ⟨.none, none_mem_insertNone, ?_⟩
    simp only [part, loose, eval_map, MoulinMajority.Sealed.eval_mapM]
    exact ⟨_, List.mem_map.2 ⟨d, List.mem_filter.2 ⟨md, decide_eq_true batch.1⟩, rfl⟩, binds⟩
  have lt : d.h.no ∈ range n := mem_range.2 ((u.1.1.below d md).trans_le u.1.2)
  have at' (test) (e : test d fun j => eval o (d.own j)) : eval o (entry d.h.no y.2 test) := by
    rw [entry, find_at u.1.1.order md]
    simp only [Option.elim, eval_bind, eval_pure, eval_each]
    exact ⟨binds, meets, batch, few, e⟩
  rcases why with e | e
  · exact ⟨.some (d.h.no, true), some_mem_insertNone.2 (mem_product.2 ⟨lt, mem_univ _⟩), by simp only [part, hit, eval_bind, eval_pure]; exact ⟨at' _ e, budget⟩⟩
  · exact ⟨.some (d.h.no, false), some_mem_insertNone.2 (mem_product.2 ⟨lt, mem_univ _⟩), at' _ e⟩
theorem fixed_goal (R : Reading G α) {w : α → Reading G Prop} (h : ∀ a, NoDraw (w a)) :
    fixed o ((fun b => decide b) <$> (R >>= w)) true = ∑' a, fixed o R a * if eval o (w a) then 1 else 0 := by
  rw [fixed_map, fixed_bind, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  rw [fixed_eval o (h a), PMF.pure_map, PMF.pure_apply]
  simp
theorem splits : Splits := fun G V D dec B n hG => by
  have := countable_oracle (G := G)
  let R := (model D).play G.corrupt (B.logged dec n)
  have left : odds dec B n Silent = (Env.random (Oracle.law G)).Pr (R >>= fun y => pure (Silent y.1.1 ∧ y.1.1.1 ∈ y.2.log.pub.1 ∧ Budget y.2.log)) := by
    simp only [odds, Model.adv, Model.game, Model.play, R, Cheaters.joined, Cheaters.logged, LawfulMonad.bind_assoc, Common.serve_map, bind_map_left]
    rfl
  have right (i) : chanceOf dec B n (part i) = (lazy (Oracle.law G) ((fun b => decide b) <$> (R >>= fun y => part i y.1 y.2)) (fun _ => none) true).toReal :=
    MoulinMajority.Threshold.pr_lazy _ _
  have sum : chanceOf dec B n loose + ∑ k ∈ range n, (chanceOf dec B n (hit k) + chanceOf dec B n (row k)) =
      ∑ i ∈ insertNone (range n ×ˢ univ), chanceOf dec B n (part i) := by
    rw [sum_insertNone, sum_product]
    simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true, sum_insert, sum_singleton, part]
  rw [sum, left, MoulinMajority.Threshold.pr_lazy, sum_congr rfl fun i _ => right i, ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (Moulin.Proof.OneKey.lazy_le_sum _ _ fun o => ?_)
  rw [fixed_goal o R fun _ => noDraw_pure _, sum_congr rfl fun i _ => fixed_goal o R fun y => (still_part i y.1 y.2).1,
    ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← mul_sum]
  by_cases m : y ∈ (fixed o R).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  split_ifs with bad
  swap; · exact zero_le
  obtain ⟨s, -, m⟩ := (mem_support_fixed_bind _).1 m
  obtain ⟨L, u⟩ := lift o _ [] _ (opened_all dec B n _) y m
  obtain ⟨i, mi, e⟩ := some_part o hG u bad.1 bad.2.2
  exact le_trans (if_pos e).ge (single_le_sum (f := fun i => if eval o (part i y.1 y.2) then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) mi)
end MoulinMajority.Sealed.Identify.Split

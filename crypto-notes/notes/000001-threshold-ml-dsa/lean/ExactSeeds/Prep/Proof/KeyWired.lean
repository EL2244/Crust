import ExactSeeds.Prep.Statement.KeyWritten
import ExactSeeds.Prep.Proof.KeyGatesTop
import ExactSeeds.Prep.Proof.WiredChain
import ExactSeeds.Prep.Proof.WiredExtract
/-! # The written program of key generation computes the folds -/
noncomputable section
namespace ExactSeeds.Prep.Key.Wired
open Classical Finset KeyBatch Lines Wiring
open Common hiding shown
open ExactSeeds.Proof (bit_num num_lt bit_div bit_mod bit_of_lt)
open Gated (Case group bit_line)
open Table (Entered)
open scoped BigOperators

/-- The runs of a design, with the gates `F`. -/
@[reducible] def world (D : Design) (F : ℕ → Wiring.Gate (Early D.c D.g) (In D.n D.ι)) (cap : ℕ) : World (Early D.c D.g) (In D.n D.ι) where
  Ω := Case D
  view τ ω := D.before ω.x.opened (τ + 1)
  input a ω := ω.v a
  enters a := D.times.enter a.1.1
  F := F
  cap := cap
variable {D : Design} {F : ℕ → Wiring.Gate (Early D.c D.g) (In D.n D.ι)} {cap L : ℕ}
theorem mem_rows (c : Chain D.ι) : c ∈ (List.range D.M).map D.plan.chain ↔ ∃ i, D.chain i = c := by
  refine List.mem_map.trans ⟨fun ⟨l, _, e⟩ => ⟨_, e⟩, fun ⟨i, e⟩ => ⟨i.val, List.mem_range.2 (ZMod.val_lt i), ?_⟩⟩
  exact (congrArg D.chain (ZMod.natCast_zmod_val i)).trans e
variable (hT : D.times = schedule) (few : ∀ i, terms (D.chain i) ≤ L) (le : 6 * L + 6 ≤ cap)
include hT few le in
/-- The digits of the lines of a family, one in each round. -/
theorem lined_ok (G : Family) (m : ℕ) : Builds (world D F cap) (D.plan.lined G m) fun r =>
    ∀ l < m, Skew (world D F cap) (schedule.enter G) L (r l) fun ω => bit (D.line ω.v G l) := by
  refine (Builds.upTo _ fun a _ => chains_ok (W := world D F cap) (τ := schedule.enter G) _ (width G) L
    (u := fun ω => group ω.v G a) (fun d i _ => ?_) (fun c hc => ?_) (show L ≤ cap by omega)).bind fun r hr =>
      .pure fun l hl i => (hr _ ?_ _ ((mem_rows _).2 ⟨_, rfl⟩) i).congr fun ω => congrFun (bit_line ..).1 i
  · by_cases h : a < D.n ∧ i < 23
    · rw [show D.plan.column G a d i = _ from dif_pos h]
      exact (Holds.input (W := world D F cap) _ (by rw [← hT])).le.congr fun ω => dif_pos h
    · rw [show D.plan.column G a d i = _ from dif_neg h]
      exact .of_zero fun ω => dif_neg h
  · obtain ⟨i, rfl⟩ := (mem_rows c).1 hc
    exact few i
  · have pos := NeZero.pos D.M
    have := Nat.mul_div_le l D.M
    change l / D.M < (m + D.M - 1) / D.M
    rw [Nat.lt_div_iff_mul_lt pos, mul_comm]
    omega
include hT in
theorem reads_kept (i : Fin (D.g * 5)) :
    (world D F cap).Reads schedule.high (fun v => v.top i ≠ none) fun ω => ω.x.early.top i ≠ none := fun _ ht ω =>
  propext (Values.seen_kept ω.x (hT ▸ Nat.lt_succ_of_le ht) i)
variable (most : ∀ i, ((D.chain i).most 10 + 15) / 2 ^ 10 ≤ 19)
include hT few le most in
theorem folds_ok : Builds (world D F cap) D.plan.folds fun r =>
    ∀ y, Holds (world D F cap) (schedule.opens y - 1) (9 * L + 8) (r y) fun ω => D.read ω.x.opened (.opens y) := by
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) (i) : ω.x.early.top i = if ω.x.ten i / 64 = 0 then none else some (ω.x.ten i / 2 ^ 0) := rfl
  have c : (world D F cap).cap = cap := rfl
  refine (lined_ok hT few le .wide D.g).bind fun wide hw => (lined_ok hT few le .small _).bind fun small hs =>
    (Builds.upTo _ fun j hj => foldLarge_ok (hw j hj)).bind fun fold hf => Builds.bind (Q := fun r => ∀ i, (h : i < D.g * 5) →
      ∀ e < 10, Holds (world D F cap) 66 (9 * L + 8) (r i e) fun ω => bit (ω.x.ten ⟨i, h⟩) e) ?_ fun ten k => .pure fun y => ?_
  · refine (Builds.upTo (Q := fun i r => (h : i < D.g * 5) → ∀ e < 10,
      Holds (world D F cap) 66 (9 * L + 8) (r e) fun ω => bit (ω.x.ten ⟨i, h⟩) e) _ fun i hi => ?_).imp fun r h i hi => h i hi hi
    have lt (ω : Case D) : (D.line ω.v .small i + ω.x.four ⟨i, hi⟩ + (0 : Bit).val) / 2 ^ 10 ≤ 19 :=
      (Nat.div_le_div_right (Nat.add_le_add (bit_line ..).2 (Nat.le_of_lt_succ (num_lt 4 _)))).trans (most _)
    have four : Skew (world D F cap) 47 (2 * L + 1) (below 4 fun e => (fold (i / 5)).1 (4 * (i % 5) + e))
        fun ω => bit (ω.x.four ⟨i, hi⟩) := fun e =>
      (Skew.below 4 (fun e he => ((hf (i / 5) (Nat.div_lt_of_lt_mul (hi.trans_eq (mul_comm ..)))).1 (4 * (i % 5) + e) (by omega)).le (by simp [schedule])) e).congr
        fun ω => congrFun (bit_num 4 _) e
    refine (adder_ok (mc := 0) 14 ((hs i hi).le (τ' := 47) (m' := L) (by simp [schedule])) four .zero fun ω => by have := lt ω; omega).bind
      fun x hx => (foldSmall_ok hx lt).imp fun z hz _ e he => (hz e).le.congr fun ω => ?_
    exact (congrFun (bit_mod _ 10) e).trans (if_pos he)
  · obtain ⟨i, e | e⟩ := y
    · refine (k i i.2 (6 + e) (by omega)).congr fun ω => ?_
      change bit ((ω.x.early.top i).getD 0) (6 + e) = bit (ω.x.ten i) (6 + e)
      rw [form]
      split_ifs with c
      · exact (zero _).trans ((zero _).symm.trans (c ▸ bit_div _ 6 e))
      · rw [Option.getD_some, pow_zero, Nat.div_one]
    · refine ((k i i.2 e (by omega)).when (reads_kept hT i)).congr fun ω => ?_
      change bit ((ω.x.early.top i).getD 0) e = if ω.x.early.top i ≠ none then bit (ω.x.ten i) e else 0
      rw [form]
      by_cases c : ω.x.ten i / 64 = 0
      · rw [if_pos c, if_neg (not_not.2 rfl)]
        exact zero _
      · rw [if_neg c, if_pos (Option.some_ne_none _), Option.getD_some, pow_zero, Nat.div_one]
theorem folds_cost : Costs D.plan.folds (D.size, D.size) := by
  have line (G m) : Costs (D.plan.lined G m) (((m + D.M - 1) / D.M) • (Sizes.carries D.chain (width G), Sizes.carries D.chain (width G))) :=
    (Costs.upTo _ fun _ => chains_cost D.chain mem_rows _ _).last
  refine ((line _ _).bind fun _ => (line _ _).bind fun _ => (Costs.upTo _ fun _ => foldLarge_cost _).bind fun _ =>
    (Costs.upTo _ fun _ => (adder_cost 14).bind fun _ => foldSmall_cost _).last).mono (le_of_eq ?_)
  rw [Design.size, show (univ : Finset Family) = {.wide, .small} from rfl, sum_pair (by decide)]
  ext <;> simp [Design.count] <;> ring
theorem run_eq (p : Plan) : p.run = p.folds 0 := by unfold Plan.run; rfl

/-- The design on the rounds of the program. -/
@[reducible] def timed (D : Design) : Design := { D with times := schedule }
theorem before (o ρ) : D.written.before o ρ = (timed D).before o ρ := rfl
theorem eval_eq (o ρ w x) : D.written.eval o ρ w (D.plan.lin x) =
    summed (fun z => ∃ a ∈ D.written.since z, a < ρ) ((timed D).before o ρ) w x := by
  rw [Design.eval, summed, before]
  congr
/-- Wires that hold the openings give a program that computes the folds. -/
theorem computes (h : ∀ y, Holds (world (timed D) (gateAt D.plan.run.2) cap) (schedule.opens y - 1) L (D.plan.run.1 y)
    fun ω => (timed D).read ω.x.opened (.opens y)) : D.written.Computes := fun ξ v y => by
  let ω : Case (timed D) := ⟨ξ, Table.kept v, fun _ h => if_neg h⟩
  have o : ω.x = ⟨D.expandA, ξ, D.entries v⟩ := congrArg (Run.mk _ _) (Table.entries_congr (D := timed D) fun a e => if_pos e)
  have pos : 1 ≤ schedule.opens y ∧ schedule.opens y - 1 ≤ schedule.depth := by obtain ⟨i, k | k⟩ := y <;> simp [Times.opens, schedule]
  have := summed_through (W := world (timed D) (gateAt D.plan.run.2) cap) (d := schedule.depth) rfl ω (v := v)
    (P := fun τ z => ∃ a ∈ D.written.since z, a < τ + 1) (thr := D.written.through ω.x.opened v) (fun τ a => ?_)
    (fun τ i => by simp [Design.since]) (fun ρ a => by cases ρ <;> rfl) (fun ρ i => ?_) pos.2 (D.plan.run.1 y)
  · rw [(h y).value _ (h y).ready] at this
    simp only [Nat.sub_add_cancel pos.1, o] at this
    refine (eval_eq ..).trans (this.trans ?_)
    obtain ⟨i, k | k⟩ := y <;> rfl
  · by_cases e : Entered (timed D) a
    · have s : D.written.since (.inl a) = some (schedule.enter a.1.1) := if_pos e
      simp only [s, Option.mem_def, Option.some.injEq, exists_eq_left', Nat.lt_succ_iff]
      exact ite_congr rfl (fun _ => (if_pos e).symm) fun _ => rfl
    · have s : D.written.since (.inl a) = none := if_neg e
      have z : ω.v a = 0 := if_neg e
      simp [s, z]
  · rw [Design.through, Sum.elim_inr]
    simp only [List.map_map, Function.comp_def, eval_eq]
theorem written : Design.Written := fun D L most few => by
  obtain ⟨short, holds⟩ := folds_ok (D := timed D) (F := gateAt D.plan.run.2) rfl few le_rfl most 0 (at_gateAt (by rw [run_eq]))
  have cost := folds_cost (D := D) 0
  rw [← run_eq] at short holds cost
  refine ⟨⟨⟨fun F => by cases F <;> simp [schedule], by simp [schedule]⟩, by simp [schedule], fun x => ⟨Nat.le_add_left .., x.2⟩⟩,
    computes holds, ⟨card_node.trans cost.1, ?_⟩, fun o => ⟨fun x => ?_, fun y => (reads_le _ o).trans ((holds y).few o)⟩, cost⟩
  · simp only [List.length_map]
    exact sum_prods.trans cost.2
  · have s := short _ (List.getElem_mem x.1.2) o
    refine ⟨(reads_le _ o).trans s.1, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨(reads_le _ o).trans (s.2 u hu).1, (reads_le _ o).trans (s.2 u hu).2⟩
end ExactSeeds.Prep.Key.Wired

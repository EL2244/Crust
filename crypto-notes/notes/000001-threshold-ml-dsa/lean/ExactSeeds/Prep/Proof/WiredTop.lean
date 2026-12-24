import ExactSeeds.Prep.Proof.WiredBatch
import ExactSeeds.Prep.Proof.WiredExtract
/-! # The written program of a batch meets its claim -/
noncomputable section
namespace ExactSeeds.Prep.Wired
open Classical Finset Batch Lines Sizes Wiring
open Common hiding shown
open Gates (Case small_le)
open ExactSeeds.Proof (bit_mod)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {B B' L : ℕ}
section Batch
variable {F : ℕ → Wiring.Gate (Plan.View N) (In D.n D.ι)}
theorem batch_ok (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (thin : D.Thin L B B') :
    Builds (world D F B) (plan D b).batch fun x =>
      (∀ y, Holds (world D F B) (D.times.opens y - 1) B' (x.1 y) fun ω => D.opened ω.x.opened y) ∧
      ∀ y, Holds (world D F B) D.times.depth B' (x.2 y)
        fun ω => D.value ((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)) .bit y := by
  have cap : 4 * L + 11 ≤ (world D F B).cap := thin.2.1
  unfold Plan.batch
  refine Builds.bind (lined_ok thin.1 (le_trans (by omega) thin.2.1)) fun line h => ?_
  have nonce (l) (hl : l < b .nonce) : Skew (world D F B) 1 L (line .nonce l) fun ω => bit (D.line ω.v .nonce l) := by
    simpa [hT, schedule, Stock.family] using h .nonce l hl
  have digit (u l) (hl : l < b (.digit u)) : Skew (world D F B) 1 L (line (.digit u) l) fun ω => bit (D.line ω.v (.digit u) l) := by
    simpa [hT, schedule, Stock.family] using h (.digit u) l hl
  refine Builds.bind (Builds.upTo _ fun l hl => foldLarge_ok (nonce l hl)) fun x hx => ?_
  refine Builds.bind (Builds.all all_uses.1 fun u => Builds.upTo _ fun l hl => foldSmall_ok (digit u l hl) fun ω =>
    (Nat.div_le_div_right (Nat.le_add_right ..)).trans (small_le hN ω.v (s := .digit u) rfl l)) fun ten ht => ?_
  refine Builds.bind (Builds.all all_parts.1 fun P => Builds.upTo _ fun i hi => part_ok hT hN hb thin h (fun l hl => (hx l hl).1) hi)
    fun made hp => ?_
  refine Builds.pure ⟨opens_ok hT hb thin h (fun l hl => (hx l hl).2) (fun u l hl e he => (ht u l hl e).le.congr fun ω => ?_) hp,
    gives_ok hT hb thin hp⟩
  exact (congrFun (bit_mod _ 10) e).trans (if_pos he)
theorem batch_cost (hN : D.Narrow) : Costs (plan D b).batch (D.size b) := by
  refine Costs.mono (lined_cost.bind fun _ => (Costs.upTo _ fun _ => foldLarge_cost _).bind fun _ =>
    (Costs.all all_uses fun _ => Costs.upTo _ fun _ => foldSmall_cost _).bind fun _ =>
    Costs.last (Costs.all all_parts fun P => Costs.upTo _ fun i => part_cost hN P i)) (le_of_eq ?_)
  rw [Design.size, ← add_assoc, ← add_assoc]
end Batch

theorem run_eq (p : Plan N) : p.run = p.batch 0 := by unfold Plan.run; rfl
/-- On each run, a sum over coefficients has the value of its wire. -/
theorem eval_eq (ω : Case (D.written b)) {v : In D.n D.ι → Bit} (hv : ∀ a, Proof.Table.Entered (D.written b) ω.s.r a → ω.v a = v a)
    {τ : ℕ} (hτ : τ ≤ (D.written b).times.depth) (w : (D.plan b).Sum) :
    (D.written b).eval ω.s.r ω.x.opened (τ + 1) ((D.written b).through ω.s.r ω.x.opened v τ) ((D.plan b).lin ω.s.r w) =
      (world (D.written b) (gateAt (D.plan b).run.2) B).ev τ ω w := by
  have same (ρ x w) : (D.written b).eval ω.s.r ω.x.opened (ρ + 1) x ((D.plan b).lin ω.s.r w) =
      summed (fun y => ∃ a ∈ (D.written b).since ω.s.r y, a < ρ + 1) (ω.s.r, (D.written b).before ω.s.r ω.x.opened (ρ + 1)) x w := by
    unfold Design.eval summed
    congr
  rw [same]
  refine summed_through (W := world (D.written b) (gateAt (D.plan b).run.2) B) rfl ω (v := v)
    (P := fun τ y => ∃ a ∈ (D.written b).since ω.s.r y, a < τ + 1) (thr := (D.written b).through ω.s.r ω.x.opened v)
    (fun τ a => ?_) (fun τ i => ?_) (fun ρ a => by cases ρ <;> rfl) (fun ρ i => ?_) hτ w
  · by_cases e : Proof.Table.Entered (D.written b) ω.s.r a
    · have : (D.written b).since ω.s.r (.inl a) = some ((D.written b).times.enter a.1.1.family) := if_pos e
      rw [this, ← hv a e]
      simp
    · have : (D.written b).since ω.s.r (.inl a) = none := if_neg e
      simp [this, ω.clean a e]
  · exact ⟨fun ⟨_, e, lt⟩ => Nat.le_of_lt_succ ((Option.some.inj e).trans_lt lt), fun h => ⟨_, rfl, Nat.lt_succ_of_le h⟩⟩
  · rw [Design.through, Sum.elim_inr, List.map_map]
    simp only [Function.comp_def, same]
theorem written : Design.Written := fun N D b L B B' hN hb thin => by
  intro E
  have ok : E.times.Ok := by
    refine ⟨fun F => ?_, ?_⟩
    · cases F <;> simp [E, schedule]
    · simp only [E, schedule, reduceCtorEq, if_true, if_false]
      omega
  obtain ⟨short, opens, gives⟩ := batch_ok (D := E) (F := gateAt (D.plan b).run.2) rfl hN hb thin 0 
    (at_gateAt (congrArg (fun x => gateAt x.2) (run_eq (D.plan b))))
  have size := batch_cost (D := E) (b := b) hN 0
  rw [show (plan E b).batch 0 = (D.plan b).run from (run_eq _).symm] at short opens gives size
  refine ⟨⟨ok, by simp only [E, schedule]; omega, fun x => ⟨Nat.succ_pos _, x.2⟩⟩, fun (s : Start D.batch) ξ v zero fits => ?_,
    ⟨card_node.trans size.1, fun r => le_trans (le_of_eq (sum_congr rfl fun _ _ => List.length_map _)) (sum_prods.trans size.2)⟩,
    fun r o => ⟨fun x => ?_, fun y => (reads_le ..).trans ((opens y).few _), fun y => (reads_le ..).trans ((gives y).few _)⟩, size⟩
  · let ω : Case E := ⟨s, ξ, fun a => if Proof.Table.Entered E s.r a then v a else 0, zero, fits, fun _ h => if_neg h⟩
    have hv (a) (e : Proof.Table.Entered E ω.s.r a) : ω.v a = v a := if_pos e
    have late : Proof.Table.Late (⟨s, ξ, E.entries v⟩ : Run E.batch) ω.x := Proof.Table.late rfl hv
    have o : ω.x.opened = (⟨s, ξ, E.entries v⟩ : Run E.batch).opened := Gates.opened_eq late
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have times : 1 ≤ E.times.opens y ∧ E.times.opens y ≤ E.times.depth := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ok
        have a := h1 .round
        cases y <;> simp only [Times.opens] <;> omega
      have := (eval_eq ω hv ((Nat.sub_le ..).trans times.2) _).trans ((opens y).value _ (opens y).ready ω)
      rwa [Nat.sub_add_cancel times.1, o] at this
    · have := ((eval_eq ω hv le_rfl _).trans ((gives y).value _ (gives y).ready ω)).trans (late.value y)
      rwa [o] at this
  · have s := short _ (List.getElem_mem x.1.2) (r, o)
    refine ⟨(reads_le ..).trans s.1, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨(reads_le ..).trans (s.2 u hu).1, (reads_le ..).trans (s.2 u hu).2⟩
end ExactSeeds.Prep.Wired

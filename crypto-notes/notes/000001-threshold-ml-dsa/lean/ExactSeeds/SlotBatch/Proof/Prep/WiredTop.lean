import ExactSeeds.SlotBatch.Proof.Prep.WiredBatch
import ExactSeeds.Prep.Proof.WiredExtract
/-! # The written program of a batch on slots meets its claim -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Wired
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Wiring
open ExactSeeds.Prep.Sizes (schedule)
open Gates (Case)
open scoped BigOperators

section Plan
variable {N : ℕ} {p : Plan N} {s : p.σ} {r : BatchReq N} {o : Opened} {w : p.Sum}
theorem run_eq (p : Plan N) (s) : p.run s = p.batch s 0 := by unfold Plan.run; rfl
/-- The slot of an input or a node, its name in the wires of this slot, and the inputs and nodes of one list among all. -/
def home (y : In p.n p.ι ⊕ p.Nodes) : p.σ := y.elim (fun a => p.group a.1.1 a.1.2.1) (·.1)
def name (y : In p.n p.ι ⊕ p.Nodes) : In p.n p.ι ⊕ ℕ := y.map id (·.2.1.1)
def among (s : p.σ) : In p.n p.ι ⊕ Node (p.run s).2 p.T.depth → In p.n p.ι ⊕ p.Nodes := Sum.map id fun i => ⟨s, i⟩
theorem named {y} (h : (p.lin r s w).coef o y ≠ 0) : home y = s ∧ name y ∈ w.terms (r, o) := by
  simp only [Plan.lin] at h
  split_ifs at h with c
  · exact ⟨c, by_contra fun n => h (by rw [← Nat.cast_zero]; exact congrArg _ (by convert Multiset.count_eq_zero.2 n; rfl))⟩
  · exact absurd rfl h
theorem name_inj {y y' : In p.n p.ι ⊕ p.Nodes} (h : home y = home y') (e : name y = name y') : y = y' := by
  rcases y with a | ⟨t, i⟩ <;> rcases y' with a' | ⟨t', i'⟩
  · exact congrArg _ (Sum.inl.inj e)
  · cases e
  · cases e
  · obtain rfl : t = t' := h
    obtain rfl : i = i' := Subtype.ext (Fin.ext (Sum.inr.inj e))
    rfl
theorem reads_le [Fintype (In p.n p.ι ⊕ p.Nodes)] {_ : DecidablePred fun y => (p.lin r s w).coef o y ≠ 0} :
    #{y | (p.lin r s w).coef o y ≠ 0} ≤ (w.terms (r, o)).card :=
  (card_le_card_of_injOn name (t := (w.terms (r, o)).toFinset) (fun _ hy => Multiset.mem_toFinset.2 (named (mem_filter.1 hy).2).2)
    fun _ h _ h' => name_inj ((named (mem_filter.1 h).2).1.trans (named (mem_filter.1 h').2).1.symm)).trans (Multiset.toFinset_card_le _)
/-- A sum on all inputs and nodes is a sum on the list of its slot. -/
theorem summed_slot [Fintype (In p.n p.ι ⊕ p.Nodes)] [Fintype (In p.n p.ι)] (P : In p.n p.ι ⊕ p.Nodes → Prop) {_ : DecidablePred P}
    (x : In p.n p.ι ⊕ p.Nodes → Bit) : ∑ y with P y, (p.lin r s w).coef o y * x y + (p.lin r s w).const o =
      summed (fun y => P (among s y) ∧ home (among s y) = s) (r, o) (fun y => x (among s y)) w := by
  have inj : Function.Injective (among s) := Sum.map_injective.2 ⟨Function.injective_id, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  refine congrArg (· + _) (sum_of_injOn (among s) inj.injOn (fun y hy => ?_) (fun y hy n => ?_) fun y hy => congrArg (· * _) ?_).symm
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    exact hy.1
  · simp only [coe_filter, mem_filter, mem_univ, true_and] at hy n
    refine mul_eq_zero_of_left (by_contra fun c => n ?_) _
    have h := (named c).1
    rcases y with a | ⟨t, i⟩
    · exact ⟨.inl a, ⟨hy, h⟩, rfl⟩
    · obtain rfl : t = s := h
      exact ⟨.inr i, ⟨hy, rfl⟩, rfl⟩
  · simp only [mem_filter, mem_univ, true_and] at hy
    refine Eq.trans ?_ (if_pos hy.2).symm
    unfold Wire.coef
    rw [show (among s y).map id (fun x : p.Nodes => x.2.1.1) = y.map id fun i => i.1.1 by cases y <;> rfl]
    congr
end Plan
theorem sum_slot {σ : Type} [Fintype σ] {β : σ → Type} [∀ s, Fintype (β s)] (f : Sigma β → ℕ) (s : σ) {_ : DecidablePred fun x : Sigma β => x.1 = s} :
    ∑ x with x.1 = s, f x = ∑ p : β s, f ⟨s, p⟩ := by
  rw [sum_filter, Fintype.sum_sigma]
  exact (sum_eq_single s (fun t _ e => sum_eq_zero fun _ _ => if_neg e) fun h => absurd (mem_univ _) h).trans
    (sum_congr rfl fun _ _ => if_pos rfl)

variable {N : ℕ} {D : Design N} {Λ : D.Pattern} {b : Stock → ℕ} {r : BatchReq N} {B : ℕ}
variable (Λ b r) in
/-- The rule, on the written design. -/
@[reducible] def rule : (D.written Λ b r).Pattern := ⟨Λ.part, Λ.test, Λ.group, Λ.digit, Λ.top, Λ.spread⟩
/-- On each run, a sum over coefficients has the value of its wire. -/
theorem eval_eq (s : D.base.σ) (ω : Case (D.written Λ b r)) {v : In D.n D.ι → Bit}
    (hv : ∀ a, Proof.Table.Entered (D.written Λ b r) ω.s.r a → ω.v a = v a) {τ : ℕ} (hτ : τ ≤ (D.written Λ b r).times.depth) (w : (D.plan Λ b r).Sum) :
    (D.written Λ b r).eval ω.s.r ω.x.opened (τ + 1) ((D.written Λ b r).through ω.s.r ω.x.opened v τ) ((D.plan Λ b r).lin ω.s.r s w) =
      (world (D.written Λ b r) (rule Λ b r) r s (gateAt ((D.plan Λ b r).run s).2) B).ev τ ω w := by
  have same (ρ x w) : (D.written Λ b r).eval ω.s.r ω.x.opened (ρ + 1) x ((D.plan Λ b r).lin ω.s.r s w) =
      summed (fun y => (∃ a ∈ (D.written Λ b r).since ω.s.r (among (p := D.plan Λ b r) s y), a < ρ + 1) ∧ home (among (p := D.plan Λ b r) s y) = s)
        (ω.s.r, (D.written Λ b r).before ω.s.r ω.x.opened (ρ + 1)) (fun y => x (among (p := D.plan Λ b r) s y)) w :=
    summed_slot (p := D.plan Λ b r) _ x
  rw [same]
  refine summed_through (W := world (D.written Λ b r) (rule Λ b r) r s (gateAt ((D.plan Λ b r).run s).2) B) rfl ω (v := v)
    (P := fun τ y => (∃ a ∈ (D.written Λ b r).since ω.s.r (among (p := D.plan Λ b r) s y), a < τ + 1) ∧ home (among (p := D.plan Λ b r) s y) = s)
    (thr := fun ρ y => (D.written Λ b r).through ω.s.r ω.x.opened v ρ (among (p := D.plan Λ b r) s y))
    (fun τ a => ?_) (fun τ i => ?_) (fun ρ a => by cases ρ <;> rfl) (fun ρ i => ?_) hτ w
  · simp only [among, home, Sum.map_inl, Sum.elim_inl, id]
    by_cases e : Proof.Table.Entered (D.written Λ b r) ω.s.r a
    · have : (D.written Λ b r).since ω.s.r (.inl a) = some ((D.written Λ b r).times.enter a.1.1.family) := if_pos e
      simp [this, ← hv a e, Nat.lt_succ_iff, ite_and]
    · have : (D.written Λ b r).since ω.s.r (.inl a) = none := if_neg e
      simp [this, ω.clean a e]
  · have : (D.written Λ b r).since ω.s.r (among (p := D.plan Λ b r) s (.inr i)) = some _ := if_pos trivial
    rw [this]
    exact ⟨fun ⟨⟨_, e, lt⟩, _⟩ => Nat.le_of_lt_succ ((Option.some.inj e).trans_lt lt), fun h => ⟨⟨_, rfl, Nat.lt_succ_of_le h⟩, rfl⟩⟩
  · change (D.written Λ b r).through ω.s.r ω.x.opened v (ρ + 1) (.inr ⟨s, i⟩) = _
    rw [Design.through, Sum.elim_inr, List.map_map]
    simp only [Function.comp_def, same]
    rfl
theorem written : Design.Written := fun N D Λ b r L B B' hN hb drops steady thin => by
  intro E
  have ok : E.times.Ok := by
    refine ⟨fun F => ?_, ?_⟩
    · cases F <;> simp [E, schedule]
    · simp only [E, schedule, reduceCtorEq, if_true, if_false]
      omega
  have all (s : D.base.σ) := batch_ok (D := E) (Λ := rule Λ b r) (r := r) (s := s) (F := gateAt ((D.plan Λ b r).run s).2) rfl hN hb
    ⟨drops.nonces, drops.digits, drops.rounds, drops.masks⟩ steady thin 0 (at_gateAt (congrArg (fun x => gateAt x.2) (run_eq (D.plan Λ b r) s)))
  have size (s : D.base.σ) := batch_cost (D := E) (Λ := rule Λ b r) (b := b) (r := r) (s := s) hN 0
  simp only [show ∀ s, (plan E (rule Λ b r) b r).batch s 0 = (D.plan Λ b r).run s from fun s => (run_eq _ s).symm] at all size
  have opening (y) : (rule Λ b r).opening r y = (D.plan Λ b r).opening y := by cases y <;> rfl
  have output (y) : (rule Λ b r).output r y = (D.plan Λ b r).output y := by cases y <;> rfl
  have opens (y) := (all _).2.1 y (opening y)
  have gives (y) := (all _).2.2.1 y (output y)
  have group (r') : Λ.group r' = Λ.group r := (steady r' r).2.1
  refine ⟨⟨ok, by simp only [E, schedule]; omega, fun x => ⟨Nat.succ_pos _, x.2.2⟩⟩, fun (z : Start D.batch) ξ v zero fits => ?_,
    ⟨fun r' x => ⟨fun t ht => ?_, fun o a h => ?_⟩, fun r' y o a h => ?_, fun r' y o a h => ?_, fun r' l e o o' a a' h h' => ?_⟩,
    fun r' o => ⟨fun x => ?_, fun y => reads_le.trans ((opens y).few _), fun y => reads_le.trans ((gives y).few _)⟩,
    fun s => ⟨⟨?_, fun r' => ?_⟩, size s⟩⟩
  · let ω : Case E := ⟨z, ξ, fun a => if Proof.Table.Entered E z.r a then v a else 0, zero, fits, fun _ h => if_neg h⟩
    have hv (a) (e : Proof.Table.Entered E ω.s.r a) : ω.v a = v a := if_pos e
    have late : Proof.Table.Late (⟨z, ξ, E.entries z.r v⟩ : Run E.batch) ω.x := Proof.Table.late hv
    have o : ω.x.opened = (⟨z, ξ, E.entries z.r v⟩ : Run E.batch).opened := Gates.opened_eq late
    refine ⟨fun y _ => ?_, fun y => ?_⟩
    · have times : 1 ≤ E.times.opens y ∧ E.times.opens y ≤ E.times.depth := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ok
        have a := h1 .round
        cases y <;> simp only [Times.opens] <;> omega
      have := (eval_eq _ ω hv ((Nat.sub_le ..).trans times.2) _).trans ((opens y).value _ (opens y).ready ω)
      rwa [Nat.sub_add_cancel times.1, o] at this
    · have := ((eval_eq _ ω hv le_rfl _).trans ((gives y).value _ (gives y).ready ω)).trans (late.value y)
      rwa [o] at this
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
    simp only [Design.Pattern.Only, group r']
    exact ⟨fun o a h => (named h).1, fun o a h => (named h).1⟩
  · simp only [group r']
    exact (named h).1
  · simp only [group r']
    refine (named h).1.trans ?_
    cases y <;> simp only [Design.Pattern.opening, Design.Pattern.line, group r', (steady r' r).1, show E.spot r' = E.spot r from (steady r' r).2.2] <;> rfl
  · simp only [group r']
    refine (named h).1.trans ?_
    cases y <;> simp only [Design.Pattern.output, (steady r' r).1] <;> rfl
  · obtain ⟨n, hn⟩ := (all _).2.2.2 l e (output _)
    have k := hn _ _ (named h).2
    refine ⟨name_inj ((named h).1.trans (named h').1.symm) (k.trans (hn _ _ (named h').2).symm), ?_⟩
    cases a
    exacts [absurd k Sum.inl_ne_inr, rfl]
  · have s := (all x.1).1 _ (List.getElem_mem x.2.1.2) (r', o)
    refine ⟨reads_le.trans s.1, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨reads_le.trans (s.2 u hu).1, reads_le.trans (s.2 u hu).2⟩
  · rw [card_eq_sum_ones, sum_slot, ← card_eq_sum_ones]
    exact card_node.trans (size s).1
  · rw [sum_slot]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => List.length_map _)) (sum_prods.trans (size s).2)
end ExactSeeds.SlotBatch.Prep.Wired

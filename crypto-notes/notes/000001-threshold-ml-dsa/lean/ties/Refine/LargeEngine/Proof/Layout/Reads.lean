import Refine.LargeEngine.Proof.Layout.Numbers
import Refine.LargeEngine.Proof.Keys.Base
/-! # What runs read of a plan -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Common (Bytes)
variable {P : Plan}

theorem nodeOk (h : Shaped P) {n : Node} (hn : n ∈ P.nodes.val) : ∃ i, nodeAt P i = n ∧ NodeOk P i := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  exact ⟨i, nodeAt_lt hi, h.nodes i hi⟩
theorem stepOk (h : Shaped P) {s : Step} (hs : s ∈ P.steps.val) : ∃ i, stepAt P i = s ∧ StepOk P i := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact ⟨i, stepAt_lt hi, h.steps i hi⟩
theorem node_small (h : Formed P) {n : Node} (hn : n ∈ P.nodes.val) : (nodeNumbers n).length ≤ 6 * (n.count.val + named n.op + 1) ∧
    (∀ k, n.shape = .Low k → k.val < 2 ^ 60) ∧ ∀ w v, n.op = .Pick w v → ∀ x ∈ v.val, x.1.val < 2 ^ 60 := by
  obtain ⟨i, rfl, -, -, h1, h2⟩ := nodeOk h.toShaped hn
  refine ⟨?_, fun k e => ?_, fun w v e x hx => ?_⟩
  · unfold nodeNumbers named
    cases e : (nodeAt P i).op <;> simp only [e] at h2 <;> simp [List.length_flatMap] <;> omega
  · have := slots_le h.terms
    rw [e] at h1
    rcases h1 with h1 | h1
    · unfold Admits at h1
      split at h1
      · cases h1
      · omega
    · cases h1.1
  · simp only [e] at h2
    have := h2.2.2.2.2 x hx
    have := count_le P w.val
    have := h.mass
    unfold countAt at *; omega
theorem step_small (h : Formed P) {s : Step} (hs : s ∈ P.steps.val) :
    (∀ p x, s.kind = .Values (.Coordinates p) x → p.val < 2 ^ 60) ∧ ∀ w ∈ s.form.linear, w.val < 2 ^ 60 := by
  obtain ⟨i, rfl, -, -, -, -, h2⟩ := stepOk h.toShaped hs
  refine ⟨fun p x e => ?_, fun w hw => ?_⟩
  · simp only [e] at h2
    have := h2.1.2.1; omega
  · have key : w.val < P.nodes.val.length := by
      have form {ρ k r q} (f : FormOk P (stepAt P i).form ρ k r q) : w.val < P.nodes.val.length := by
        obtain ⟨-, _, -, a⟩ := f.wires w (by simp [formWires, Option.mem_def.1 hw])
        exact a.1
      cases e : (stepAt P i).kind <;> simp only [e] at h2
      · exact form h2.1
      · have := h2.2.2.2.1
        split at this
        · exact form this.1
        · rw [this] at hw; cases hw
      · have := h2.2.2.2.2.2
        split at this
        · obtain ⟨-, -, w', e', -, a⟩ := this
          rw [e'] at hw; cases hw; exact a.1
        · exact form this
    have := nodes_le P; have := h.mass; omega
theorem stepNumbers_length (s : Step) : (stepNumbers s).length ≤ 2 * s.form.products.val.length + 8 := by
  unfold stepNumbers
  cases s.kind <;> cases s.form.star <;> simp [List.length_flatMap] <;> omega
theorem flat_le {α β : Type} (l : List α) (F : α → List β) (g : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, (F x).length ≤ c * g x) :
    (l.flatMap F).length ≤ c * (l.map g).sum := by
  rw [List.length_flatMap, ← List.sum_map_mul_left]; exact List.sum_le_sum h
theorem termBytes_le (t : points.Terms) : (termBytes t).length ≤ 260 := by
  unfold termBytes
  split <;> simp [List.length_flatMap]
  omega

/-- Each place leaves a vector in its own ring. -/
theorem ring_used (h : Shaped P) {s : Step} (hs : s ∈ P.steps.val) : s.ring ≠ .Huge ∧ ∃ n ∈ P.nodes.val, n.ring = s.ring := by
  obtain ⟨i, rfl, -, -, -, h1, h2⟩ := stepOk h hs
  refine ⟨h1, ?_⟩
  have has {w ρ k q} (a : Has P w ρ k q) : ∃ n ∈ P.nodes.val, n.ring = ρ := ⟨_, nodeAt_mem a.1, a.2.1⟩
  cases e : (stepAt P i).kind <;> simp only [e] at h2
  · exact has h2.2.2.1
  · exact has h2.2.2.2.2.1
  · rename_i t x
    by_cases c : Widens t
    · obtain ⟨a, -, b⟩ := h2.2.2.2.2.1 c
      exact ⟨_, nodeAt_mem a, b⟩
    · simpa only [heldIn, if_neg c] using has h2.2.1
theorem levels_bounds (h : Formed P) : 1 ≤ levels P ∧ levels P ≤ 20 := by
  have key (T) (hT : T ∈ P.tests.val) (R) (e : T.rows = some R) : 1 ≤ R.blocks.val.length ∧ R.blocks.val.length ≤ 20 := by
    have a := (h.tests T hT).2
    simp only [e] at a
    have f := layout_facts P.steps.val T.ring (weights_le P) h.mass
    have l := congrArg List.length a.2.2.1
    rw [nats_length] at l
    refine ⟨l ▸ List.length_pos_iff.2 fun c => ?_, l ▸ f.2.2.2.1⟩
    have := f.2.1
    rw [c] at this; exact absurd this (by decide)
  refine ⟨?_, most_le fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h.some
    obtain ⟨h1, h2⟩ := ring_used h.toShaped hs
    have : s.ring ∈ P.tests.val.map (·.ring) := by
      rw [h.rings, List.mem_filter]
      exact ⟨by cases s.ring <;> simp, by simpa using h2⟩
    obtain ⟨T, hT, e⟩ := List.mem_map.1 this
    have a := (h.tests T hT).2
    cases e' : T.rows with
    | none =>
      simp only [e', e] at a
      rcases a with a | ⟨a, -, b, -⟩
      exacts [absurd a h1, absurd a (b s hs)]
    | some R => exact (key T hT R e').1.trans (le_most (List.mem_map.2 ⟨T, hT, by simp [e']⟩))
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
    cases e : T.rows with
    | none => simp
    | some R => exact (key T hT R e).2

theorem vecEq {T : Type} [DecidableEq T] (I : core.cmp.PartialEq T T) (h : ∀ x y, I.eq x y = ok (decide (x = y))) (a b : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq I a b = ok (decide (a = b)) := by
  have key : ∀ x y : List T, x.length = y.length → (x.zip y).allM (fun p => I.eq p.1 p.2) = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil => rintro (_ | _) l <;> simp_all [List.allM]; rfl
    | cons u x ih =>
      rintro (_ | ⟨v, y⟩) l
      · simp at l
      · rw [List.zip_cons_cons, List.allM, h, bind_tc_ok, ih y (by simpa using l)]
        by_cases c : u = v <;> simp [c]; rfl
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact (key _ _ ‹_›).trans (by simp [alloc.vec.Vec.eq_iff])
  · rename_i c
    rw [decide_eq_false fun e => c (by rw [e])]
theorem wireEq (a b : Wire) : Wire.Insts.CoreCmpPartialEqWire.eq a b = ok (decide (a = b)) := by
  simp [Wire.Insts.CoreCmpPartialEqWire.eq]
theorem pairEq {U T : Type} [DecidableEq U] [DecidableEq T] (I : core.cmp.PartialEq U U) (K : core.cmp.PartialEq T T) (h : ∀ x y, I.eq x y = ok (decide (x = y)))
    (h' : ∀ x y, K.eq x y = ok (decide (x = y))) (a b : U × T) : Pair.Insts.CoreCmpPartialEqPair.eq I K a b = ok (decide (a = b)) := by
  by_cases c : a.1 = b.1 <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, h, h', c, Prod.ext_iff]
theorem opEq (a b : Op) : Op.Insts.CoreCmpPartialEqOp.eq a b = ok (decide (a = b)) := by
  have e1 := vecEq (Pair.Insts.CoreCmpPartialEqPair Wire.Insts.CoreCmpPartialEqWire core.cmp.PartialEqU64)
    (pairEq _ _ wireEq fun x y => by simp [core.cmp.impls.PartialEqU64.eq])
  have e2 := vecEq Wire.Insts.CoreCmpPartialEqWire wireEq
  have e3 := vecEq (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize core.cmp.PartialEqBool)
    (pairEq _ _ (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) fun x y => by simp [core.cmp.impls.PartialEqBool.eq])
  have e4 (x y : Words) : Words.Insts.CoreCmpPartialEqWords.eq x y = ok (decide (x = y)) := by
    cases x; cases y; unfold Words.Insts.CoreCmpPartialEqWords.eq; split <;> simp_all
  unfold Op.Insts.CoreCmpPartialEqOp.eq
  cases a <;> cases b <;> simp only [read_discriminant, Op.read_discriminant, e1, e2, e3, e4, wireEq, Std.lift, bind_tc_ok,
    core.cmp.impls.PartialEqUsize.eq, core.cmp.impls.PartialEqU64.eq] <;> simp
  all_goals split <;> simp_all

variable [W : Fact Words64]
theorem digest_spec (h : Formed P) : Plan.digest P ⦃ r => bytes r.val = planDigest P ⦄ := by
  have := umax
  have hm := h.mass
  have l0 := termBytes_le P.terms
  have b1 := flat_le P.nodes.val nodeNumbers _ 6 fun n hn => (node_small h hn).1
  have b2 := flat_le P.steps.val (fun s => List.range (2 * s.form.products.val.length + 8)) weight 4 fun s _ => by
    have := Nat.le_mul_of_pos_right (s.form.products.val.length + 2) (Nat.succ_pos s.count.val)
    simp only [List.length_range, weight, Nat.succ_eq_add_one] at *; omega
  have b3 : (P.steps.val.flatMap stepNumbers).length ≤ 4 * (P.steps.val.map weight).sum :=
    le_trans (by simp only [List.length_flatMap]; exact List.sum_le_sum fun s _ => by simpa using stepNumbers_length s) b2
  have b4 := weights_le P
  have b5 : (P.nodes.val.map fun n => n.count.val + named n.op + 1).sum ≤ mass P := by unfold mass; omega
  have := Bool.toNat_le P.groups
  have := Bool.toNat_le P.values
  have e1 := UScalar.cast_fromBool_val_eq .Usize P.groups
  have e2 := UScalar.cast_fromBool_val_eq .Usize P.values
  unfold Plan.digest
  simp only [Std.lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have l1 := congrArg List.length ho
  rw [bytes_length] at l1
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (numbers_spec o _ [P.groups.toNat + 2 * P.values.toNat, P.nodes.val.length] (by simp [nats, hb, ha]) (by simp; omega))
    fun o1 h1 => ?_
  have l2 := h1.length
  simp only [List.length_cons, List.length_nil] at l2
  refine spec_bind (Pₘ := fun r => After o1 r (P.nodes.val.flatMap nodeNumbers)) ?_ fun o2 h2 => ?_
  · simp only [After, eights_flat]
    refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by rw [← eights_flat, eights_length]; omega) ?_ ?_
    · intro i it it' y hi e hc
      have := node_small h (List.getElem_mem hi)
      simp only [Plan.digest_loop0.body, step_next e, bind_tc_ok, unc, idx _ _ hi]
      exact spec_bind (node_spec _ y (by simpa using hc) this.2.1 this.2.2) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro it it' v e
      simp only [Plan.digest_loop0.body, step_next e, bind_tc_ok, unc, spec_ok]
  have l3 := h2.length
  refine spec_bind (Pₘ := fun r => After o2 r (P.steps.val.flatMap stepNumbers)) ?_ fun o3 h3 => ?_
  · simp only [After, eights_flat]
    refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 61) (by rw [← eights_flat, eights_length]; omega) ?_ ?_
    · intro i it it' y hi e hc
      have := step_small h (List.getElem_mem hi)
      have hw := le_sum weight (List.getElem_mem hi)
      have := Nat.le_mul_of_pos_right (P.steps.val[i.val].form.products.val.length + 2) (Nat.succ_pos P.steps.val[i.val].count.val)
      simp only [Plan.digest_loop1.body, step_next e, bind_tc_ok, unc, idx _ _ hi]
      refine spec_bind (step_spec _ y ?_ ‹_ ∧ _›.1 ‹_ ∧ _›.2) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
      simp only [weight, Nat.succ_eq_add_one] at *; omega
    · intro it it' v e
      simp only [Plan.digest_loop1.body, step_next e, bind_tc_ok, unc, spec_ok]
  refine spec_mono (Proof.digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  have := (h1.trans h2).trans h3
  rw [hr, planDigest, ← ho, ← this]
  simp [joined, Rust.parts]
omit W in
theorem levels_spec (P : Plan) : Plan.levels P ⦃ r => r.val = levels P ⦄ := by
  unfold Plan.levels levels
  refine index_loop _ (fun k (x : Usize) => x.val = most ((P.tests.val.take k).map fun T => (T.rows.map (·.blocks.val.length)).getD 0))
    _ _ _ _ (by simp) (by simp [most]) ?_ ?_
  · intro i it it' x hi e h
    have hl : i.val < P.tests.val.length := by simpa using hi
    rw [List.take_succ_eq_append_getElem hl, List.map_append, List.map_singleton, most_snoc, ← h]
    simp only [Plan.levels_loop.body, step_next e, bind_tc_ok, unc, idx _ _ hl]
    cases P.tests.val[i.val].rows <;> dsimp only
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · step as ⟨m, hm⟩
      exact ⟨_, rfl, by rw [hm]; simp⟩
  · intro it it' x e h
    simp only [Plan.levels_loop.body, step_next e, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem rounds_spec (h : Formed P) : Plan.rounds P ⦃ r => r.val = rounds P ⦄ := by
  have := umax
  have := last_le P; have := h.mass; have := levels_bounds h
  unfold Plan.rounds rounds
  step as ⟨a, ha⟩
  step with levels_spec as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  omega
theorem deals_spec (t : points.Terms) (run i j : Usize) (h : Valid t) (hi : i.val < 2 ^ 40) (hj : j.val < 2 ^ 40) :
    deals t run i j ⦃ r => (r = true ↔ Deals t run.val i.val j.val) ⦄ := by
  have := umax
  have := h.small
  unfold deals Deals
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb' : b.val = max run.val 1 := by rw [hb]; simp
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have : c.val * d.val ≤ 2 ^ 40 * 256 := Nat.mul_le_mul (hc ▸ (Nat.div_le_self ..).trans hi.le) (by omega)
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have := Nat.mod_lt e.val (show 0 < t.n.val by omega)
  step as ⟨g, hg⟩
  step as ⟨k, hk⟩
  rw [decide_eq_true_iff, UScalar.le_equiv, hk, hg, hf, he, hd, hc, hb', ha]

omit W in
theorem reading : Reading := fun w => by
  have : Fact Words64 := ⟨w⟩
  exact ⟨fun P => ⟨rfl, fun h => ⟨digest_spec h, levels_spec P, rounds_spec h, levels_bounds h⟩⟩, deals_spec, fun s => by simp [single_eq],
    fun t => by simp [wide_eq], by simp [SUMS], shapeEq, toEq, codeEq, opEq, nodeClone, open_eq, fun x => by
      unfold Lifted.impl.factors; simp only [UScalar.eq_equiv]; split <;> simp_all⟩

end Refine.LargeEngine.Build

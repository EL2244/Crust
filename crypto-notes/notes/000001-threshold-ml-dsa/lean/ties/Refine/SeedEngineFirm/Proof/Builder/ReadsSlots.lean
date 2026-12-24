import Refine.SeedEngineFirm.Proof.Builder.ReadsSearch
import Refine.SeedEngineFirm.Proof.Builder.Starts
import Refine.SeedEngineFirm.Proof.Plans.Counts
/-! # The slots of parts, and the bounds of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
open Proof.Vectors (Spaced)
variable {c : Program} {P : Plan}

/-- A set is empty if and only if nothing is in it. -/
theorem zero_iff {U : U32} {Part : ℕ → Prop} (h : ∀ s, U.val.testBit s ↔ Part s) : U = 0#u32 ↔ ¬ ∃ s, Part s := by
  rw [UScalar.eq_equiv, not_exists]
  exact ⟨fun e s q => by have := (h s).2 q; rw [e] at this; simp at this,
    fun e => Nat.eq_of_testBit_eq fun s => by simpa using fun q => e s ((h s).1 q)⟩
theorem or_bit (a b : U32) (s : ℕ) : (a ||| b).val.testBit s ↔ a.val.testBit s ∨ b.val.testBit s := by
  rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
/-- A loop that joins the sets of the items of a list. -/
theorem join_loop {α : Type} [Inhabited α] (l : List α) (body : Span × U32 → Result (ControlFlow (Span × U32) U32)) (q : α → ℕ → Prop) (n : Usize)
    (a : U32) (hn : n.val = l.length) (hs : ∀ (i : Usize) it it' (x : U32) y, i.val < l.length → l[i.val]! = y → y ∈ l → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x' : U32, r = .cont (it', x') ∧ ∀ s, x'.val.testBit s ↔ x.val.testBit s ∨ q y s ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, n⟩, a) ⦃ x => ∀ s, x.val.testBit s ↔ a.val.testBit s ∨ ∃ y ∈ l, q y s ⦄ :=
  each_loop l _ (fun k (x : U32) => ∀ s, x.val.testBit s ↔ a.val.testBit s ∨ ∃ y ∈ k, q y s) _ _ _ hn (by simp)
    (fun i it it' x k y hi hy _ sub e h => spec_mono (hs i it it' x y hi hy (last_mem sub) e) fun _ ⟨x', e1, e2⟩ => ⟨x', e1, fun s => by
      simp only [e2, h, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]⟩)
    fun it it' x e h => of_eq (hd it it' x e) ⟨_, rfl, h⟩
section
variable (hs : ∀ x ∈ P.nodes.val, x.slot.val < 32)
include hs
theorem slot_bit (w : Wire) (hw : w.val < P.nodes.val.length) (x : U32) (it : Span) {β : Type} : (do
    let i ← 1#u32 <<< (node P w.val).slot; ok (.cont (it, x ||| i)) : Result (ControlFlow (Span × U32) β))
      ⦃ r => ∃ x' : U32, r = .cont (it, x') ∧ ∀ s, x'.val.testBit s ↔ x.val.testBit s ∨ (node P w.val).slot.val = s ⦄ :=
  spec_bind (shift_one _ (hs _ (node_eq hw ▸ List.getElem_mem hw))) fun y hy => (spec_ok _).2 ⟨_, rfl, fun s => by rw [or_bit, hy, @eq_comm _ s]⟩
theorem slots_of_spec (l : Slice Wire) (h : ∀ w ∈ l.val, w.val < P.nodes.val.length) :
    firm.slots_of P.nodes.deref l ⦃ x => ∀ s, x.val.testBit s ↔ ∃ w ∈ l.val, (node P w.val).slot.val = s ⦄ := by
  unfold firm.slots_of firm.slots_of_loop
  refine spec_mono (join_loop l.val _ (fun w s => (node P w.val).slot.val = s) _ _ (by simp) (fun i it it' x y hi hy m e => ?_)
    fun it it' x e => by simp only [firm.slots_of_loop.body, e, bind_tc_ok, unc]) fun x hx => by simpa using hx
  simp only [firm.slots_of_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hy, sidx P.nodes.deref y (by simpa using h y m), deref_val, ← node.eq_1, lift]
  exact slot_bit hs y (h y m) ..
theorem number_slots_spec (h : ∀ x ∈ P.numbers.val, ∀ b ∈ x.bits.val, b.1.val < P.nodes.val.length) : firm.number_slots P.nodes.deref P.numbers.deref
    ⦃ x => ∀ s, x.val.testBit s ↔ ∃ y ∈ P.numbers.val, ∃ b ∈ y.bits.val, (node P b.1.val).slot.val = s ⦄ := by
  unfold firm.number_slots firm.number_slots_loop0
  refine spec_mono (join_loop P.numbers.val _ (fun y s => ∃ b ∈ y.bits.val, (node P b.1.val).slot.val = s) _ _ (by simp) (fun i it it' x y hi hy m e => ?_)
    fun it it' x e => by simp only [firm.number_slots_loop0.body, e, bind_tc_ok, unc]) fun x hx => by simpa using hx
  have at' := sidx P.numbers.deref i (by simpa using hi)
  rw [deref_val, hy] at at'
  simp only [firm.number_slots_loop0.body, e, bind_tc_ok, unc, at']
  unfold firm.number_slots_loop0_loop0
  refine spec_bind (join_loop y.bits.val _ (fun b s => (node P b.1.val).slot.val = s) _ _ (by simp) (fun j it it' x b hj hb m' e => ?_)
    fun it it' x e => by simp only [firm.number_slots_loop0_loop0.body, e, bind_tc_ok, unc]) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  simp only [firm.number_slots_loop0_loop0.body, e, bind_tc_ok, unc, at', idx _ _ hj, hb, sidx P.nodes.deref b.1 (by simpa using h y m b m'), deref_val,
    ← node.eq_1, lift]
  exact slot_bit hs b.1 (h y m b m') ..
end
section
variable (hs : ∀ x ∈ c.plan.nodes.val, x.slot.val < 32)
include hs
theorem line_parts_spec (hn : ∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, b.1.val < c.plan.nodes.val.length) (L : Line)
    (h : (∀ s ∈ L.slot, s.val < 32) ∧ ∀ w ∈ L.parts.val, w.val < c.plan.nodes.val.length) : firm.Program.line_parts c L ⦃ a b =>
      (∀ s, a.val.testBit s ↔ PartIn c.plan L s) ∧ ∀ s, b.val.testBit s ↔ Slots.Multiplies L ∧ L.slot.elim 0 (·.val) = s ⦄ := by
  unfold firm.Program.line_parts PartIn
  have e : (core.option.Option.unwrap_or L.slot 0#usize).val = L.slot.elim 0 (·.val) := by cases L.slot <;> rfl
  simp only [lift, bind_tc_ok, empty_eq]
  refine spec_bind (shift_one _ (by rw [e]; cases q : L.slot; exacts [by decide, h.1 _ q])) fun o ho => ?_
  refine spec_bind (slots_of_spec hs _ (by simpa using h.2)) fun a ha => ?_
  rw [e] at ho
  refine spec_bind (Pₘ := fun x : U32 => ∀ s, x.val.testBit s ↔ L.slot.elim 0 (·.val) = s ∨ (∃ w ∈ L.parts.val, (node c.plan w.val).slot.val = s) ∨
    L.slot = none ∧ ∃ x ∈ c.plan.numbers.val, ∃ b ∈ x.bits.val, (node c.plan b.1.val).slot.val = s) ?_ fun x hx => ?_
  · refine ite_spec (fun q => spec_bind (number_slots_spec hs hn) fun y hy => (spec_ok _).2 fun s => ?_) fun q => (spec_ok _).2 fun s => ?_
    · rw [or_bit, or_bit, ho, ha, hy, deref_val, and_iff_right (by simpa using q), or_assoc, eq_comm]
    · rw [or_bit, ho, ha, deref_val, eq_comm, iff_false_intro (show ¬ L.slot = none by simpa using q), false_and, or_false]
  have m : ((core.option.Option.is_some L.dot || decide ¬ decide (L.form.products.val = []) = true) || core.option.Option.is_some L.form.star) = true ↔
      Slots.Multiplies L := by simp [Slots.Multiplies, or_assoc, Option.isSome_iff_ne_none]
  refine ite_spec (fun q => (spec_ok _).2 ⟨hx, fun s => ?_⟩) fun q => (spec_ok _).2 ⟨hx, fun s => by simp [mt m.2 q]⟩
  rw [ho, and_iff_right (m.1 q), eq_comm]
theorem parts_in_spec (hn : ∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, b.1.val < c.plan.nodes.val.length) (l : Slice Usize)
    (h : ∀ i ∈ nats l.val, i < c.plan.lines.val.length ∧ (∀ s ∈ (line c.plan i).slot, s.val < 32) ∧
      ∀ w ∈ (line c.plan i).parts.val, w.val < c.plan.nodes.val.length) : firm.Program.parts_in c l ⦃ a b =>
      (∀ s, a.val.testBit s ↔ ∃ i ∈ nats l.val, PartIn c.plan (line c.plan i) s) ∧
      ∀ s, b.val.testBit s ↔ ∃ i ∈ nats l.val, Slots.Multiplies (line c.plan i) ∧ (line c.plan i).slot.elim 0 (·.val) = s ⦄ := by
  unfold firm.Program.parts_in firm.Program.parts_in_loop
  refine each_loop l.val _ (fun k (x : U32 × U32) => (∀ s, x.1.val.testBit s ↔ ∃ i ∈ nats k, PartIn c.plan (line c.plan i) s) ∧
    ∀ s, x.2.val.testBit s ↔ ∃ i ∈ nats k, Slots.Multiplies (line c.plan i) ∧ (line c.plan i).slot.elim 0 (·.val) = s) _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨a, b⟩ k x hi hx - sub e ⟨h1, h2⟩
    obtain ⟨lt, q⟩ := h _ (List.mem_map_of_mem (last_mem sub))
    simp only [firm.Program.parts_in_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hx, idx _ _ lt, ← line.eq_1, lift]
    refine spec_bind (line_parts_spec hs hn _ q) ?_
    rintro ⟨u, v⟩ ⟨h3, h4⟩
    refine (spec_ok _).2 ⟨_, rfl, fun s => ?_, fun s => ?_⟩ <;>
      simp only [or_bit, h1, h2, h3, h4, nats, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · rintro it it' ⟨a, b⟩ e hs
    simp only [firm.Program.parts_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
end
section
variable (h : ∀ t < P.ties.val.length, ∀ w ∈ sides P t, w < P.nodes.val.length)
include h
theorem modulus_spec (t : Usize) (ht : t.val < P.ties.val.length) {β : Type} {f : Modulus → Result β} {post : β → Prop}
    (hf : ∀ m : Modulus, m.check = gapRing (modOf P t.val) → f m ⦃ post ⦄) :
    (do let i ← Plan.modulus P t; let m ← Array.index_usize MODULI i; f m) ⦃ post ⦄ := by
  refine spec_bind (Pₘ := fun x : Usize => x.val = modOf P t.val) ?_ fun m hm => ?_
  · have hw := h _ ht
    unfold Plan.modulus modOf
    unfold sides at *
    simp only [idx _ _ ht, bind_tc_ok, empty_eq, decide_eq_true_eq]
    generalize P.ties.val[t.val]! = v at *
    cases e : v.val with
    | nil => simp [nats]
    | cons w l =>
      rw [if_neg (by simp), idx v 0#usize (by simp [e])]
      simp only [e, show (0#usize).val = 0 from rfl, List.getElem!_cons_zero, bind_tc_ok, idx _ w (hw _ (by simp [e, nats])), ringEq_eq, ← node.eq_1]
      by_cases r : (node P w.val).ring = .Short <;> simp [nats, r]
  · have := modOf_le P t.val
    step as ⟨x, hx⟩
    refine hf x ?_
    rw [← hm] at this ⊢
    rcases (show m.val = 0 ∨ m.val = 1 by omega) with c | c <;> simp [hx, c, MODULI, gapRing]
theorem linked_spec (ring : Ring) : Plan.linked P ring ⦃ a _ => (a = true ↔ ∃ t, GapIn P ring t) ⦄ := by
  unfold Plan.linked Plan.linked_loop0
  refine index_loop _ (fun k (x : Bool × Bool) => x.1 = true ↔ ∃ t < k, gapRing (modOf P t) = ring) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ha
    have hi : i.val < P.ties.val.length := by simpa using hi
    simp only [Plan.linked_loop0.body, e, bind_tc_ok, unc]
    refine modulus_spec h i hi fun x hx => ?_
    rw [hx, ringEq_eq, bind_tc_ok]
    refine ite_spec (fun q => ?_) fun q => (spec_ok _).2 ⟨_, rfl, by rw [Nat.exists_lt_succ_right, or_iff_left (mt decide_eq_true q)]; exact ha⟩
    simp only [idx _ _ hi, bind_tc_ok]
    refine spec_bind (Pₘ := fun _ => True) ?_ fun y _ => (spec_ok _).2 ⟨_, rfl, iff_of_true rfl ⟨_, Nat.lt_succ_self _, of_decide_eq_true q⟩⟩
    unfold Plan.linked_loop0_loop0
    refine each_loop P.ties.val[i.val]!.val _ (fun _ _ => True) _ _ _ (by simp) trivial (fun j it it' s k w hj hw _ sub e _ => ?_) fun it it' s e _ => ?_
    · simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok, unc, idx _ _ hi, idx _ _ hj, hw, idx _ w (h _ hi _ (List.mem_map_of_mem (last_mem sub)))]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
    · simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro it it' ⟨a, b⟩ e ha
    simp only [Plan.linked_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [GapIn] using ha⟩
end
theorem sides_spec (hs : ∀ x ∈ c.plan.nodes.val, x.slot.val < 32) (h : ∀ t < c.plan.ties.val.length, ∀ w ∈ sides c.plan t, w < c.plan.nodes.val.length)
    (ring : Ring) : firm.Program.sides c ring ⦃ x => ∀ s, x.val.testBit s ↔ GapPart c.plan ring s ⦄ := by
  unfold firm.Program.sides firm.Program.sides_upto firm.Program.sides_upto_loop
  refine spec_bind (linked_spec h ring) ?_
  rintro ⟨b, _⟩ hb
  simp only [unc, lift, bind_tc_ok]
  refine spec_bind (join_loop (List.range c.plan.ties.val.length) _ (fun t s => gapRing (modOf c.plan t) = ring ∧
    ∃ w ∈ sides c.plan t, (node c.plan w).slot.val = s) _ _ (by simp) (fun i it it' x y hi hy _ e => ?_)
    fun it it' x e => by simp only [firm.Program.sides_upto_loop.body, e, bind_tc_ok, unc]) fun x hx => (spec_ok _).2 fun s => ?_
  · have hi : i.val < c.plan.ties.val.length := by simpa using hi
    obtain rfl : i.val = y := by simpa [hi] using hy
    simp only [firm.Program.sides_upto_loop.body, e, bind_tc_ok, unc, firm.Program.sides_of, bind_assoc, lift]
    refine modulus_spec h i hi fun m hm => ?_
    simp only [hm, ringEq_eq, bind_tc_ok, idx _ _ hi]
    unfold firm.Program.sides_of_loop
    refine spec_bind (join_loop c.plan.ties.val[i.val]!.val _ (fun w s => gapRing (modOf c.plan i.val) = ring ∧ (node c.plan w.val).slot.val = s) _ _
      (by simp) (fun j it it' x w hj hw m e => ?_) fun it it' x e => by simp only [firm.Program.sides_of_loop.body, e, bind_tc_ok, unc])
      fun z hz => (spec_ok _).2 ⟨_, rfl, fun s => by simp [or_bit, hz, sides, nats, -UScalar.val_or, and_left_comm (b := _ = ring)]⟩
    have lt := h _ hi _ (List.mem_map_of_mem m)
    simp only [firm.Program.sides_of_loop.body, e, bind_tc_ok, unc, lift, idx _ _ hi, idx _ _ hj, hw, idx _ w lt, ← node.eq_1]
    exact flag_shift _ _ (hs _ (node_eq lt ▸ List.getElem_mem lt)) fun y hy => (spec_ok _).2 ⟨_, rfl, fun s => by
      rw [or_bit, hy, decide_eq_true_eq, @eq_comm _ s]⟩
  · have : (UScalar.cast_fromBool .U32 b).val.testBit s ↔ b = true ∧ s = 0 := by
      rw [UScalar.cast_fromBool_val_eq]; cases b <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    have hb : b = true ↔ _ := hb
    simp only [or_bit, this, hx, hb, GapPart, GapIn, List.mem_range, and_or_left, exists_or, ← exists_and_right, and_assoc]
    simp
theorem in_reach_eq (W : Words64) (h : Spaced c.plan) (hr : rounds c.plan < cap) : firm.Program.in_reach c =
    ok (decide (rounds c.plan < 256 ∧ (∀ x ∈ c.plan.nodes.val, x.ready.val < rounds c.plan) ∧ (∀ u ∈ c.plan.publics.val, u.ready.val < rounds c.plan) ∧
      ∀ k < 4, reach c.plan k ≤ streamEnd k)) := by
  obtain ⟨x, e, hx⟩ := Plans.reach_eq W h hr
  obtain ⟨E, eE, hE⟩ : ∃ E, firm.spot.ENDS = ok E ∧ ∀ k < 4, E.val[k]!.val = streamEnd k := by
    have w64 : System.Platform.numBits = 64 := W
    refine spec_imp_exists (spec_mono (show _ ⦃ E => nats E.val = [2 ^ 26, 2 ^ 22, 2 ^ 22, 2 ^ 22] ⦄ from ?_) fun E hE k hk => ?_)
    swap
    · have l : E.val.length = 4 := E.property
      have := congrArg (·[k]!) hE
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> simpa [nats, streamEnd, l] using this
    unfold firm.spot.ENDS
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w64] at ha hb hd hf
    simp [nats, *]
  unfold firm.Program.in_reach firm.Program.in_reach_loop0 firm.Program.in_reach_loop1 firm.Program.in_reach_loop2
  dsimp only
  rw [all_eq _ (fun i => c.plan.nodes.val[i]!.ready.val < rounds c.plan) _ _ (fun j it it' b hj e => by
      simp only [firm.Program.in_reach_loop0.body, e, bind_tc_ok, unc, idx c.plan.nodes j (by simpa using hj), UScalar.lt_equiv]; simp [rounds])
      fun it it' x e => by simp only [firm.Program.in_reach_loop0.body, e, bind_tc_ok, unc], bind_tc_ok,
    all_eq _ (fun i => c.plan.publics.val[i]!.ready.val < rounds c.plan) _ _ (fun j it it' b hj e => by
      simp only [firm.Program.in_reach_loop1.body, e, bind_tc_ok, unc, idx c.plan.publics j (by simpa using hj), UScalar.lt_equiv]; simp [rounds])
      fun it it' x e => by simp only [firm.Program.in_reach_loop1.body, e, bind_tc_ok, unc], bind_tc_ok, e, bind_tc_ok, lift, bind_tc_ok,
    all_eq _ (fun k => reach c.plan k ≤ streamEnd k) _ _ (fun j it it' b hj e => by
      have hj : j.val < 4 := by simpa using hj
      simp only [firm.Program.in_reach_loop2.body, e, bind_tc_ok, unc, eE, eq_ok (Plans.at_spec _ j hj), UScalar.le_equiv, hx _ hj, hE _ hj]
      congr)
      fun it it' x e => by simp only [firm.Program.in_reach_loop2.body, e, bind_tc_ok, unc]]
  refine congrArg ok (Bool.eq_iff_iff.2 ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, UScalar.lt_equiv, and_assoc,
    forall_at (p := fun x : Node => x.ready.val < rounds c.plan), forall_at (p := fun x : Shown => x.ready.val < rounds c.plan)]
  simp [rounds]

end Refine.SeedEngineFirm.Builder.Local

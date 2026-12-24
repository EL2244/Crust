import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Statement.Unseen
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Wide
/-! # The small calls on rings, places, families, lines, vectors and the store -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable {P : Plan}

/-! ## Reads of the lists of a plan -/
abbrev cell {T : Type} (v : alloc.vec.Vec T) (i : Usize) : Result T := v.index_usize i
theorem cell_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : cell v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ h]
theorem node_at (w : Usize) (h : w.val < P.nodes.val.length) : cell P.nodes w ⦃ x => x = node P w.val ⦄ := cell_spec _ _ h
theorem step_at (p : Usize) (h : p.val < P.steps.val.length) : cell P.steps p ⦃ x => x = step P p.val ⦄ := cell_spec _ _ h
theorem shown_at (p : Usize) (h : p.val < P.publics.val.length) : cell P.publics p ⦃ x => x = shown P p.val ⦄ := cell_spec _ _ h
theorem line_at (i : Usize) (h : i.val < P.lines.val.length) : cell P.lines i ⦃ x => x = line P i.val ⦄ := cell_spec _ _ h
theorem region_at (r : Usize) (h : r.val < P.regions.val.length) : cell P.regions r ⦃ x => x = region P r.val ⦄ := cell_spec _ _ h
/-- The places of round r, at the index r - 1. -/
theorem places_at (i : Usize) {r : ℕ} (e : i.val = r - 1) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : cell P.rounds i ⦃ x => nats x.val = places P r ⦄ := by
  refine spec_mono (cell_spec _ _ (by unfold rounds at h2; omega)) fun x hx => ?_
  rw [hx, e, places]
/-- Place number i of round r, as the loops over a round read it. -/
theorem place_at {β : Type} (h : Framed P) (r i : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hi : i.val < (places P r.val).length)
    {f : Usize → Result β} {post : β → Prop}
    (hf : ∀ p : Usize, p.val = (places P r.val)[i.val] → p.val < P.steps.val.length → (step P p.val).round.val = r.val → f p ⦃ post ⦄) :
    (do let a ← r - 1#usize; let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) P.rounds a
        let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i; f p) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  step with places_at a ha h1 h2 as ⟨v, hv⟩
  have hl : i.val < v.val.length := by rwa [← hv, nats_length] at hi
  step as ⟨p, hp⟩
  have e : p.val = (places P r.val)[i.val] := by simp [← hv, hp, nats]
  have := (h.mem_places h1 h2).1 (e ▸ List.getElem_mem hi)
  exact hf p e this.1 this.2

/-! ## Bits of sets -/
theorem bit_one {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b.val = (U.val.testBit j).toNat := by
  rw [hb, UScalar.val_and, ha]
  show U.val >>> j &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
/-- The set U without member j, as the code forms it. -/
theorem without_eq {U a b c : U32} {j : ℕ} (hj : j < 32) (ha : a.val = 1 <<< j % U32.size) (hb : b = ~~~a) (hc : c.val = (U &&& b).val) :
    members c.val = (members U.val).erase j := by
  have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hj
  have e : a.val = 2 ^ j := by rw [ha, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt this
  refine members_without hj ?_
  rw [hc, UScalar.val_and, hb, ← e]
  exact congrArg _ BitVec.toNat_not
@[step] theorem members_spec (U : U32) : program.members U ⦃ r => nats r.val = listed U.val ⦄ := by
  unfold program.members program.members_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter U.val.testBit) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < 32 := hj
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [program.members_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := bit_one ha hb
    split <;> rename_i d
    · have : U.val.testBit j.val = true := by
        have : b.val = 1 := by rw [d]; rfl
        cases g : U.val.testBit j.val <;> simp_all
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, this, nats]⟩
    · have : U.val.testBit j.val = false := by
        cases g : U.val.testBit j.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
      exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, this]⟩
  · intro it it' v e hv
    simp only [program.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
@[step] theorem larger_spec (a b : Usize) : program.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold program.larger
  split <;> rw [spec_ok] <;> scalar_tac

/-! ## Derived calls -/
@[step] theorem ringEq_spec (a b : Ring) : program.Ring.Insts.CoreCmpPartialEqRing.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [program.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, program.Ring.read_discriminant, lift]
theorem ringEq_eq (a b : Ring) : program.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (ringEq_spec a b)
  rw [e, Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)]
@[simp] theorem wireEq_eq (a b : Wire) : Wire.Insts.CoreCmpPartialEqWire.eq a b = ok (decide (a = b)) := by
  unfold Wire.Insts.CoreCmpPartialEqWire.eq; congr
@[simp] theorem wireClone_eq (a : Wire) : Wire.Insts.CoreCloneClone.clone a = ok a := rfl
/-- A vector of values whose clone is the identity. -/
theorem vecClone_eq {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem toVec_spec {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec inst s fun x _ => hc x)
  simp [e]
theorem fromElem_spec {T : Type} (inst : core.clone.Clone T) (x : T) (hc : inst.clone x = ok x) (n : Usize) :
    alloc.vec.from_elem inst x n ⦃ r => r.val = List.replicate n.val x ⦄ := by
  exact spec_mono (alloc.vec.from_elem_spec inst x n hc) fun _ h => h.1
@[step] theorem off_spec (a b : U64) : rule.off a b ⦃ r => r = false ⦄ := by
  simp [rule.off]

/-! ## Rings, places, families and lines -/
@[step] theorem ringBytes_spec (W : Words64) (ring : Ring) (count : Usize) (h : RingOk ring) (hc : count.val < 2 ^ 48) :
    program.Ring.bytes ring count ⦃ r => r.val = ringBytes ring count.val ⦄ := by
  have := umax W
  rcases h.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, -, h⟩ | ⟨n, rfl, -, h⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [program.Ring.bytes, ringBytes]
  · exact spec_mono (bytes_spec W count 1#usize (by omega) (by decide)) fun r hr => by simpa using hr
  · exact bytes_spec W count 23#usize (by omega) (by decide)
  · step; assumption
  · step; assumption
  · exact Wide.bytes_spec W count n (by omega) (by omega)
  · step as ⟨a, ha⟩
    have := Nat.mul_le_mul_right count.val (show a.val ≤ 1312 by omega)
    step as ⟨b, hb⟩
    rw [hb, ha]
  · exact Wide.bytes_spec W count 49#usize (by omega) (by decide)
  · have : prime.Six.BYTES.val = 37 := by simp [prime.Six.BYTES]
    step as ⟨b, hb⟩
    rw [hb, this]
  · exact Wide.bytes_spec W count 49#usize (by omega) (by decide)
  · step as ⟨a, ha⟩
    exact spec_mono (Wide.bytes_spec W a 49#usize (by omega) (by decide)) fun r hr => by rw [hr, ha]; rfl
  · exact bytes_spec W count 10#usize (by omega) (by decide)
  · unfold wire.bytes
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [hb, ha]; rfl
theorem shortBytes_spec (W : Words64) (count : Usize) (hc : count.val = 0) : program.Ring.bytes .Short count ⦃ r => r.val = 0 ⦄ := by
  exact spec_mono (bytes_spec W count 10#usize (by omega) (by decide)) fun r hr => by rw [hr, hc]; simp
@[step] theorem elements_spec (W : Words64) (rings : Slice Ring) (h : ∀ x ∈ rings.val, CheckRing x) (hl : rings.val.length < 2 ^ 48) :
    program.Ring.elements rings ⦃ r => r.val = eachBytes rings.val ⦄ := by
  have := umax W
  unfold program.Ring.elements program.Ring.elements_loop
  refine index_loop _ (fun k (s : Usize) => s.val = eachBytes (rings.val.take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' s hj e hs
    have hj : j.val < rings.val.length := by simpa using hj
    simp only [program.Ring.elements_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have c := h x (hx ▸ List.getElem_mem hj)
    step with ringBytes_spec W x 1#usize c.ok (by decide) as ⟨a, ha⟩
    have := eachBytes_take hj
    have := eachBytes_mono rings.val (j.val + 1)
    have := eachBytes_le fun x hx => (h x hx).ok
    have ha : a.val = ringBytes rings.val[j.val] 1 := hx ▸ ha
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' v e hv
    simp only [program.Ring.elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
@[step] theorem whole_spec (ring : Ring) (h : PlainRing ring) : program.Ring.whole ring ⦃ r => (r = true ↔ ring = .K ∨ ring = .F) ⦄ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [program.Ring.whole]
@[step] theorem size_spec (W : Words64) (s : Step) (h : Sized s) : Step.size s ⦃ r => r.val = size s ⦄ := by
  have := umax W
  have := h.count
  rw [cap_eq] at this
  unfold Step.size size
  split <;> rename_i e <;> simp only [e]
  iterate 6 exact ringBytes_spec W _ _ h.ring (by omega)
  obtain ⟨a, b, c⟩ := h.cut _ e
  step as ⟨x, hx⟩
  have : x.val ≤ s.count.val := hx ▸ Nat.div_le_self ..
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  have := Nat.mul_le_mul_left s.count.val c
  step as ⟨u, hu⟩
  simp [hu, hy, hz, hx]
@[step] theorem stepSent_spec (W : Words64) (s : Step) (h : Sized s) : Step.sent s ⦃ r => r.val = sent s ⦄ := by
  unfold Step.sent sent
  cases e : s.packed
  · simpa using size_spec W s h
  · simp
theorem stepSeen_spec (W : Words64) (s : Step) (v : Usize) (h : Sized s) (hv : v.val < 32) :
    Step.replied s v ⦃ r => r.val = seenBytes s v.val ⦄ := by
  have := umax W
  have := h.count
  have := h.sent_le
  rw [cap_eq] at *
  have fin : ∀ (b : Bool) (c : Prop) [Decidable c], (b = true ↔ c) → (do
      let i ← lift (UScalar.cast_fromBool .Usize b); let j ← Step.sent s; i * j : Result Usize) ⦃ r => r.val = if c then sent s else 0 ⦄ := by
    intro b c _ e
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have : i.val = if c then 1 else 0 := by cases b <;> simp_all
    have := Nat.mul_le_mul_right j.val (show i.val ≤ 1 by split at this <;> omega)
    step as ⟨r, hr⟩
    split <;> simp_all
  have hid : (do
      let i ← s.unseen >>> v; let i1 ← lift (i &&& 1#u32); let i2 ← lift (i1 ^^^ 1#u32); let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← Step.size s; i3 * i4 : Result Usize) ⦃ r => r.val = if s.unseen.val.testBit v.val then 0 else size s ⦄ := by
    have := h.size_le
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have b1 := bit_one hi (by rw [h1])
    have b3 : i3.val = if s.unseen.val.testBit v.val then 0 else 1 := by
      rw [h3, U32.cast_Usize_val_eq, h2, UScalar.val_xor, b1]; cases s.unseen.val.testBit v.val <;> rfl
    step with size_spec W s h as ⟨j, hj⟩
    have := Nat.mul_le_mul_right j.val (show i3.val ≤ 1 by split at b3 <;> omega)
    step as ⟨r, hr⟩
    rw [hr, b3, hj]; split <;> simp
  unfold Step.replied seenBytes Hides replied
  split <;> rename_i e <;> simp only [e, reduceCtorEq, false_or, or_false, true_or, or_true, false_and, true_and, if_false]
  · exact spec_mono (fin _ (¬ UScalar.val ‹Usize› = v.val) (by simp [UScalar.eq_equiv])) fun r hr => by rw [hr, ite_not]
  · exact spec_mono (fin _ (¬ UScalar.val ‹Usize› = v.val) (by simp [UScalar.eq_equiv])) fun r hr => by rw [hr, ite_not]
  · exact hid
  · exact hid
  · exact fin _ _ (by simp [UScalar.eq_equiv])
  · exact hid
  obtain ⟨a, b, c⟩ := h.cut _ e
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [without_eq hv hi h1 h2] at h3
  have := (Finset.card_erase_le (a := v.val)).trans (members_le s.senders.val)
  step as ⟨o, ho⟩
  have ho : o.val = i3.val := by rw [ho, U32.cast_Usize_val_eq]
  step as ⟨x, hx⟩
  have : x.val ≤ s.count.val := hx ▸ Nat.div_le_self ..
  step as ⟨y, hy⟩
  have := Nat.mul_le_mul_right y.val (show o.val ≤ 32 by omega)
  step as ⟨z, hz⟩
  step as ⟨u, hu⟩
  have := Nat.mul_le_mul_left s.count.val (b.trans c)
  step as ⟨w, hw⟩
  simp [hw, hu, hy, hz, hx, ho, h3]
theorem seenBytes_of {s : Step} (hu : s.unseen.val = 0) (v : ℕ) : seenBytes s v = replied s v := by simp [seenBytes, Hides, hu]
@[step] theorem stepReplied_spec (W : Words64) (s : Step) (v : Usize) (h : Sized s) (hv : v.val < 32) (hu : s.unseen.val = 0) :
    Step.replied s v ⦃ r => r.val = replied s v.val ⦄ := seenBytes_of hu v.val ▸ stepSeen_spec W s v h hv
@[step] theorem holds_spec (f : Family) (U : U32) (h : ∀ o w, f = .Known o w → o.val < 32) :
    Family.holds f U ⦃ r => (r = true ↔ InFamily f U.val) ⦄ := by
  rcases f with _ | ⟨o, w⟩ | u <;> simp only [Family.holds, InFamily]
  · simp
  · have := h o w rfl
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := bit_one ha hb
    split <;> rename_i d
    · have : U.val.testBit o.val = false := by
        have : b.val = 0 := by rw [d]; rfl
        cases g : U.val.testBit o.val <;> simp_all
      step as ⟨x, hx⟩
      simp [this, hx, UScalar.eq_equiv]
    · have : U.val.testBit o.val = true := by
        cases g : U.val.testBit o.val
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
        · rfl
      simp [this]
  · simp [UScalar.eq_equiv]
@[step] theorem unitBytes_spec (W : Words64) (u : program.Unit) (len : Usize) (h : u ≠ .Short) (h8 : unitBytes u ≤ 8) (hl : len.val < 2 ^ 60) :
    program.Unit.bytes u len ⦃ r => r.val = unitBytes u * len.val ⦄ := by
  have := umax W
  have := Nat.mul_le_mul_right len.val h8
  cases u <;> simp only [program.Unit.bytes, unitBytes] at * <;> first | exact (h rfl).elim | (step; simp [*])
@[step] theorem blocks_spec (W : Words64) (u : program.Unit) (len : Usize) (h8 : unitBytes u ≤ 8) (hl : len.val < 2 ^ 60) :
    program.Unit.blocks u len ⦃ r => r.val = blocksOf u len.val ⦄ := by
  have := umax W
  unfold program.Unit.blocks blocksOf
  by_cases h : u = .Short
  · subst h
    simp only [program.Unit.bytes, bind_assoc, if_true, unitBytes]
    step as ⟨c, hc⟩
    have hc : c.val = (len.val + 2) / 3 := hc
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [hb, ha, hc]; rfl
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [hb, ha, if_neg h]; rfl
@[step] theorem groups_spec (l : Line) (pack : Usize) (h : l.dot = none) (hp : 0 < pack.val) :
    Line.groups l pack ⦃ r => r.val = (l.count.val + pack.val - 1) / pack.val ⦄ := by
  simp only [Line.groups, h]
  exact core.num.Usize.div_ceil_spec _ _ hp
@[step] theorem joined_spec (l : Line) (h : l.dot = none) : Line.joined l ⦃ r => r.val = 0 ⦄ := by
  simp [Line.joined, h]
@[step] theorem plainLine_spec (ring : Ring) (count : Usize) (form : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : U64) :
    Line.plain (ring, count) form (w, u) slot rule ⦃ r => r = ⟨ring, count, form, w, u, slot, rule, none, .new Wire, 0#usize⟩ ⦄ := by
  simp [Line.plain]
@[step] theorem product_spec (a b : Wire) (c : Option Wire) :
    Form.product a b c ⦃ r => r.products.val = [(a, b)] ∧ r.linear = c ∧ r.star = none ⦄ := by
  simp [Form.product, lift, alloc.slice.Slice.into_vec]
@[step] theorem linear_spec (a : Wire) : Form.impl.linear a ⦃ r => r.products.val = [] ∧ r.linear = some a ∧ r.star = none ⦄ := by
  simp [Form.impl.linear]

/-! ## Fields of a plan -/
@[step] theorem rounds_spec (P : Plan) : Plan.impl.rounds P ⦃ r => r.val = rounds P ⦄ := by
  simp [Plan.impl.rounds, rounds]
@[step] theorem terms_spec (P : Plan) : Plan.impl.terms P ⦃ r => r = P.terms ⦄ := by
  simp [Plan.impl.terms]
@[step] theorem parties_spec (P : Plan) : Plan.impl.parties P ⦃ r => r = P.parties ⦄ := by
  simp [Plan.impl.parties]
@[step] theorem targets_spec (P : Plan) : Plan.targets P ⦃ r => nats r.val = allTargets P ⦄ := by
  unfold Plan.targets
  step as ⟨a, ha⟩
  exact spec_mono (members_spec a) fun r hr => by rw [hr, ha, UScalar.val_or]; rfl
@[step] theorem rings_spec (P : Plan) : Plan.rings P ⦃ r => r.val = checkRings P ⦄ := by
  unfold Plan.rings Plan.rings_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Ring) => v.val = (checkRings P).take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < P.folds.val.length := by simpa using hj
    have := P.folds.property
    simp only [Plan.rings_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have : v.val.length ≤ j.val := by rw [hv, List.length_take]; omega
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, List.take_succ_eq_append_getElem (by simpa [checkRings])]; simp [checkRings, hx]⟩
  · intro it it' v e hv
    simp only [Plan.rings_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv]; exact List.take_of_length_le (by simp [checkRings])⟩
@[step] theorem count_spec (P : Plan) (w : Wire) (h : w.val < P.nodes.val.length) : Plan.count P w ⦃ r => r = (node P w.val).count ⦄ := by
  unfold Plan.count
  step with node_at w h as ⟨x, hx⟩
  rw [hx]
@[step] theorem ready_spec (P : Plan) (w : Wire) (h : w.val < P.nodes.val.length) : Plan.ready P w ⦃ r => r = (node P w.val).ready ⦄ := by
  unfold Plan.ready
  step with node_at w h as ⟨x, hx⟩
  rw [hx]
@[step] theorem ready_public_spec (P : Plan) (p : Public) (h : p.val < P.publics.val.length) :
    Plan.ready_public P p ⦃ r => r = (shown P p.val).ready ⦄ := by
  unfold Plan.ready_public
  step with shown_at p h as ⟨x, hx⟩
  rw [hx]
@[step] theorem round_spec (P : Plan) (p : Place) (h : p.val < P.steps.val.length) : Plan.round P p ⦃ r => r = (step P p.val).round ⦄ := by
  unfold Plan.round
  step with step_at p h as ⟨x, hx⟩
  rw [hx]
@[step] theorem weights_ready_spec (P : Plan) (h : ∀ l ∈ P.link, l.after.val < Usize.max) :
    Plan.weights_ready P ⦃ r => r.map (·.val) = P.link.map (·.after.val + 1) ⦄ := by
  unfold Plan.weights_ready
  cases e : P.link with
  | none => simp
  | some l =>
    have := h l e
    dsimp only
    step as ⟨a, ha⟩
    simp [ha]

/-! ## Vectors and the store -/
/-- The lists that the accessors give. -/
def wordsOf : store.Data → List U64 | .Words x => x.val | _ => []
def residuesIn : store.Data → List U32 | .Residues x => x.val | _ => []
def ksOf : store.Data → List k.K | .K x => x.val | _ => []
def fsOf : store.Data → List fq.F | .F x => x.val | _ => []
def wideOf : store.Data → List U64 | .Wide x => x.val | _ => []
def lsOf : store.Data → List lam.Lam | .L x => x.val | _ => []
def psOf : store.Data → List fp.P | .P x => x.val | _ => []
def sixOf : store.Data → List prime.Six | .Six x => x.val | _ => []
def largeOf : store.Data → List large.Six | .Large x => x.val | _ => []
theorem empty_spec (T : Type) : Shared0Slice.Insts.CoreDefaultDefault.default T ⦃ r => r.val = [] ⦄ := by
  simp [Shared0Slice.Insts.CoreDefaultDefault.default]
@[step] theorem is_some_spec (d : store.Data) : store.Data.is_some d ⦃ r => (r = true ↔ d ≠ .None) ⦄ := by
  cases d <;> simp [store.Data.is_some]
@[step] theorem words_spec (d : store.Data) : store.Data.words d ⦃ r => r.val = wordsOf d ⦄ := by
  cases d <;> simp only [store.Data.words, wordsOf] <;> first | exact empty_spec _ | simp
@[step] theorem residues_spec (d : store.Data) : store.Data.residues d ⦃ r => r.val = residuesIn d ⦄ := by
  cases d <;> simp only [store.Data.residues, residuesIn] <;> first | exact empty_spec _ | simp
@[step] theorem dataK_spec (d : store.Data) : store.Data.k d ⦃ r => r.val = ksOf d ⦄ := by
  cases d <;> simp only [store.Data.k, ksOf] <;> first | exact empty_spec _ | simp
@[step] theorem dataF_spec (d : store.Data) : store.Data.f d ⦃ r => r.val = fsOf d ⦄ := by
  cases d <;> simp only [store.Data.f, fsOf] <;> first | exact empty_spec _ | simp
@[step] theorem wide_spec (d : store.Data) : store.Data.wide d ⦃ r => r.val = wideOf d ⦄ := by
  cases d <;> simp only [store.Data.wide, wideOf] <;> first | exact empty_spec _ | simp
@[step] theorem dataL_spec (d : store.Data) : store.Data.l d ⦃ r => r.val = lsOf d ⦄ := by
  cases d <;> simp only [store.Data.l, lsOf] <;> first | exact empty_spec _ | simp
@[step] theorem dataP_spec (d : store.Data) : store.Data.p d ⦃ r => r.val = psOf d ⦄ := by
  cases d <;> simp only [store.Data.p, psOf] <;> first | exact empty_spec _ | simp
@[step] theorem six_spec (d : store.Data) : store.Data.six d ⦃ r => r.val = sixOf d ⦄ := by
  cases d <;> simp only [store.Data.six, sixOf] <;> first | exact empty_spec _ | simp
@[step] theorem large_spec (d : store.Data) : store.Data.large d ⦃ r => r.val = largeOf d ⦄ := by
  cases d <;> simp only [store.Data.large, largeOf] <;> first | exact empty_spec _ | simp
@[step] theorem point_spec (s : store.Store) (w : Wire) (h : w.val < s.points.val.length) :
    store.Store.point s w ⦃ r => r = s.points.val[w.val] ⦄ := by
  unfold store.Store.point
  step; assumption
@[step] theorem value_spec (s : store.Store) (w : Wire) (h : w.val < s.values.val.length) :
    store.Store.value s w ⦃ r => r = s.values.val[w.val] ⦄ := by
  unfold store.Store.value
  step; assumption
@[step] theorem public_spec (s : store.Store) (p : Public) (h : p.val < s.publics.val.length) :
    store.Store.public s p ⦃ r => r = s.publics.val[p.val] ⦄ := by
  unfold store.Store.public
  step; assumption
@[step] theorem star_spec (s : store.Store) (w : Wire × Wire) (h : s.stars.val = []) : store.Store.star s w ⦃ r => r.val = [] ⦄ := by
  unfold store.Store.star store.Store.star_loop
  step with empty_spec as ⟨o, ho⟩
  refine index_loop _ (fun _ (v : Slice U64) => v.val = []) _ _ _ _ (by simp) ho ?_ ?_
  · intro j it it' v hj
    simp [h] at hj
  · intro it it' v e hv
    simp only [store.Store.star_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem point_is {s x} (h : Stands P s x) (w : Wire) (hw : w.val < P.nodes.val.length) :
    store.Store.point s w ⦃ r => IsVec (deg P) (deg P) (node P w.val).ring (node P w.val).count.val r (x.points w.val) ⦄ := by
  exact spec_mono (point_spec s w (h.points.1 ▸ hw)) fun r hr => hr ▸ h.points.2 _ _
theorem value_is {s x} (h : Stands P s x) (w : Wire) (hw : w.val < P.nodes.val.length) :
    store.Store.value s w ⦃ r => IsVec (deg P) 1 (node P w.val).ring (node P w.val).count.val r (x.values w.val) ⦄ := by
  exact spec_mono (value_spec s w (h.values.1 ▸ hw)) fun r hr => hr ▸ h.values.2 _ _
theorem public_any {s x} (h : Stands P s x) (p : Public) (hp : p.val < P.publics.val.length) :
    store.Store.public s p ⦃ r => IsPublic (deg P) (shown P p.val) r (x.publics p.val) ⦄ := by
  exact spec_mono (public_spec s p (h.publics.1 ▸ hp)) fun r hr => hr ▸ h.publics.2 _ _
theorem public_is {s x} (h : Stands P s x) (p : Public) (hp : p.val < P.publics.val.length) (hn : ¬ IsPicks (shown P p.val)) :
    store.Store.public s p ⦃ r => IsVec (deg P) 1 (shown P p.val).ring (shown P p.val).count.val r (x.publics p.val) ⦄ :=
  spec_mono (public_any h p hp) fun _ hr => hr.resolve_right fun c => hn c.1

/-- A loop over the items of a list, where I holds of the items passed. -/
theorem list_loop {α σ β : Type} (l : List α) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List α → σ → Prop) (post : β → Prop)
    (n : Usize) (s : σ) (hn : n.val = l.length) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' s (hi : i.val < l.length), nextOf it = ok (some i, it') → I (l.take i.val) s →
      (l.take i.val ++ [l[i.val]]).Sublist l → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (l.take i.val ++ [l[i.val]]) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I l s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k => I (l.take k)) post _ _ s (by simp) h0 (fun i it it' s hi e h => ?_) fun it it' s e h => ?_
  · rw [List.take_succ_eq_append_getElem (hn ▸ hi)]
    exact hs i it it' s (hn ▸ hi) e h (List.take_succ_eq_append_getElem (hn ▸ hi) ▸ List.take_sublist ..)
  · exact hd it it' s e (by rwa [hn, List.take_length] at h)
theorem nats_at {v : alloc.vec.Vec Usize} {l : List ℕ} (e : nats v.val = l) (i : Usize) (hi : i.val < l.length) :
    cell v i ⦃ x => x.val = l[i.val] ⦄ := by
  subst e
  have hi' : i.val < v.val.length := by simpa using hi
  exact spec_mono (cell_spec v i hi') fun x e => by rw [e, getElem!_pos v.val _ hi']; simp [nats]
theorem sides_at (P : Plan) (t : Usize) (ht : t.val < P.ties.val.length) : cell P.ties t ⦃ x => nats x.val = sides P t.val ⦄ :=
  spec_mono (cell_spec _ _ ht) fun _ e => e ▸ rfl
theorem len_nats {v : alloc.vec.Vec Usize} {l : List ℕ} (e : nats v.val = l) : (alloc.vec.Vec.len v).val = l.length := by
  rw [← e]; simp

end Refine.SeedEngine.Batch.Proof

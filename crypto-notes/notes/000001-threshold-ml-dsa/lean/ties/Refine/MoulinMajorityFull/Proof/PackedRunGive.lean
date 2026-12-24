import Refine.MoulinMajorityFull.Proof.AuditLaws
import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.PackedShapeLayoutRead
import Refine.MoulinMajorityFull.Proof.PackedShow
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.SteerBase
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Funs.Batch
import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Proof.Packed.SizeAll
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.field.Fp.Insts moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem wide_max (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw]
theorem vec_clone {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun _ _ => hc _)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec_val {T : Type} (I : core.clone.Clone T) (s : Slice T) (h : ∀ x, I.clone x = ok x) :
    alloc.slice.Slice.to_vec I s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I s fun x _ => h x)
  rw [e]; exact (spec_ok _).2 rfl
theorem show_clone (x : Reveal) : Reveal.Insts.CoreCloneClone.clone x = ok x := by
  simp [Reveal.Insts.CoreCloneClone.clone, Kind.Insts.CoreCloneClone.clone,
    vec_clone core.clone.CloneU32 (fun _ => rfl)]
theorem tab_words {l : List field.Fp} {n f} : Tab IsP l n f ↔ l.map fpOf = (List.range n).map f ∧ ∀ x ∈ l, FpOk x := by
  refine ⟨fun h => ⟨List.ext_getElem (by simp [h.1]) fun i h1 h2 => ?_, (Audit.residues_tab h).1⟩, fun ⟨e, g⟩ => ?_⟩
  · simpa using (h.2 i (by simpa using h1)).2
  · have hl : l.length = n := by simpa using congrArg List.length e
    refine ⟨hl, fun i hi => ⟨g _ (List.getElem_mem _), ?_⟩⟩
    have := congrArg (·[i]?) e
    simpa [List.getElem?_eq_getElem hi, hl ▸ hi] using this

theorem write_p (hw : System.Platform.numBits = 64) (s : Slice field.Fp) {n f} (hn : n ≤ 2 ^ 32) (h : Tab IsP s.val n f) :
    wire.write_values Moulin_majority_fullFieldScalar s ⦃ v => bytes v.val = MoulinMajority.pack [(false, n)] (ofP f) ⦄ := by
  have := wide_max hw
  refine spec_mono (Bits.write_values_spec fpLaws rfl (by rw [Audit.bits_p]; decide) s (Audit.residues_tab h).1
    (by rw [Audit.bits_p, h.1]; omega)) fun v e => ?_
  rw [e, Audit.bits_p, (Audit.residues_tab h).2, Bits.pack_one]; rfl
theorem read_any (hw : System.Platform.numBits = 64) (y : Slice U8) (hy : y.val.length < 2 ^ 32) :
    wire.read_values Moulin_majority_fullFieldScalar y ⦃ r => ∀ n, y.val.length = Form.size [(false, n)] →
      Tab IsP r.val n fun j => (MoulinMajority.unpack [(false, n)] (bytes y.val) j).1 ⦄ := by
  have := wide_max hw
  refine spec_mono (Bits.read_values_spec fpLaws rfl (by rw [Audit.bits_p]; decide) (by rw [Audit.bits_p]; decide) y (by omega))
    fun r ⟨g, e⟩ n hn => tab_words.2 ⟨?_, g⟩
  have c : 8 * y.val.length / 44 = n := by rw [hn]; exact Bits.count_of_size false n
  rw [Audit.bits_p, c] at e
  refine e.trans (List.ext_getElem (by simp [Bits.taken]) fun i h1 h2 => ?_)
  have hi : i < n := by simpa using h2
  simp only [Bits.taken, List.getElem_map, List.getElem_ofFn, List.getElem_range]
  rw [Bits.unpack_one false (by simpa [bytes] using hn) hi]; rfl
theorem vec_len (hw : System.Platform.numBits = 64) {v : wire.Vector} {n : ℕ} (h : VecIs v (false, n)) (hn : n ≤ 2 ^ 32) :
    v.len ⦃ r => r.val = Form.size [(false, n)] ⦄ := by
  have := wide_max hw
  obtain ⟨a, b, -⟩ := h
  have b : v.bits.val = 44 := b
  refine spec_mono (Bits.len_spec v (by rw [a, b]; dsimp only; omega)) fun r e => ?_
  rw [e, Bits.size_one]; simp [a, b, MoulinMajority.width]

theorem shown_le (ht : Ok t) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) : openedIn t n ≤ 2 ^ 22 ∧ t.slots * openedIn t n ≤ 2 ^ 23 := by
  obtain ⟨h1, -, -, -, h2, -⟩ := (sizes G t ht).counts
  have e : (count t false).1 = rest t false + start t 11 + 24 := rfl
  have : openedIn t n ≤ (count t false).1 := by
    rw [e, start_11]
    interval_cases n <;> simp <;> omega
  have := Nat.mul_le_mul_left t.slots this
  omega
theorem gives_le (ht : Ok t) (b : Bool) (n : ℕ) : gives t b n ≤ 2 ^ 22 := by
  have := ((sizes G t ht).counts.2.2.2.2.2.2 b)
  have h1 := place_le (t := t) (b := b) (n + 1)
  have h2 : place t b (n + 1) = place t b n + gives t b n := Finset.sum_range_succ _ _
  omega
theorem gotAt_le (j : Party G) (n : ℕ) (b : Bool) (c : ℕ) : (gotAt t j n (b, false, c)).length ≤ c := by
  unfold gotAt
  exact (List.length_filter_le _ _).trans (by simp)
theorem gotAt_facts (j : Party G) (n : ℕ) (b : Bool) (c : ℕ) : (gotAt t j n (b, false, c)).Nodup ∧ ∀ g ∈ gotAt t j n (b, false, c), g < c := by
  unfold gotAt
  exact ⟨List.nodup_range.filter _, fun g hg => List.mem_range.1 (List.mem_filter.1 hg).1⟩
theorem vectors_give {n : ℕ} (hn : n ≠ 2) : vectors t n =
    [(false, false, gives t false n), (true, false, gives t true n), (true, true, 0)] := by
  simp [vectors, hn]
theorem gotAt_none (j : Party G) (n : ℕ) (b h : Bool) : gotAt t j n (b, h, 0) = [] := by simp [gotAt]
theorem piece_shaped {j : Party G} {n : ℕ} (hn : n ≠ 2) {v w : wire.Vector}
    (hv : VecIs v (false, (gotAt t j n (false, false, gives t false n)).length))
    (hw : VecIs w (false, (gotAt t j n (true, false, gives t true n)).length)) :
    Shaped ([] ++ [v] ++ [w]) [Field.pieceAt t j (.packed n)] := by
  let z : wire.Vector := ⟨0#usize, 23#u32, ⟨8380417#64⟩⟩
  have hz : VecIs z (true, 0) := ⟨rfl, rfl, rfl⟩
  have F : FormsAre ([v, w] ++ [z]) [Field.pieceAt t j (.packed n)] := ⟨[[v, w, z]], rfl, .cons ⟨[v, w, z], [], rfl, by
    simp only [Field.pieceAt, vectors_give hn, List.map_cons, List.map_nil, gotAt_none]
    exact .cons hv (.cons hw (.cons hz .nil)), .inl ⟨rfl, rfl⟩⟩ .nil⟩
  have P : ∀ u ∈ [v, w], Plain u := fun u hu => F.plain u (List.mem_append_left _ hu)
  have E := (formsAre_self P).shaped.append (shaped_empty hz)
  rw [List.append_nil] at E
  refine Loops.shaped_of_fits P ?_ fun d => ?_
  · rw [← F.lenAll, E.lenAll]; exact (formsAre_self P).lenAll
  · rw [← F.fits, E.fits]; exact (formsAre_self P).fits d
theorem counts_at (hw : System.Platform.numBits = 64) (ht : Ok t) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {r : Broadcast G}
    (shows : Slice Reveal) (hs : Packed.flat shows.val = Packed.opensIn t r n) (k : Usize) (hk : k.val = t.slots) :
    counts shows k ⦃ z => z.1.val[0]!.val = gives t false n ∧ z.1.val[1]!.val = gives t true n ∧
      z.1.val[2]!.val = (if n = 11 then t.slots * openedIn t 11 else 0) ∧ z.2.val = openedIn t n ⦄ := by
  have f := Packed.sides_round ht r h3 h11
  have b := shown_le ht h3 h11
  have : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, hw]
  refine spec_mono (counts_spec shows k (by rw [hs, f.2, hk, Nat.add_mul]; omega)) fun z ⟨e1, e2⟩ => ?_
  rw [hs, hk, f.1] at e1
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (show z.1.val.length = 3 from z.1.property)
  rw [e] at e1 ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e1
  exact ⟨e1.1, e1.2.1, e1.2.2, by rw [e2, hs, f.2]⟩
variable [X : MoulinMajority.Rust.Ext]
omit X in
theorem party_point {seats : Slice U8} (h : seats.val.map (·.val) = sPts t) {p : ℕ} (hp : p < t.partyList.length)
    {hp' : p < seats.val.length} : seats.val[p].val = G.point t.partyList[p] := by
  have e : seats.val.map (·.val) = t.partyList.map G.point := h
  have := List.getElem_of_eq e (i := p) (by simpa using hp')
  simpa using this
theorem form_at (ht : Ok t) {s : packed.shape.Shape} (h : ShapeIs s t) {j : Party G} (hj : j ∈ t.parties) (seat : U8)
    (hseat : seat.val = G.point j) {n : ℕ} (hn : n ≠ 2) {a b : Usize} (ha : a.val = gives t false n)
    (hb : b.val = gives t true n) : packed.given.given_form s seat (Array.make 2#usize [a, b]) ⦃ r =>
      r.val[0].val = (gotAt t j n (false, false, gives t false n)).length ∧
      r.val[1].val = (gotAt t j n (true, false, gives t true n)).length ⦄ := by
  refine spec_mono (given_form_spec ht h hj seat hseat hn _) fun r e => ?_
  rw [← ha, ← hb]
  exact ⟨by simpa using List.getElem_of_eq e (i := 0) (by simp), by simpa using List.getElem_of_eq e (i := 1) (by simp)⟩
theorem give_field_spec (hw : System.Platform.numBits = 64) (ht : Ok t) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {r : Broadcast G}
    {shape : packed.shape.Shape} (hsh : ShapeIs shape t) (shows : Slice Reveal)
    (hs : Packed.flat shows.val = Packed.opensIn t r n) (k : Usize) (hk : k.val = t.slots) (tables) (kept : Bool) :
    packed.prepare.give_field shape shows k tables ⦃ c => FieldIs t (n - 1) kept c (.packed n) ∧ c.entry.val = [] ∧
      c.other_entry.val = [] ∧ c.packing.val.reveals.val = shows.val ∧ c.packing.val.gives = tables ∧ c.packing.val.k.val = t.slots ⦄ := by
  have big := wide_max hw
  have m := (sizes G t ht).sizes.2.2.2.2.1
  unfold packed.prepare.give_field
  refine spec_bind (counts_at hw ht h3 h11 shows hs k hk) ?_
  rintro ⟨sides, shown⟩ ⟨s0, s1, s2, s3⟩
  dsimp only at s0 s1 s2 s3
  simp only [Std.uncurry]
  refine spec_bind (Packed.shape_parties_spec hsh) fun seats hseats => ?_
  have len : seats.val.length = t.partyList.length := by
    have := congrArg List.length hseats; simpa [sPts, holders, Task.partyList] using this
  have olds : t.partyList.length = t.parties.card := by simp [Task.partyList]
  have loop : packed.prepare.give_field_loop ⟨0#usize, seats.len⟩ shape sides shown seats
      (alloc.vec.Vec.with_capacity _ seats.len) (alloc.vec.Vec.with_capacity _ seats.len) ⦃ z =>
      List.Forall₂ (fun v j => VecsAre v ((packing t j n {}).map (·.1))) z.1.val t.partyList ∧
      List.Forall₂ (fun v j => Shaped v.val [Field.pieceAt t j (.packed n)] ∧ v.val.length ≤ 3) z.2.val t.partyList ⦄ := by
    unfold packed.prepare.give_field_loop
    refine Turns.span_loop _ (fun p (z : alloc.vec.Vec (alloc.vec.Vec wire.Vector) × alloc.vec.Vec (alloc.vec.Vec wire.Vector)) =>
      List.Forall₂ (fun v j => VecsAre v ((packing t j n {}).map (·.1))) z.1.val (t.partyList.take p) ∧
      List.Forall₂ (fun v j => Shaped v.val [Field.pieceAt t j (.packed n)] ∧ v.val.length ≤ 3) z.2.val (t.partyList.take p))
      _ _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_
    · rintro p it it' ⟨u, w⟩ hp e ⟨I1, I2⟩
      have hp : p.val < t.partyList.length := by simpa [len] using hp
      have l1 := I1.length_eq; have l2 := I2.length_eq
      simp only [List.length_take] at l1 l2
      have hj : t.partyList[p.val] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem _)
      simp only [Std.uncurry, packed.prepare.give_field_loop.body, e, bind_tc_ok, alloc.vec.Vec.with_capacity]
      step as ⟨v, hv⟩
      step as ⟨e1, he1⟩
      step as ⟨u', hu'⟩
      step as ⟨seat, hseat⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3'⟩
      refine spec_bind (form_at ht hsh hj seat (hseat ▸ party_point hseats hp) (by omega : n ≠ 2) (by rw [h2, ← s0]; simp)
        (by rw [h3', ← s1]; simp)) fun a ha => ?_
      step as ⟨wide, hwide⟩
      step as ⟨kp, hkp⟩
      step as ⟨v1, hv1⟩
      step as ⟨p1, hp1⟩
      step as ⟨v2, hv2⟩
      step as ⟨p2, hp2⟩
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [hu', List.take_add_one, List.getElem?_eq_getElem hp]
        refine List.rel_append I1 (.cons ?_ .nil)
        rw [VecsAre, he1, packing, if_pos (by omega)]
        exact .cons (s3 ▸ hv) .nil
      · rw [hw', List.take_add_one, List.getElem?_eq_getElem hp]
        refine List.rel_append I2 (.cons ⟨?_, by simp [hp2, hp1]⟩ .nil)
        rw [hp2, hp1]
        exact piece_shaped (by omega) (by rw [← ha.1, ← hwide]; exact hv1) (by rw [← ha.2, ← hkp]; exact hv2)
    · rintro it it' ⟨u, w⟩ e I
      simp only [Std.uncurry, packed.prepare.give_field_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using I⟩
  refine spec_bind loop ?_
  rintro ⟨sent, priv⟩ ⟨I1, I2⟩
  simp only [Std.uncurry, alloc.vec.Vec.with_capacity, packing_default, bind_tc_ok]
  step as ⟨i3, h3'⟩
  step as ⟨v, hv⟩
  step as ⟨cm, hcm⟩
  refine spec_bind (to_vec_val _ shows show_clone) fun v1 hv1 => ?_
  have : core.option.Option.Insts.CoreCloneClone.clone (alloc.sync.Arc.Insts.CoreCloneClone packed.given.Gives
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone) tables = ok tables := by
    cases tables <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreCloneClone.clone]
  rw [this, bind_tc_ok]
  refine spec_mono (field_give_spec _) fun c ⟨c1, c2, c3, c4, c5, c6, _⟩ => ⟨⟨?_, fun _ => ?_, ?_, by omega, c3, ?_, ht.packed⟩, c5, c6, ?_⟩
  · rw [c2]; rfl
  · rw [c2, c3]; exact ⟨nofun, nofun⟩
  · rw [c1, if_neg (by omega)]
  · rw [c4]
    refine ⟨I1, I2, ?_⟩
    rw [if_neg (by omega), VecsAre, hcm]
    exact .cons (by rw [← s2, show sides.val[2]! = i3 by simp [h3']]; exact hv) .nil
  · rw [c4]; exact ⟨hv1, rfl, hk⟩
end Refine.MoulinMajorityFull.PackedRun

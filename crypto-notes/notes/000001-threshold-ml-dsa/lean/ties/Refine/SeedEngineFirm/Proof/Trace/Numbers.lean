import Refine.SeedEngineFirm.Statement.Replay
import Refine.SeedEngine.Proof.Link.Leaves
/-! # The factors of the leaves -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Trace
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Link
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem put_spec (W : Words64) (row : Array k.K 64#usize) (low : Slice k.K) (scale : k.K) (left : Usize) (out : alloc.vec.Vec k.K)
    {f : ℕ → K} {count word : ℕ} (hl : 64 ≤ low.val.length) (e : left.val = count - 64 * word) (hw : 64 * word ≤ count) (hc : count ≤ 2 ^ 40)
    (ho : elsK out.val = (List.range (64 * word)).map f)
    (hf : ∀ a < 64, 64 * word + a < count → elK row.val[a]! * elK low.val[a]! * elK scale = f (64 * word + a)) :
    link.trace.put row low scale left out ⦃ r => elsK r.val = (List.range (min count (64 * (word + 1)))).map f ⦄ := by
  have M := umax W
  have hL := Link.lanes_val
  unfold link.trace.put link.trace.put_loop
  refine spec_bind (show _ ⦃ (n : Usize) => n.val = min left.val 64 ⦄ by split <;> exact (spec_ok _).2 (by scalar_tac)) fun n hn => ?_
  refine index_loop _ (fun a (o : alloc.vec.Vec k.K) => elsK o.val = (List.range (64 * word + a)).map f) _ _ _ _ (by simp) ho ?_ ?_
  · intro a it it' o ha en g
    have lo : o.val.length = 64 * word + a.val := by simpa using congrArg List.length g
    simp only [link.trace.put_loop.body, en, bind_tc_ok]
    step with Residue.at_spec row a (by show _ < 64; omega) as ⟨k1, e1⟩
    step with Residue.slice_at_spec low a (by omega) as ⟨k2, e2⟩
    step as ⟨k3, e3⟩
    step as ⟨k4, e4⟩
    step as ⟨o1, e5⟩
    refine ⟨_, rfl, ?_⟩
    rw [e5, ← Nat.add_assoc, List.range_succ, List.map_append, ← g, List.map_singleton, ← hf _ (by omega) (by omega), ← e1, ← e2, ← e3, ← e4]
    simp [elsK]
  · intro it it' o en g
    simp only [link.trace.put_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [g, show 64 * word + n.val = min count (64 * (word + 1)) by omega]⟩

theorem words_of (count : Usize) : core.num.Usize.div_ceil count link.powers.LANES ⦃ r => r.val = (count.val + 63) / 64 ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec _ _ (by simp [Link.lanes_val])) fun r h => by rw [h, Link.lanes_val]; rfl

theorem fixed_spec (W : Words64) (rows : Slice (Array k.K 64#usize)) (count : Usize) (low high : Slice k.K) {F L H : ℕ → K}
    (hr : Rows rows.val count.val F) (hc : count.val ≤ 2 ^ 40) (hl : 64 ≤ low.val.length ∧ ∀ a < 64, elK low.val[a]! = L a)
    (hh : (count.val + 63) / 64 ≤ high.val.length ∧ ∀ w < (count.val + 63) / 64, elK high.val[w]! = H w) :
    link.trace.fixed rows count low high ⦃ r => elsK r.val = (List.range count.val).map fun a => F a * L (a % 64) * H (a / 64) ⦄ := by
  have M := umax W
  have hL := Link.lanes_val
  unfold link.trace.fixed link.trace.fixed_loop
  step with words_of count as ⟨n, hn⟩
  refine index_loop _ (fun w (o : alloc.vec.Vec k.K) => elsK o.val = (List.range (min count.val (64 * w))).map fun a =>
    F a * L (a % 64) * H (a / 64)) _ _ _ _ (by simp) (by simp [elsK]) ?_ ?_
  · intro w it it' o hw en g
    simp only [link.trace.fixed_loop.body, en, bind_tc_ok]
    step with Residue.slice_at_spec rows w (by rw [hr.1]; omega) as ⟨a, ea⟩
    step with Residue.slice_at_spec high w (by omega) as ⟨k1, e1⟩
    step as ⟨i, ei⟩
    rw [hL] at ei
    step as ⟨i1, ei1⟩
    rw [min_eq_right (by omega)] at g
    step with put_spec W a low k1 i1 o hl.1 (by omega) (by omega) hc g (fun j hj c => by
      rw [show (64 * w.val + j) / 64 = w.val by omega, show (64 * w.val + j) % 64 = j by omega, ← rows_lane hr hj c, ← hl.2 j hj,
        ← hh.2 _ (by omega), e1, ea, SeedEngine.cell]) as ⟨o1, e2⟩
    exact ⟨_, rfl, e2⟩
  · intro it it' o en g
    simp only [link.trace.fixed_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [min_eq_left (by omega)] at g⟩

/-- Entry k holds the wire and the first n k factors of number here[k]. -/
def Filled (out : List (Wire × alloc.vec.Vec k.K)) (here : List ℕ) (wire : ℕ → ℕ) (f : ℕ → ℕ → K) (n : ℕ → ℕ) : Prop :=
  out.length = here.length ∧ ∀ j < here.length, (out[j]!).1.val = wire here[j]! ∧ elsK (out[j]!).2.val = (List.range (n j)).map (f here[j]!)
theorem Filled.congr {out here wire f n n'} (h : Filled out here wire f n) (e : ∀ j < here.length, n j = n' j) : Filled out here wire f n' :=
  ⟨h.1, fun j hj => e j hj ▸ h.2 j hj⟩
theorem Filled.eq {out here wire f c} (h : Filled out here wire f fun _ => c) :
    out.map (fun a => (a.1.val, elsK a.2.val)) = here.map fun i => (wire i, (List.range c).map (f i)) := by
  refine List.ext_getElem (by simp [h.1]) fun j h1 h2 => ?_
  have hj : j < here.length := by simpa using h2
  have := h.2 j hj
  rw [getElem!_pos out j (h.1 ▸ hj), getElem!_pos here j hj] at this
  simp [this.1, this.2]

theorem room_spec (bits : Slice (Wire × U32)) (here : Slice Usize) (count : Usize) (h : ∀ i ∈ here.val, i.val < bits.val.length) (f) :
    link.trace.room bits here count ⦃ r => Filled r.val (nats here.val) (fun i => (bits.val[i]!).1.val) f fun _ => 0 ⦄ := by
  unfold link.trace.room link.trace.room_loop
  refine index_loop _ (fun n (o : alloc.vec.Vec (Wire × alloc.vec.Vec k.K)) => o.val.length = n ∧ ∀ j < n,
    (o.val[j]!).1.val = (bits.val[(nats here.val)[j]!]!).1.val ∧ (o.val[j]!).2.val = []) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj en ⟨g1, g2⟩
    have hj : j.val < here.val.length := by simpa using hj
    have := here.property
    simp only [link.trace.room_loop.body, en, bind_tc_ok]
    step as ⟨i, ei⟩
    step with Residue.slice_at_spec bits i (h _ (ei ▸ List.getElem_mem _)) as ⟨w, a, ew⟩
    step as ⟨o1, e1⟩
    refine ⟨_, rfl, by simp [e1, g1], fun t ht => ?_⟩
    rw [e1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with c | rfl
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact g2 t c
    · rw [List.getElem!_append_right _ _ _ (by omega), g1, Nat.sub_self, Residue.nats_get, getElem!_pos here.val _ hj, ← ei, ← ew]
      simp
  · rintro it it' o en ⟨g1, g2⟩
    simp only [link.trace.room_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using g1, fun j hj => ?_⟩
    obtain ⟨a, b⟩ := g2 j (by simpa using hj)
    exact ⟨a, by rw [b]; rfl⟩

theorem put_all_spec (W : Words64) (chain : link.powers.Chain) (rows : Slice (Array k.K 64#usize)) (here : Slice Usize) (low high : Slice k.K)
    (count word : Usize) (out : Slice (Wire × alloc.vec.Vec k.K)) {wire f} (hl : 64 ≤ low.val.length) (hc : count.val ≤ 2 ^ 40)
    (hw : 64 * word.val ≤ count.val) (ho : Filled out.val (nats here.val) wire f fun _ => 64 * word.val)
    (hf : ∀ i ∈ here.val, i.val < chain.rows.val.length ∧ i.val * ((count.val + 63) / 64) + word.val < high.val.length ∧
      ∃ r, chain.rows.val[i.val]! = some r ∧ r.val < rows.val.length ∧ ∀ a < 64, 64 * word.val + a < count.val →
        SeedEngine.cell rows.val r.val a * elK low.val[a]! * elK high.val[i.val * ((count.val + 63) / 64) + word.val]! = f i.val (64 * word.val + a)) :
    link.trace.put_all (chain, rows) here (low, high) (count, word) out ⦃ r =>
      Filled r.val (nats here.val) wire f fun _ => min count.val (64 * (word.val + 1)) ⦄ := by
  have M := umax W
  have hL := Link.lanes_val
  have := high.property
  unfold link.trace.put_all link.trace.put_all_loop
  refine index_loop _ (fun n (o : Slice (Wire × alloc.vec.Vec k.K)) => Filled o.val (nats here.val) wire f fun j =>
    if j < n then min count.val (64 * (word.val + 1)) else 64 * word.val) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro j it it' o hj en ⟨g1, g2⟩
    have hj : j.val < here.val.length := by simpa using hj
    rw [nats_length] at g1 g2
    obtain ⟨f1, f2, r, f3, f4, f5⟩ := hf _ (List.getElem_mem hj)
    simp only [link.trace.put_all_loop.body, en, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    rw [← ei] at f1 f2 f3 f5
    step with cell_spec chain.rows i f1 as ⟨o1, e1⟩
    rw [f3] at e1
    subst e1
    step as ⟨i1, ei1⟩
    obtain rfl : i1 = i := ei1.trans ei.symm
    step with words_of count as ⟨i2, e2⟩
    rw [← e2] at f2 f5
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with Residue.slice_at_spec high i4 (by omega) as ⟨sc, esc⟩
    simp only [core.option.Option.unwrap_or]
    step with Residue.slice_at_spec rows r f4 as ⟨a, ea⟩
    step as ⟨i5, e5⟩
    rw [hL] at e5
    step as ⟨i6, e6⟩
    step as ⟨w, v, back, ew, eb⟩
    obtain ⟨u1, u2⟩ := g2 _ hj
    rw [getElem!_pos o.val _ (by omega), ← ew, Residue.nats_get, getElem!_pos here.val _ hj, ← ei] at u1 u2
    simp only [lt_irrefl, if_false] at u2
    step with put_spec W a low sc i6 v hl (by omega) hw hc u2 (fun t ht c => by
      rw [← f5 t ht c, esc, e4, e3, ea, SeedEngine.cell]) as ⟨v1, ev⟩
    refine ⟨_, rfl, by simp [eb, g1], fun t ht => ?_⟩
    rw [nats_length] at ht
    rw [eb, Slice.set_val_eq]
    by_cases c : t = j.val
    · subst c
      rw [Residue.nats_get, getElem!_pos here.val _ hj, ← ei, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      exact ⟨u1, by simpa using ev⟩
    · have := g2 t ht
      rw [getElem!_pos _ t (by simp; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos o.val t (by omega)]
      simpa only [show t < j.val + 1 ↔ t < j.val by omega] using this
  · rintro it it' o en g
    simp only [link.trace.put_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun j hj => if_pos (by simpa using hj)⟩

variable {P : Plan} {y : Linked} {g : Bytes} {χ : ℕ → Expo}
theorem in_slot_spec (bits : Slice (Wire × U32)) (chain : link.powers.Chain) (slot : Usize) {ws : List ℕ} (hc : Reaches chain ws)
    (hl : ws.length = bits.val.length) (h : ∀ i < bits.val.length, (bits.val[i]!).1.val < P.nodes.val.length) :
    link.trace.in_slot P bits chain slot ⦃ r => nats r.val =
      (List.range bits.val.length).filter fun i => (node P (bits.val[i]!).1.val).slot.val = slot.val ∧ ws[i]! ≠ 0 ⦄ := by
  unfold link.trace.in_slot link.trace.in_slot_loop
  refine index_loop _ (fun n (o : alloc.vec.Vec Usize) => nats o.val =
    (List.range n).filter fun i => (node P (bits.val[i]!).1.val).slot.val = slot.val ∧ ws[i]! ≠ 0) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi en g
    have hi : i.val < bits.val.length := by simpa using hi
    have lo : o.val.length ≤ i.val := by
      rw [← nats_length, g]; exact (List.length_filter_le ..).trans (by simp)
    have := bits.property
    simp only [link.trace.in_slot_loop.body, en, bind_tc_ok]
    step with Residue.slice_at_spec bits i hi as ⟨w, a, ew⟩
    have ew : w = (bits.val[i.val]!).1 := congrArg Prod.fst ew
    step with node_at (P := P) w (ew ▸ h _ hi) as ⟨n, en'⟩
    rw [List.range_succ, List.filter_append, List.filter_singleton, ← g, ← ew, ← en']
    split <;> rename_i c
    · step with cell_spec chain.rows i (by rw [hc.length]; omega) as ⟨r, er⟩
      have hr := hc.rows i.val (by omega)
      rw [← er] at hr
      cases r with
      | none => exact (spec_ok _).2 ⟨_, rfl, by simp [show ws[i.val]! = 0 from hr]⟩
      | some r =>
        simp only [Option.isSome_some, if_true]
        step as ⟨o1, e1⟩
        exact ⟨_, rfl, by rw [e1, nats_append, decide_eq_true ⟨by rw [c], hr.1⟩]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false fun d => c (UScalar.eq_of_val_eq d.1)]; simp⟩
  · intro it it' o en g
    simp only [link.trace.in_slot_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

/-- The wires of vector n that lie in slot s and have a weight. -/
def hereIn (P : Plan) (n s : ℕ) : List ℕ := (List.range (bitsN P n)).filter fun i => (node P (wireN P n i)).slot.val = s ∧ weightN P n i ≠ 0

theorem numbers_spec (W : Words64) (h : LinkOk P) (c : link.trace.Trace) {n : ℕ} (hk : KnownAt P c.state y n) (hw : Expanded P y g χ c.powers)
    (hn : n < P.numbers.val.length) (slot : Usize) (low high : Slice k.K) {L H : ℕ → K}
    (hl : 64 ≤ low.val.length ∧ ∀ a < 64, elK low.val[a]! = L a)
    (hh : wordsN P n * bitsN P n ≤ high.val.length ∧ ∀ w < wordsN P n * bitsN P n, elK high.val[w]! = H w) :
    link.trace.Trace.numbers c P (numbersAt P n) slot low high ⦃ r => r.val.map (fun a => (a.1.val, elsK a.2.val)) =
      (hereIn P n slot.val).map fun i => (wireN P n i, (List.range (numbersAt P n).count.val).map fun a =>
        (gen ^ ((weightN P n i : Expo) * etaBase P y χ n a).val + 1) * L (a % 64) * H (i * wordsN P n + a / 64)) ⦄ := by
  have hc := (numbersOk h hn).2.1
  unfold link.trace.Trace.numbers
  step with weights_of_spec as ⟨v, hv⟩
  step with Ladder.newChain_spec W as ⟨chain, hch⟩
  rw [deref_val, hv] at hch
  have wt : ∀ i < bitsN P n, (nats ((numbersAt P n).bits.val.map (·.2)))[i]! = weightN P n i := fun i hi => by simp [nats, weightN, hi]
  step with table_at h hw hn as ⟨tables, ht⟩
  step with in_slot_spec (P := P) (numbersAt P n).bits.deref chain slot hch (by simp) (fun i hi => by
    rw [deref_val] at hi ⊢; exact (wireN_is h hn hi).1) as ⟨here, eh⟩
  rw [deref_val] at eh
  have eh : nats here.val = hereIn P n slot.val :=
    eh.trans (List.filter_congr fun i hi => by rw [wt i (List.mem_range.1 hi)]; rfl)
  have mem : ∀ i ∈ here.val, i.val < bitsN P n ∧ weightN P n i.val ≠ 0 := fun i hi => by
    have : i.val ∈ hereIn P n slot.val := eh ▸ List.mem_map_of_mem hi
    have := List.mem_filter.1 this
    exact ⟨List.mem_range.1 this.1, (of_decide_eq_true this.2).2⟩
  step with Ladder.roomChain_spec as ⟨rows, hr, _⟩
  step with room_spec (numbersAt P n).bits.deref here.deref (numbersAt P n).count (fun i hi => by
    rw [deref_val] at hi ⊢; exact (mem i hi).1) (fun i a =>
    (gen ^ ((weightN P n i : Expo) * etaBase P y χ n a).val + 1) * L (a % 64) * H (i * wordsN P n + a / 64)) as ⟨out, ho⟩
  rw [deref_val, deref_val] at ho
  refine spec_bind (show _ ⦃ (b : Bool) => b = true ↔ here.val = [] ⦄ by simp [alloc.vec.Vec.is_empty]) fun b hb => ?_
  refine spec_bind (show _ ⦃ (i : Usize) => i.val ≤ wordsN P n ∧ (here.val ≠ [] → i.val = wordsN P n) ⦄ from ?_) fun words hw' => ?_
  · split <;> rename_i e
    · exact (spec_ok _).2 ⟨by simp, fun d => (d (hb.1 e)).elim⟩
    · exact spec_mono (words_of _) fun r hr => ⟨hr.le, fun _ => hr⟩
  rw [← eh]
  unfold link.trace.Trace.numbers_loop
  refine index_loop _ (fun w (z : alloc.vec.Vec (Array k.K 64#usize) × Array (Array k.K 64#usize) 1#usize × alloc.vec.Vec (Wire × alloc.vec.Vec k.K)) =>
    z.1.val.length = chain.exponents.val.length ∧ Filled z.2.2.val (nats here.val) (wireN P n) (fun i a =>
      (gen ^ ((weightN P n i : Expo) * etaBase P y χ n a).val + 1) * L (a % 64) * H (i * wordsN P n + a / 64))
      fun _ => min (numbersAt P n).count.val (64 * w)) _ _ _ _ (by simp) ⟨hr, Filled.congr ho fun _ _ => by simp⟩ ?_ ?_
  · rintro w it it' ⟨rows, base, out⟩ hw en ⟨g1, g2⟩
    dsimp only at g1 g2
    have cnt := hch.count
    have lt : w.val < wordsN P n := by omega
    have l1 : base.val.length = 1 := base.property
    simp only [link.trace.Trace.numbers_loop.body, en, bind_tc_ok, lift, Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (bases_spec W h hk hn ht w base.to_slice (by simp) (by simp; omega)) ?_
    rintro s2 ⟨b1, b2⟩
    have b1 : s2.val.length = 1 := by simpa using b1
    have eb : (base.from_slice s2).val = s2.val := Array.from_slice_val _ _ (by simpa using b1)
    step with Residue.at_spec (base.from_slice s2) 0#usize (by simp) as ⟨a, ea⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    have ev : (rows.set 0#usize a).slice.val = rows.val.set 0 a := alloc.vec.Vec.set_val_eq rows 0#usize a
    step with Ladder.runChain_spec hch (rows.set 0#usize a).slice (by rw [ev, List.length_set, g1]) as ⟨r, r1, r2⟩
    rw [ev] at r1 r2
    have r0 : r.val.length = chain.exponents.val.length := by rw [r1, List.length_set, g1]
    unfold wordsN at lt
    rw [min_eq_right (by omega)] at g2
    refine spec_bind (put_all_spec W chain _ here.deref low high _ w out.slice hl.1 (by omega) (by omega) (by rw [deref_val]; exact g2)
      fun i hi => ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, r0, by rw [deref_val] at ho; exact ho⟩
    rw [deref_val] at hi
    obtain ⟨m1, m2⟩ := mem i hi
    have hr := hch.rows i.val (by simpa using m1)
    rw [wt _ m1] at hr
    have far : i.val * wordsN P n + w.val < wordsN P n * bitsN P n := by
      have := Nat.mul_le_mul_right (wordsN P n) (show i.val + 1 ≤ _ from m1)
      rw [Nat.add_mul, Nat.mul_comm (bitsN P n)] at this
      unfold wordsN at *
      omega
    refine ⟨by rw [hch.length]; simpa using m1, far.trans_le hh.1, ?_⟩
    cases e : chain.rows.val[i.val]! with
    | none => rw [e] at hr; exact (m2 hr).elim
    | some j =>
      rw [e] at hr
      have jl : j.val < r.val.length := r0 ▸ hr.2.1
      refine ⟨j, rfl, by rw [deref_val, vec_mk_val]; exact jl, fun t ht c' => ?_⟩
      have := b2 0 (by simp) t ht c'
      simp only [Nat.add_zero] at this
      rw [show (64 * w.val + t) / 64 = w.val by omega, show (64 * w.val + t) % 64 = t by omega, ← hl.2 t ht, ← hh.2 _ far, pw_mul, ← hr.2.2,
        deref_val, vec_mk_val, r2 _ jl t ht, show SeedEngine.cell (rows.val.set 0 a) 0 t = SeedEngine.cell s2.val 0 t by
        rw [SeedEngine.cell, SeedEngine.cell, ea, eb, getElem!_pos (rows.val.set 0 _) 0 (by simp; omega), List.getElem_set_self], this]
      rfl
  · rintro it it' ⟨rows, base, out⟩ en ⟨-, g2⟩
    simp only [link.trace.Trace.numbers_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (g2.congr fun j hj => ?_).eq⟩
    rw [hw'.2 fun e => by simp [e, nats] at hj, wordsN]
    omega

end Refine.SeedEngineFirm.Proof.Trace

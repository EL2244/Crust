import Refine.MoulinUnaided.Proof.Program.Nodes
import Refine.MoulinUnaided.Proof.Program.Evaluate
import Refine.MoulinUnaided.Statement.Programs
/-! # src/program.rs: masks, openings and opened values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws u v r r' : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}
  {a b : ℕ → ℕ} {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

/-- The n masks lie at the slots a of ciphertexts, which differ and have masked nothing yet. -/
structure Unused (p : program.Program) (ws : program.Wires) (n : ℕ) (a : ℕ → ℕ) : Prop where
  wires : At p ws n a
  slot : ∀ i < n, a i < 16384 * p.layout.ciphertexts.val
  fresh : ∀ i < n, ¬ Used p (a i)
  apart : ∀ i < n, ∀ j < n, a i = a j → i = j
/-- The first n values of a. -/
def upTo (n : ℕ) (a : ℕ → ℕ) : Set ℕ := {s | ∃ i < n, a i = s}
theorem Unused.base (h : Unused p r n a) (i) (hi : i < n) : a i ≤ oneAt p := by
  have := h.slot i hi; unfold oneAt; omega
theorem Unused.mono {p' c new m} (h : Unused p r n a) (s : Step R p p' c new m) (hm : ∀ i < n, a i ∉ m) : Unused p' r n a :=
  ⟨h.wires.mono s.toLater, by rw [s.layout]; exact h.slot, fun i hi u => (s.used _ u).elim (h.fresh i hi) (hm i hi), h.apart⟩

/-- Marking masks as used changes nothing else. -/
theorem marked (g : Good R p) {w : alloc.vec.Vec U64} (hl : w.val.length = p.used.val.length) {m}
    (hm : ∀ s, Used { p with used := w } s → Used p s ∨ s ∈ m) : Step R p { p with used := w } 0 [] m :=
  ⟨⟨rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, List.prefix_rfl⟩,
    ⟨⟨g.small, g.outs, g.wires, fun n hn => ((Longer.mk (p := p) (p' := { p with used := w }) List.prefix_rfl List.prefix_rfl
      List.prefix_rfl List.prefix_rfl List.prefix_rfl le_rfl).node (R := R) (g.nodes n hn)).1, g.stored, g.values,
      fun ws h => ⟨⟨(g.opening ws h).1.below, (g.opening ws h).1.run, (g.opening ws h).1.listed, (g.opening ws h).1.one⟩, (g.opening ws h).2⟩,
      g.count, g.returned, g.waiting, g.floor, hl.trans g.used, g.toFormed.outs_kept (p' := { p with used := w }) ⟨List.prefix_rfl,
      List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩ rfl rfl fun _ h => h⟩, g.shares⟩, rfl, (List.append_nil _).symm, hm, le_rfl⟩
theorem mark_loop (g : Good R p) (hm : Unused p r n a) {e : Usize} (he : e.val = n) :
    program.Program.less_masks_loop ⟨0#usize, e⟩ p r ⦃ p' => Step R p p' 0 [] (upTo n a) ⦄ := by
  unfold program.Program.less_masks_loop
  refine index_loop _ (fun k (q : program.Program) => ∃ w, q = { p with used := w } ∧ w.val.length = p.used.val.length ∧
    ∀ s, Used q s → Used p s ∨ s ∈ upTo k a) _ _ _ _ (by simp) ⟨p.used, rfl, rfl, fun _ h => .inl h⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨w, rfl, h1, h2⟩
    have hi : i.val < n := by omega
    have lt := hm.slot i hi; have len := g.used
    simp only [program.Program.less_masks_loop.body, e, Std.lift, bind_tc_ok]
    refine spec_bind (wire_under hm.wires.valid g.wires_lt (hm.wires.len ▸ hi)) fun s hs => ?_
    rw [hm.wires.wire i hi] at hs
    refine spec_bind (Usize.rem_spec _ (by simp)) fun j hj => ?_
    have hj : j.val = a i % 64 := by simpa [hs] using hj
    refine spec_bind (U64.ShiftLeft_spec _ j (by omega)) fun bit hb => ?_
    have hb : bit.val = 2 ^ (a i % 64) := by
      rw [hb.1, hj, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    refine spec_bind (Usize.div_spec _ (by simp)) fun c hc => ?_
    have hc : c.val = a i / 64 := by simpa [hs] using hc
    refine spec_bind (vec_read _ (by omega)) fun y hy => ?_
    have clear : (y &&& bit) = 0#u64 := by
      refine UScalar.eq_of_val_eq ?_
      have : ¬ Used { p with used := w } (a i) := fun u => (h2 _ u).elim (hm.fresh i hi) fun ⟨j, hj, e⟩ => by
        have := hm.apart j (by omega) i hi e; omega
      rw [UScalar.val_and, hb, Nat.and_two_pow, hy, hc, Bool.eq_false_iff.2 this]; simp
    simp only [massert, clear, if_true, bind_tc_ok]
    refine spec_bind (Usize.div_spec _ (by simp)) fun c' hc' => ?_
    have hc' : c'.val = a i / 64 := by simpa [hs] using hc'
    refine spec_bind (vec_cell _ (by omega)) ?_
    rintro ⟨y', back⟩ ⟨e1, e2⟩
    refine spec.ret ⟨_, rfl, _, rfl, by rw [e2]; simp [h1], fun s u => ?_⟩
    unfold Used at u; dsimp only at u e1 e2
    rw [e2, get_set, hc'] at u
    have old : Used { p with used := w } s → Used p s ∨ s ∈ upTo (i.val + 1) a := fun u =>
      (h2 s u).imp_right fun ⟨j, hj, e⟩ => ⟨j, by omega, e⟩
    split at u
    · rename_i same
      rw [UScalar.val_or, Nat.testBit_or, hb, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · exact old (by rw [e1, hc', same.1] at u; exact u)
      · exact .inr ⟨i, by omega, by omega⟩
    · exact old u
  · rintro it it' _ e ⟨w, rfl, h1, h2⟩
    simp only [program.Program.less_masks_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, marked g h1 (he ▸ h2)⟩
theorem less_masks_spec (g : Good R p) (h : Has R p v n A) (hm : Unused p r n a) (room : Room p (n + 3)) :
    p.less_masks v r ⦃ y => Step R p y.2 (n + 3) [] (upTo n a) ∧ Has R y.2 y.1 n (fun i => A i - cell (a i)) ∧
      (Rdys p v → Rdys y.2 y.1) ⦄ := by
  unfold program.Program.less_masks
  refine spec_bind (len_spec _) fun e he => ?_
  refine spec_bind (mark_loop g hm (he.trans hm.wires.len)) fun p1 s1 => ?_
  refine spec_bind (fp_neg fp_one) fun f hf => ?_
  obtain ⟨m1, m2⟩ := hm.wires.base g.toFormed hm.base
  refine spec_mono (combine_spec s1.good (h.mono s1.toLater) (m1.mono s1.toLater) fp_one hf
    (by have := s1.size; unfold Room at *; omega)) ?_
  rintro ⟨y, p2⟩ ⟨s2, h2, r2⟩
  refine ⟨(s1.trans s2).weaken (by omega) (by simp), h2.congr fun i _ => by simp [sub_eq_add_neg], fun rv => ?_⟩
  exact r2 (rv.mono h.valid s1.toLater) (m2.mono m1.valid s1.toLater)

theorem open_spec (g : Good R p) (h : Has R p v n A) (rdy : Rdys p v) (room : Room p (n + 1)) :
    p.open v ⦃ y => Step R p y.2 (n + 1) ((List.range n).map A) ∅ ∧ y.1.first = p.count ∧ y.1.step.val = 1 ⦄ := by
  have big := usize_big
  have sz : size p + (n + 1) < 2 ^ 31 := room
  unfold size at sz
  unfold program.Program.open
  refine spec_bind (waits_spec g.toFormed h.valid) fun w hw => ?_
  simp only [massert, hw.2 rdy, Bool.false_eq_true, not_false_eq_true, if_true, bind_tc_ok]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => ?_
  refine spec_bind (len_spec _) fun i hi => ?_
  rw [h.len] at hi
  refine spec_bind (Usize.add_spec (by omega)) fun c hc => ?_
  refine spec_bind (len_spec _) fun i2 hi2 => ?_
  rw [h.len] at hi2
  refine spec_bind (Usize.sub_spec (by omega)) fun f hf => spec.ret ⟨?_, UScalar.eq_of_val_eq (by dsimp only; omega), rfl⟩
  have lg : Longer p { p with opening := o, count := c } :=
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, by dsimp only; omega⟩
  have len : o.val.length = p.opening.val.length + 1 := by simp [ho]
  refine ⟨⟨rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, lg.count,
    List.prefix_rfl⟩, ⟨⟨⟨g.small.1, g.small.2.1, by unfold size; dsimp only; omega⟩, g.outs, g.wires,
      fun n hn => (lg.node (R := R) (g.nodes n hn)).1, g.stored, g.values, fun ws hw => ?_, ?_, ⟨?_, ?_⟩, g.waiting, g.floor,
      g.used, g.toFormed.outs_kept lg rfl rfl fun _ h => h⟩, g.shares⟩, rfl, ?_, fun _ u => .inl u, by unfold size; dsimp only; omega⟩
  · dsimp only at hw
    rw [ho, List.mem_append, List.mem_singleton] at hw
    obtain ⟨k1, k2⟩ : Valid p ws ∧ Rdys p ws := hw.elim (g.opening ws) fun e => e ▸ ⟨h.valid, rdy⟩
    exact ⟨lg.under k1 le_rfl, k2⟩
  · dsimp only; rw [ho, hc, hi, g.count]; simp [h.len]
  · have := g.returned.1; dsimp only; omega
  · dsimp only; rw [ho, List.take_append_of_le_length g.returned.1]; exact g.returned.2
  · unfold opens; dsimp only
    rw [ho, List.flatMap_append, List.flatMap_singleton, h.len]
    exact congrArg _ (List.map_congr_left fun i hi => h.den i (List.mem_range.1 hi))
theorem open_masked_spec (g : Good R p) (h : Has R p v n A) (rdy : Rdys p v) (hm : Unused p r n a) (room : Room p (2 * n + 4)) :
    p.open_masked v r ⦃ y => Step R p y.2 (2 * n + 4) ((List.range n).map fun i => A i - cell (a i)) (upTo n a) ∧
      y.1.first = p.count ∧ y.1.step.val = 1 ⦄ := by
  unfold program.Program.open_masked
  refine spec_bind (less_masks_spec g h hm (by unfold Room at *; omega)) ?_
  rintro ⟨y, p1⟩ ⟨s1, h1, r1⟩
  refine spec_mono (open_spec s1.good h1 (r1 rdy) (by have := s1.size; unfold Room at *; dsimp only at *; omega)) ?_
  rintro ⟨o, p2⟩ ⟨s2, e1, e2⟩
  exact ⟨(s1.trans s2).weaken (by omega) (by simp), e1.trans (UScalar.eq_of_val_eq (by simpa using s1.count_eq g)), e2⟩

theorem zip_loop (g : Formed R p) {vs : Slice program.Wires} {m : ℕ} (hm : vs.val.length = m)
    (h : ∀ j < m, Valid p vs.val[j]! ∧ vs.val[j]!.len.val = n) (small : n * m < 2 ^ 31) {e : Usize} (he : e.val = n)
    {z : alloc.vec.Vec U32} (hz : z.val = []) :
    program.Program.open_zipped_loop0 ⟨0#usize, e⟩ p vs z ⦃ l =>
      nats l.val = (List.range (n * m)).map fun i => wireAt p vs.val[i % m]! (i / m) ⦄ := by
  have big := usize_big
  unfold program.Program.open_zipped_loop0
  refine index_loop _ (fun k (l : alloc.vec.Vec U32) =>
    nats l.val = (List.range (k * m)).map fun i => wireAt p vs.val[i % m]! (i / m)) _ _ _ _ (by simp) (by simp [hz, nats]) ?_ ?_
  · intro i it it' l hi e hl
    have hi : i.val < n := by omega
    have top : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
    simp only [program.Program.open_zipped_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun l => nats l.val = (List.range (i.val * m + m)).map fun i => wireAt p vs.val[i % m]! (i / m)) ?_
      fun l' hl' => spec.ret ⟨l', rfl, by rwa [Nat.succ_mul]⟩
    unfold program.Program.open_zipped_loop0_loop0
    refine index_loop _ (fun k (l : alloc.vec.Vec U32) =>
      nats l.val = (List.range (i.val * m + k)).map fun i => wireAt p vs.val[i % m]! (i / m)) _ _ _ _ (by simp) hl ?_ ?_
    · intro k it it' l hk e hl
      have hk : k.val < m := by simpa [hm] using hk
      have len : l.val.length = i.val * m + k.val := by simpa [nats] using congrArg List.length hl
      simp only [program.Program.open_zipped_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (slice_read _ (by omega)) fun w hw => ?_
      subst hw
      refine spec_bind (at_spec g (h k hk).1 (by rw [(h k hk).2]; exact hi)) fun w1 h1 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [Nat.succ_mul] at top; omega)) fun l' hl' => spec.ret ⟨l', rfl, ?_⟩
      rw [hl', ← Nat.add_assoc, List.range_succ, List.map_append, ← hl, nats, nats, List.map_append]
      simp only [List.map_singleton, h1.1]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    · intro it it' l e hl
      simp only [program.Program.open_zipped_loop0_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨l, rfl, by simpa [hm] using hl⟩
  · intro it it' l e hl
    simp only [program.Program.open_zipped_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨l, rfl, he ▸ hl⟩
theorem nats_range {ty} {l : List (UScalar ty)} {k : ℕ} {f : ℕ → ℕ} (h : nats l = (List.range k).map f) :
    l.length = k ∧ ∀ i < k, l[i]!.val = f i := by
  have len : l.length = k := by simpa [nats] using congrArg List.length h
  refine ⟨len, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  rw [getElem!_pos l i (by omega)]
  simpa [nats, hi, List.getElem?_eq_getElem (len ▸ hi : i < l.length)] using this
theorem open_zipped_spec (g : Good R p) {vs : Slice program.Wires} {m : ℕ} (hm : vs.val.length = m) (pos : 0 < m)
    {Y : ℕ → ℕ → Val} (h : ∀ j < m, Has R p vs.val[j]! n (Y j) ∧ Rdys p vs.val[j]!) (room : Room p (2 * (n * m) + 2)) :
    p.open_zipped vs ⦃ y => Step R p y.2 (2 * (n * m) + 2) ((List.range (n * m)).map fun i => Y (i % m) (i / m)) ∅ ∧
      y.1.first = p.count ∧ y.1.step.val = m ⦄ := by
  have big := usize_big
  have sz : size p + (2 * (n * m) + 2) < 2 ^ 31 := room
  have lanes : ∀ i < n * m, i % m < m ∧ i / m < n := fun i hi =>
    ⟨Nat.mod_lt _ pos, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  unfold program.Program.open_zipped
  refine spec_bind (slice_read _ (by simpa [hm] using pos)) fun w hw => ?_
  refine spec_bind (len_spec _) fun e he => ?_
  have he : e.val = n := by rw [he, hw]; exact (h 0 pos).1.len
  refine spec_bind (Usize.mul_spec (by simp only [he, Slice.len_val, Slice.length, hm]; omega)) fun _ _ => ?_
  refine spec_bind (zip_loop g.toFormed hm (fun j hj => ⟨(h j hj).1.valid, (h j hj).1.len⟩) (by omega) he rfl) fun z hz => ?_
  obtain ⟨z1, z2⟩ := nats_range hz
  have below : ∀ i < n * m, wireAt p vs.val[i % m]! (i / m) < p.wires.val := fun i hi =>
    (h _ (lanes i hi).1).1.valid.below _ (by rw [(h _ (lanes i hi).1).1.len]; exact (lanes i hi).2)
  have dz : z.deref.val = z.val := by simp
  refine spec_bind (list_spec g (l := z.deref) (fun w hw => ?_) (by rw [dz, z1]; unfold Room; omega)) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (dz ▸ hw)
    rw [← getElem!_pos z.val i hi, z2 i (z1 ▸ hi)]; exact below i (z1 ▸ hi)
  rintro ⟨y, p1⟩ ⟨s1, h1⟩
  rw [dz, z1] at s1 h1
  replace h1 := h1.congr z2
  refine spec_bind (open_spec (A := fun i => Y (i % m) (i / m)) s1.good (h1.has fun i hi => ?_) (fun i hi => ?_)
    (by have := s1.size; unfold Room; dsimp only at *; omega)) ?_
  · rw [s1.den _ (below i hi)]; exact (h _ (lanes i hi).1).1.den _ (lanes i hi).2
  · rw [h1.len] at hi
    rw [h1.wire i hi]
    exact s1.rdy _ (below i hi) ((h _ (lanes i hi).1).2 _ (by rw [(h _ (lanes i hi).1).1.len]; exact (lanes i hi).2))
  rintro ⟨o, p2⟩ ⟨s2, e1, -⟩
  exact spec.ret ⟨(s1.trans s2).weaken (by omega) (by simp),
    e1.trans (UScalar.eq_of_val_eq (by simpa using s1.count_eq g)), by simp [hm]⟩

theorem opened_spec (g : Formed R p) {i : Usize} (hi : i.val < p.values.val.length) :
    p.opened i ⦃ y => Word y (R.vals i.val) ⦄ :=
  spec_mono (vec_read _ hi) fun _ h => h ▸ g.values _ hi
theorem opened_product_spec (g : Formed R p) (hL : LayoutIs p.layout cts pairs shown) (hv : shown.length ≤ p.values.val.length)
    {w : Usize} {i : ℕ} (hi : shown[i]? = some w.val) : p.opened_product w ⦃ y => Word y (R.vals i) ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hi
  have mem : w.val ∈ shown := e ▸ List.getElem_mem lt
  have inside : 16384 * cts ≤ w.val ∧ w.val < 16384 * (cts + pairs.length) := by
    rw [← hL.ranges, List.mem_flatMap] at mem
    obtain ⟨r, hr, m⟩ := mem
    have := hL.nonempty r hr
    rw [List.mem_range'_1] at m; omega
  have idx : shown.idxOf? w.val = some i := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨lt, e, fun j hj c => ?_⟩
    have := List.pairwise_iff_getElem.1 hL.rising j i (by omega) lt hj
    omega
  unfold program.Program.opened_product
  refine spec_bind (shown_index_spec hL inside) fun o ho => ?_
  rw [idx] at ho
  obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  exact spec_mono (vec_read _ (by omega)) fun _ h => h ▸ g.values _ (by omega)
theorem opened_run_spec (g : Formed R p) {first count : Usize} (h : first.val + count.val ≤ p.values.val.length) :
    p.opened_run first count ⦃ y => Fps y.val count.val fun i => R.vals (first.val + i) ⦄ := by
  have : p.values.val.length ≤ Usize.max := p.values.property
  unfold program.Program.opened_run
  refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨first, e⟩ p.values.slice (by scalar_tac)
    (by show e.val ≤ p.values.val.length; omega)) fun s hs => ⟨by have := hs.2; scalar_tac, fun i hi => ?_⟩
  rw [show s.val = List.slice first.val e.val p.values.val from hs.1, slice_get (by omega) (by omega)]
  exact g.values _ (by omega)
/-- The shares of the wires of a vector, as numbers. -/
def sharesAt (R : Run) (p : program.Program) (ws : program.Wires) (k : ℕ) : List ℕ :=
  (List.range k).map fun i => (den R p (wireAt p ws i) R.σ).val
theorem pending_inner (g : Good R p) (hw : ws ∈ p.opening.val) {e : Usize} (he : e.val = ws.len.val)
    {s : alloc.vec.Vec U64} (room : s.val.length + ws.len.val < 2 ^ 31) :
    program.Program.pending_loop0_loop0 ⟨0#usize, e⟩ p.layout p.shares p.holds_shares p.wires p.nodes p.terms p.inputs p.lists
      p.greatest p.stored p.opening p.returned p.count p.values p.waiting p.floor p.used p.outside s ws ⦃ t =>
      nats t.val = nats s.val ++ sharesAt R p ws ws.len.val ⦄ := by
  have big := usize_big
  obtain ⟨v, r⟩ := g.opening ws hw
  unfold program.Program.pending_loop0_loop0
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => nats t.val = nats s.val ++ sharesAt R p ws k) _ _ _ _ (by simp)
    (by simp [sharesAt]) ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < ws.len.val := by omega
    have len : t.val.length = s.val.length + i.val := by simpa [nats, sharesAt] using congrArg List.length ht
    have lt := v.below i hi; have := g.wires_lt
    simp only [program.Program.pending_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (wire_under v g.wires_lt hi) fun w hw => ?_
    refine spec_bind (slot_spec (by omega)) fun w1 h1 => ?_
    rw [hw] at h1
    refine spec_bind (share_spec g (w := w1) ⟨h1 ▸ lt, rfl⟩ (h1 ▸ r i hi)) fun f hf => ?_
    refine spec_bind (secret_push _ t f (by omega)) fun t' ht' => spec.ret ⟨t', rfl, ?_⟩
    rw [ht', nats, List.map_append, ← nats, ht, sharesAt, sharesAt, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_singleton]; rw [hf, h1]
  · intro it it' t e ht
    simp only [program.Program.pending_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨t, rfl, he ▸ ht⟩
theorem flat_length (l : List program.Wires) :
    (l.flatMap fun ws => sharesAt R p ws ws.len.val).length = (l.map (·.len.val)).sum := by
  simp [List.length_flatMap, sharesAt]
theorem opens_drop (g : Formed R p) : (opens R p).drop p.values.val.length =
    (p.opening.val.drop p.returned.val).flatMap fun ws => (List.range ws.len.val).map fun i => den R p (wireAt p ws i) := by
  conv_lhs => rw [opens, ← List.take_append_drop p.returned.val p.opening.val, List.flatMap_append]
  exact List.drop_left' (by rw [g.returned.2]; simp [List.length_flatMap])
theorem pending_spec (g : Good R p) :
    p.pending ⦃ y => Words y.val (((opens R p).drop p.values.val.length).map fun f => f R.σ) ⦄ := by
  have sz := g.small.2.2; unfold size at sz
  have part : ∀ l : List program.Wires, l.Sublist p.opening.val → (l.map (·.len.val)).sum ≤ p.count.val := fun l h =>
    g.count ▸ (h.map _).sum_le_sum (by simp)
  have := part _ (List.take_sublist p.returned.val _)
  have ret := g.returned
  unfold program.Program.pending
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  unfold program.Program.pending_loop0
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => p.returned.val ≤ k ∧ nats t.val =
    ((p.opening.val.take k).drop p.returned.val).flatMap fun ws => sharesAt R p ws ws.len.val) _ _ _ _ (by simpa using ret.1)
    ⟨le_rfl, by simp [nats, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro j it it' t hj e ⟨ge, ht⟩
    have hj : j.val < p.opening.val.length := by simpa using hj
    have next : (p.opening.val.take (j.val + 1)).drop p.returned.val =
        (p.opening.val.take j.val).drop p.returned.val ++ [p.opening.val[j.val]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj, getElem!_pos p.opening.val _ hj,
        List.drop_append_of_le_length (by simp; omega)]; rfl
    have bound := part _ ((List.drop_sublist p.returned.val _).trans (List.take_sublist (j.val + 1) _))
    have len := congrArg List.length ht
    rw [nats, List.length_map, flat_length] at len
    rw [next, List.map_append, List.sum_append, ← len] at bound
    simp only [program.Program.pending_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_read _ hj) fun ws hw => ?_
    subst hw
    refine spec_bind (len_spec _) fun m hm => ?_
    refine spec_bind (pending_inner g (by rw [getElem!_pos p.opening.val _ hj]; exact List.getElem_mem hj) hm
      (by simp at bound ⊢; omega)) fun t' ht' => spec.ret ⟨t', rfl, by omega, ?_⟩
    rw [ht', ht, next, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' t e ⟨-, ht⟩
    simp only [program.Program.pending_loop0.body, e, bind_tc_ok]
    refine spec.ret ⟨t, rfl, ?_⟩
    rw [Words, ht, opens_drop g.toFormed, List.take_of_length_le (by simp)]
    simp [sharesAt, List.map_flatMap, Function.comp_def]
end Refine.MoulinUnaided.Prog

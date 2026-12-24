import Refine.Nunatak.Proof.RelationsBase
import Refine.Nunatak.Proof.Wipe
/-! # The lane-major tables and the products of a lane -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes)

theorem lanes_val : params.LANES.val = 16 := by unfold params.LANES; rfl
/-- The bits of coordinate c, one for each plane. -/
def laneEntry (P : Planes) (count c : ℕ) : List ℕ := (List.range count).map fun s => (bitAt P s c).val
/-- The entries of lane x from the coordinates below k. -/
def laneUpTo (P : Planes) (count x k : ℕ) : List ℕ := ((List.range k).filter (· % 16 = x)).flatMap (laneEntry P count)
variable {P : Planes} {count words : ℕ}
theorem laneUpTo_succ (x k : ℕ) :
    laneUpTo P count x (k + 1) = laneUpTo P count x k ++ if k % 16 = x then laneEntry P count k else [] := by
  unfold laneUpTo
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  by_cases e : k % 16 = x <;> simp [e]
theorem laneUpTo_length (x k : ℕ) : (laneUpTo P count x k).length ≤ k * count := by
  induction k with
  | zero => simp [laneUpTo]
  | succ k ih =>
    rw [laneUpTo_succ, List.length_append, Nat.succ_mul]
    split <;> simp [laneEntry] <;> omega
theorem laneUpTo_block {x : ℕ} (m r : ℕ) (hr : r ≤ 16) :
    laneUpTo P count x (16 * m + r) = laneUpTo P count x (16 * m) ++ if x < r then laneEntry P count (x + 16 * m) else [] := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, laneUpTo_succ, ih (by omega), List.append_assoc]
    congr 1
    by_cases a : x < r
    · rw [if_pos a, if_neg (by omega), if_pos (by omega), List.append_nil]
    · by_cases b : x = r
      · rw [if_neg a, if_pos (by omega), if_pos (by omega), List.nil_append, b, Nat.add_comm]
      · rw [if_neg a, if_neg (by omega), if_neg (by omega)]; rfl
theorem laneUpTo_all {x : ℕ} (hx : x < 16) (m : ℕ) :
    laneUpTo P count x (16 * m) = (List.range m).flatMap fun k => laneEntry P count (x + 16 * k) := by
  induction m with
  | zero => simp [laneUpTo]
  | succ m ih => rw [Nat.mul_succ, laneUpTo_block m 16 le_rfl, ih, if_pos hx, List.range_succ, List.flatMap_append]; simp
theorem laneOf_val (x : ℕ) :
    (laneOf P count x).map (·.val) = (List.range (4 * P.words.val)).flatMap fun k => laneEntry P count (x + 16 * k) := by
  simp only [laneOf, List.map_flatMap, List.map_map, laneEntry]; rfl
theorem laneOf_length (x : ℕ) : (laneOf P count x).length = 4 * (count * P.words.val) := by
  simp only [laneOf, List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- The slots of one coordinate join its lane. -/
theorem lane_push_spec (h : Shaped P count words) (slots c : Usize) (es : slots.val = count) (hc : c.val < 64 * words)
    (lanes : Slice (alloc.vec.Vec U8)) (hl : lanes.val.length = 16)
    (room : (lanes.val[c.val % 16]!).val.length + count < Usize.max) :
    engine.add_lanes_loop0_loop0 ⟨0#usize, slots⟩ P.words P.data lanes c ⦃ r => r.val.length = 16 ∧ ∀ x : ℕ,
      nats (r.val[x]!).val = nats (lanes.val[x]!).val ++ if c.val % 16 = x then laneEntry P count c.val else [] ⦄ := by
  unfold engine.add_lanes_loop0_loop0
  refine index_loop _ (fun k (r : Slice (alloc.vec.Vec U8)) => r.val.length = 16 ∧ ∀ x : ℕ,
    nats (r.val[x]!).val = nats (lanes.val[x]!).val ++ if c.val % 16 = x then laneEntry P k c.val else []) _ _ _ lanes
    (by simp) ⟨hl, fun x => by simp [laneEntry]⟩ ?_ ?_
  · rintro s it it' r hs e ⟨lr, hr⟩
    have hs' : s.val < count := es ▸ hs
    have lv := lanes_val
    simp only [engine.add_lanes_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    rw [lv] at e1
    have li : i1.val < r.val.length := by omega
    step with Slice.index_mut_usize_spec r i1 li as ⟨v1, back, ev, eb⟩
    have ev' : v1 = r.val[c.val % 16]! := by rw [ev, ← e1, getElem!_pos]
    have len : v1.val.length = (lanes.val[c.val % 16]!).val.length + s.val := by
      have := congrArg List.length (hr (c.val % 16))
      simpa [nats, laneEntry, ← ev'] using this
    step as ⟨i2, e2⟩
    step with planes_get_spec h s i2 hs' (by omega) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with alloc.vec.Vec.push_spec v1 _ (by omega) as ⟨v2, e6⟩
    refine ⟨_, rfl, by simp [eb, lr], fun x => ?_⟩
    have bitv : (UScalar.cast .U8 (i5 &&& 1#u64)).val = (bitAt P s.val c.val).val := by
      rw [UScalar.cast_val_eq, UScalar.val_and, e5, e3, e4, bitAt_wd, ← e2, bit, ZMod.val_natCast, Nat.shiftRight_eq_div_pow]
      show (_ &&& 1) % 2 ^ 8 = _
      rw [Nat.and_one_is_mod]; omega
    rw [eb, Slice.set_val_eq, set_at _ _ _ _ li, e1]
    by_cases o : c.val % 16 = x
    · subst o
      have := hr (c.val % 16)
      rw [if_pos rfl] at this ⊢
      rw [if_pos rfl, e6, nats, List.map_append, ← nats, ev', this, List.append_assoc]
      simp [laneEntry, List.range_succ, bitv]
    · rw [if_neg (Ne.symm o), hr x, if_neg o, if_neg o]
  · rintro it it' r e ⟨lr, hr⟩
    simp only [engine.add_lanes_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, es ▸ hr⟩
theorem add_lanes_spec (h : Shaped P count words) (h0 : 0 < words) (hw : words < 2 ^ 20) (lanes : Slice (alloc.vec.Vec U8))
    (hl : lanes.val.length = 16) (room : ∀ x < 16, (lanes.val[x]!).val.length + 64 * (count * words) < Usize.max) :
    engine.add_lanes P lanes ⦃ r => r.val.length = 16 ∧ ∀ x < 16,
      nats (r.val[x]!).val = nats (lanes.val[x]!).val ++ (laneOf P count x).map (·.val) ⦄ := by
  have big := usize_big
  have ew := h.1
  unfold engine.add_lanes adder.Planes.count
  step as ⟨slots, es⟩
  have es' : slots.val = count := by rw [es, vec_len_val, h.2, ew, Nat.mul_div_cancel _ h0]
  step as ⟨n, en⟩
  unfold engine.add_lanes_loop0
  refine index_loop _ (fun k (r : Slice (alloc.vec.Vec U8)) => r.val.length = 16 ∧ ∀ x : ℕ,
    nats (r.val[x]!).val = nats (lanes.val[x]!).val ++ laneUpTo P count x k) _ _ _ lanes
    (by simp) ⟨hl, fun x => by simp [laneUpTo]⟩ ?_ ?_
  · rintro c it it' r hc e ⟨lr, hr⟩
    have hc' : c.val < 64 * words := by omega
    simp only [engine.add_lanes_loop0.body, e, bind_tc_ok]
    have len := congrArg List.length (hr (c.val % 16))
    simp only [nats, List.length_map, List.length_append] at len
    have l1 := laneUpTo_length (P := P) (count := count) (c.val % 16) c.val
    have l2 : (c.val + 1) * count ≤ 64 * (count * words) := by
      rw [show 64 * (count * words) = 64 * words * count by ring]; exact Nat.mul_le_mul_right _ hc'
    have l3 := room (c.val % 16) (Nat.mod_lt _ (by omega))
    step with lane_push_spec h slots c es' hc' r lr (by rw [Nat.succ_mul] at l2; omega) as ⟨r', lr', hr'⟩
    exact ⟨_, rfl, lr', fun x => by rw [hr' x, hr x, laneUpTo_succ, List.append_assoc]⟩
  · rintro it it' r e ⟨lr, hr⟩
    simp only [engine.add_lanes_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lr, fun x hx => ?_⟩
    rw [hr x, laneOf_val, ← laneUpTo_all hx, en]
    congr 2; omega

/-- The lanes, one after the other. -/
theorem table_loop_spec (lanes : alloc.vec.Vec (alloc.vec.Vec U8)) (hl : lanes.val.length = 16) (M : ℕ)
    (hM : ∀ x < 16, (lanes.val[x]!).val.length ≤ M) (room : 16 * M ≤ Usize.max) :
    engine.table_loop1 ⟨0#usize, params.LANES⟩ lanes (alloc.vec.Vec.new U8) ⦃ out =>
      nats out.val = (List.range 16).flatMap fun x => nats (lanes.val[x]!).val ⦄ := by
  have lv := lanes_val
  unfold engine.table_loop1
  refine index_loop _ (fun k (out : alloc.vec.Vec U8) => out.val.length ≤ k * M ∧
    nats out.val = (List.range k).flatMap fun x => nats (lanes.val[x]!).val) _ _ _ _ (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro x it it' out hx e ⟨lo, ho⟩
    have hx' : x.val < 16 := lv ▸ hx
    simp only [engine.table_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_read lanes x (by omega) as ⟨v, ev⟩
    have lv' := hM x.val hx'
    rw [← ev] at lv'
    have l2 : (x.val + 1) * M ≤ 16 * M := Nat.mul_le_mul_right _ hx'
    rw [Nat.succ_mul] at l2
    step with extend_spec out (alloc.vec.Vec.deref v) (by rw [Rust.deref_val]; omega) as ⟨out', eo⟩
    have eo' : out'.val = out.val ++ v.val := Rust.deref_val v ▸ eo
    refine ⟨_, rfl, by rw [eo', List.length_append, Nat.succ_mul]; omega, ?_⟩
    rw [eo', List.range_succ, List.flatMap_append, ← ho, ev]; simp [nats]
  · rintro it it' out e ⟨_, ho⟩
    simp only [engine.table_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lv ▸ ho⟩

theorem lane_size_spec (p : Option Planes) (n : ℕ) (h : ∀ q ∈ p, q.data.val.length ≤ n) (hn : n < 2 ^ 24) :
    engine.lane_size p ⦃ r => r.val ≤ 4 * n ⦄ := by
  have big := usize_big
  have lv := lanes_val
  cases p with
  | none => simp [engine.lane_size]
  | some q =>
    have := h q rfl
    simp only [engine.lane_size]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [e2, e1, lv, vec_len_val]; omega
/-- Sixteen empty lanes. -/
theorem empty_lanes_spec (size : Usize) :
    engine.table_loop0 ⟨0#usize, params.LANES⟩ size (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) params.LANES) ⦃ lanes =>
      lanes.val = List.replicate 16 (alloc.vec.Vec.new U8) ⦄ := by
  have big := usize_big
  have lv := lanes_val
  unfold engine.table_loop0
  refine index_loop _ (fun k (l : alloc.vec.Vec (alloc.vec.Vec U8)) => l.val = List.replicate k (alloc.vec.Vec.new U8)) _ _ _ _
    (by simp) rfl ?_ ?_
  · rintro x it it' l hx e hl
    simp only [engine.table_loop0.body, e, bind_tc_ok]
    step with alloc.vec.Vec.push_spec l _ (by rw [hl, List.length_replicate]; omega) as ⟨l', e'⟩
    exact ⟨_, rfl, by rw [e', hl, List.replicate_succ']; rfl⟩
  · rintro it it' l e hl
    simp only [engine.table_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lv ▸ hl⟩
theorem table_spec (nonce : Option Planes) (commit : Planes) (cn cc wn wc : ℕ) (hn : wn < 2 ^ 20) (hc : wc < 2 ^ 20)
    (h0 : 0 < wc) (cap : cn * wn + cc * wc < 2 ^ 24) (sn : ∀ p ∈ nonce, 0 < wn ∧ Shaped p cn wn) (sc : Shaped commit cc wc) :
    engine.table nonce commit ⦃ out => nats out.val.val = (tableOf (nonce.map (·, cn)) (commit, cc)).map (·.val) ⦄ := by
  have big := usize_big
  have lv := lanes_val
  unfold engine.table
  step with lane_size_spec nonce (cn * wn) (fun q hq => (sn q hq).2.2.le) (by omega) as ⟨i, ei⟩
  step with lane_size_spec (some commit) (cc * wc) (fun q hq => by cases hq; exact sc.2.le) (by omega) as ⟨i1, ei1⟩
  step as ⟨size, es⟩
  step with empty_lanes_spec size as ⟨lanes, el⟩
  have ll : lanes.val.length = 16 := by rw [el, List.length_replicate]
  have l0 (x : ℕ) (hx : x < 16) : (lanes.val[x]!).val = [] := by
    rw [el, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
  have rest (l₁ : alloc.vec.Vec (alloc.vec.Vec U8)) (h₁ : l₁.val.length = 16) (h₂ : ∀ x < 16,
      nats (l₁.val[x]!).val = ((nonce.map (·, cn)).elim [] fun n => laneOf n.1 n.2 x).map (·.val))
      (h₃ : ∀ x < 16, (l₁.val[x]!).val.length ≤ 4 * (cn * wn)) :
      (do
        let s1 ← engine.add_lanes commit l₁.slice
        let i2 ← params.LANES * size
        let out1 ← engine.table_loop1 ⟨0#usize, params.LANES⟩ ⟨s1⟩ (alloc.vec.Vec.with_capacity U8 i2)
        let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (⟨s1⟩ : alloc.vec.Vec (alloc.vec.Vec U8))
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1) ⦃ out =>
        nats out.val.val = (tableOf (nonce.map (·, cn)) (commit, cc)).map (·.val) ⦄ := by
    step with add_lanes_spec sc h0 hc l₁.slice h₁ (fun x hx => by have := h₃ x hx; show (l₁.val[x]!).val.length + _ < _; omega)
      as ⟨s1, ls, hs⟩
    step as ⟨i2, _⟩
    refine spec_bind (table_loop_spec ⟨s1⟩ ls (4 * (cn * wn + cc * wc)) (fun x hx => ?_) (by omega)) fun out ho => ?_
    · have := congrArg List.length (hs x hx)
      simp only [nats, List.length_map, List.length_append, laneOf_length, sc.1] at this
      have := h₃ x hx
      show (s1.val[x]!).val.length ≤ _
      have e : (l₁.slice.val[x]!).val.length = (l₁.val[x]!).val.length := rfl
      omega
    · step
      rw [wiped_new]
      refine (spec_ok _).2 ?_
      show nats out.val = _
      rw [ho, tableOf, List.map_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      have hx' := List.mem_range.1 hx
      rw [List.map_append, ← h₂ x hx']
      exact hs x hx'
  cases nonce with
  | none =>
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    exact rest lanes ll (fun x hx => by rw [l0 x hx]; rfl) fun x hx => by rw [l0 x hx]; simp
  | some p =>
    obtain ⟨w0, sp⟩ := sn p rfl
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, bind_assoc]
    step with add_lanes_spec sp w0 hn lanes.slice ll (fun x hx => by
      show (lanes.val[x]!).val.length + _ < _; rw [l0 x hx]; simp only [List.length_nil]; omega) as ⟨s1, ls, hs⟩
    have hs' (x : ℕ) (hx : x < 16) : nats (s1.val[x]!).val = (laneOf p cn x).map (·.val) := by
      rw [hs x hx, show (lanes.slice.val[x]!).val = [] from l0 x hx]; rfl
    refine rest ⟨s1⟩ ls hs' fun x hx => ?_
    have := congrArg List.length (hs' x hx)
    simp only [nats, List.length_map, laneOf_length, sp.1] at this
    exact this.le

theorem tables_spec (nonce : Option nunatak.adder.Part) (commit : nunatak.adder.Part) (fn ln fc lc wn wc : ℕ)
    (hn : wn < 2 ^ 20) (hc : wc < 2 ^ 20) (h0 : 0 < wc) (c₁ : fn * wn + fc * wc < 2 ^ 24) (c₂ : ln * wn + lc * wc < 2 ^ 24)
    (sn : ∀ p ∈ nonce, 0 < wn ∧ Shaped p.factors fn wn ∧ Shaped p.linear ln wn) (sf : Shaped commit.factors fc wc)
    (sl : Shaped commit.linear lc wc) : engine.tables nonce commit ⦃ t =>
      nats t.1.val.val = (tableOf (nonce.map (·.factors, fn)) (commit.factors, fc)).map (·.val) ∧
      nats t.2.val.val = (tableOf (nonce.map (·.linear, ln)) (commit.linear, lc)).map (·.val) ⦄ := by
  unfold engine.tables
  cases nonce with
  | none =>
    dsimp only
    step with table_spec none commit.factors fn fc wn wc hn hc h0 c₁ (by simp) sf as ⟨v, ev⟩
    step with table_spec none commit.linear ln lc wn wc hn hc h0 c₂ (by simp) sl as ⟨v1, ev1⟩
    exact ⟨ev, ev1⟩
  | some p =>
    obtain ⟨w0, s1, s2⟩ := sn p rfl
    dsimp only
    step with table_spec (some p.factors) commit.factors fn fc wn wc hn hc h0 c₁ (by simpa using ⟨w0, s1⟩) sf as ⟨v, ev⟩
    step with table_spec (some p.linear) commit.linear ln lc wn wc hn hc h0 c₂ (by simpa using ⟨w0, s2⟩) sl as ⟨v1, ev1⟩
    exact ⟨ev, ev1⟩

/-! ## The products of a lane -/

/-- A loop that appends the list u once a turn. -/
theorem repeat_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (u v : alloc.vec.Vec U32) (n : Usize) (room : v.val.length + n.val * u.val.length ≤ Usize.max)
    (hs : ∀ i it it' x, nextOf it = ok (some i, it') → body (it, x) = (do
      let y ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 x (alloc.vec.Vec.deref u); ok (cont (it', y))))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val = v.val ++ (List.replicate n.val u.val).flatten ⦄ := by
  refine index_loop body (fun k (x : alloc.vec.Vec U32) => x.val = v.val ++ (List.replicate k u.val).flatten) _ _ _ v
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    rw [hs i it it' x e]
    have l : x.val.length = v.val.length + i.val * u.val.length := by simp [hx]
    have l2 : (i.val + 1) * u.val.length ≤ n.val * u.val.length := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at l2
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) x (alloc.vec.Vec.deref u)
      (by rw [Rust.deref_val]; omega) as ⟨y, ey⟩
    have ey' : y.val = x.val ++ u.val := Rust.deref_val u ▸ ey
    exact ⟨_, rfl, by rw [ey', hx, List.replicate_succ', List.flatten_append]; simp⟩
  · intro it it' x e hx
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem lane_loop0_spec (u v : alloc.vec.Vec U32) (n : Usize) (room : v.val.length + n.val * u.val.length ≤ Usize.max) :
    engine.lane_shape_loop0 ⟨0#usize, n⟩ v u ⦃ r => r.val = v.val ++ (List.replicate n.val u.val).flatten ⦄ := by
  unfold engine.lane_shape_loop0
  refine repeat_loop _ u v n room (fun _ _ _ _ e => ?_) fun _ _ _ e => ?_ <;>
    simp only [engine.lane_shape_loop0.body, e, bind_tc_ok] <;> rfl
theorem lane_loop1_spec (u v : alloc.vec.Vec U32) (n : Usize) (room : v.val.length + n.val * u.val.length ≤ Usize.max) :
    engine.lane_shape_loop1 ⟨0#usize, n⟩ v u ⦃ r => r.val = v.val ++ (List.replicate n.val u.val).flatten ⦄ := by
  unfold engine.lane_shape_loop1
  refine repeat_loop _ u v n room (fun _ _ _ _ e => ?_) fun _ _ _ e => ?_ <;>
    simp only [engine.lane_shape_loop1.body, e, bind_tc_ok] <;> rfl
theorem products_short (side : Side) (proof : adder.Proof) : (products side proof).length ≤ 40 := by
  have := shape_bounds side
  rw [products_length]; split
  · unfold dealtCount; omega
  · omega
theorem lane_shape_spec (proof : adder.Proof) (fresh attempts : Usize) (hf : fresh.val ≤ 64) (ha : attempts.val ≤ 64) :
    engine.lane_shape proof fresh attempts ⦃ sh => nats sh.products.val = laneProducts proof fresh.val attempts.val ⦄ := by
  have big := usize_big
  have lv := lanes_val
  have n1 : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
  have n2 : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
  unfold engine.lane_shape
  step with shape_spec as ⟨u, eu⟩
  step with shape_spec as ⟨w, ew⟩
  have lu : u.val.length ≤ 40 := by have := products_short .Nonce proof; rw [← eu] at this; simpa [nats] using this
  have lw : w.val.length ≤ 40 := by have := products_short .Commit proof; rw [← ew] at this; simpa [nats] using this
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  have e1 : i1.val = 80 * fresh.val := by rw [ei1, ei, n1, lv]; omega
  have b1 : i1.val * u.val.length ≤ 5120 * 40 := Nat.mul_le_mul (by omega) lu
  step with lane_loop0_spec u (alloc.vec.Vec.new U32) i1 (by simp; omega) as ⟨p, ep⟩
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  have e3 : i3.val = 96 * attempts.val := by rw [ei3, ei2, n2, lv]; omega
  have b3 : i3.val * w.val.length ≤ 6144 * 40 := Nat.mul_le_mul (by omega) lw
  have lp : p.val.length = i1.val * u.val.length := by simp [ep]
  step with lane_loop1_spec w p i3 (by omega) as ⟨q, eq⟩
  rw [eq, ep, laneProducts, ← eu, ← ew, e1, e3]
  simp [nats, List.map_flatten]

end Refine.Nunatak

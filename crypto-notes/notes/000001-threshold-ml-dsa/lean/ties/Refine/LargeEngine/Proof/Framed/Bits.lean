import Refine.LargeEngine.Proof.Framed.Nodes
/-! # The extra columns modulo 2 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {F : Frame} {x : supply.Frame} {logs : supply.Logs}

theorem last_bits_spec [Fact Words64] (h : IsLogs logs) {t : Terms} (v : Valid t) {j : ℕ} (hj : j < t.n.val) {p : U8}
    (hp : IsByte p (pointAt t .Bit j)) : supply.Frame.last_bits x t logs p ⦃ r => AreElems .Bit r.val (weightsOf t .Bit j) ⦄ := by
  have := n_le v
  have := slot_lt v
  have := v.slots.2.1
  have len : (pointsOf t .Bit).length = t.n.val := by simp [pointsOf]
  have at' {i : ℕ} (hi : i < t.n.val) : (pointsOf t .Bit).getD i 0 = pointAt t .Bit i := getD_map_range _ hi 0
  unfold supply.Frame.last_bits
  refine spec_bind (Pₘ := fun r => List.Forall₂ IsByte r.val (pointsOf t .Bit)) ?_ fun all ha => ?_
  · unfold supply.Frame.last_bits_loop0
    refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.Frame.last_bits_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exacts [spec_bind (Terms.point_spec _ t c (number_lt v hc)) fun a ha => spec_bind (byte_spec ha) fun b hb => pushed hx hb, (spec_ok _).2 rfl]
  have ha' : List.Forall₂ IsByte all.deref.val (pointsOf t .Bit) := by simpa using ha
  unfold supply.Frame.last_bits_loop1
  rw [weightsOf, slotsAt, List.map_map]
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun s it it' x hs nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.Frame.last_bits_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
  swap; · exact (spec_ok _).2 rfl
  have es : IsByte (UScalar.cast .U8 s) (slotAt .Bit s.val) := by rw [IsByte, cast_byte s (by omega)]; rfl
  obtain ⟨g, eg, g1, g2⟩ := log_at h (p ^^^ UScalar.cast .U8 s)
  have u := unit_slot_point .Bit v (s := s.val) (by omega) hj
  rw [byt_xor, hp, es, CharTwo.sub_eq_add, add_comm, ← CharTwo.sub_eq_add, if_neg u.ne_zero, ← at' hj] at g2
  refine spec_bind (logs_product h ha' (by omega) es) fun a ⟨a1, a2⟩ => ?_
  step as ⟨i2, e2⟩
  simp only [eg, bind_tc_ok]
  step as ⟨i7, e7⟩
  refine spec_bind (logs_product h ha' (by omega) (at' hj ▸ hp)) fun b ⟨b1, b2⟩ => ?_
  step as ⟨l, el⟩
  refine spec_bind (exp_at h l) fun k ⟨w, ew, hw⟩ => ?_
  rw [weight_log (len ▸ hj) (fun i hi => by rw [at' (len ▸ hi)]; exact unit_slot_point .Bit v (by omega) (len ▸ hi))
    (fun i hi ne => by rw [at' hj, at' (len ▸ hi)]; exact unit_points .Bit v hj (len ▸ hi) ne.symm) a2 g2 b2 (by omega)] at hw
  simp only [ew, bind_tc_ok]
  refine spec_bind (points.digits_spec _ (by simpa using lt_byte w)) fun d hd => pushed hx ?_
  have := hd .Bit bit_ne
  rwa [U8.cast_Usize_val_eq, show digits _ _ = _ from hw] at this

/-- One column is taken or left. -/
def stepOf (whole : Bool) (d : ℕ) (row : ℕ × ℕ → ℕ → ℤ) (T : List (ℕ × ℕ)) (y : ℕ × ℕ) : List (ℕ × ℕ) :=
  if whole then if T.length < d then T ++ [y] else T else turnOf 2 d row T y
def Picked (whole : Bool) (d W : ℕ) (row : ℕ × ℕ → ℕ → ℤ) (v : List (Usize × Usize)) (base : List (Usize × alloc.vec.Vec U64))
    (T : List (ℕ × ℕ)) : Prop := v.map pairOf = T ∧ (whole = false → Spans d W row base T)
theorem stepOf_full {whole d row T} (h : ¬ T.length < d) (y) : stepOf whole d row T y = T := by
  rw [stepOf, if_neg h, turnOf_full h y, ite_self]
theorem eight_spec [Fact Words64] {whole : Bool} {W row T} (v base) (i d : Usize) (rows : alloc.vec.Vec (alloc.vec.Vec U64))
    (h : Picked whole d.val W row v.val base.val T) (hd : d.val ≤ 2048) (hW : W < 2 ^ 32) (l : rows.val.length = 8)
    (hr : whole = false → T.length < d.val → ∀ c < 8, Row d.val W rows.val[c]!.val ∧ ∀ u < d.val, see .Bit rows.val[c]!.val u = row (i.val, c) u) :
    supply.Frame.pick_bits_loop2_loop0 ⟨0#usize, 8#usize⟩ v base whole i d rows ⦃ v' base' whole' => whole' = whole ∧
      Picked whole d.val W row v'.val base'.val (((List.range 8).map (i.val, ·)).foldl (stepOf whole d.val row) T) ⦄ := by
  have big := @usize_big
  unfold supply.Frame.pick_bits_loop2_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec (Usize × alloc.vec.Vec U64) × Bool ×
      alloc.vec.Vec (alloc.vec.Vec U64)) => s.2.2.1 = whole ∧ T.length ≤ s.1.val.length ∧ s.2.2.2.val.length = 8 ∧
    (∀ c, k ≤ c → s.2.2.2.val[c]! = rows.val[c]!) ∧
    Picked whole d.val W row s.1.val s.2.1.val (((List.range k).map (i.val, ·)).foldl (stepOf whole d.val row) T)) _ _ _ _ (by simp)
    ⟨rfl, by simp [← h.1], l, fun _ _ => rfl, h⟩ ?_ ?_
  · rintro c it it' ⟨v, base, w, r⟩ hc nx ⟨rfl, p1, p2, p3, p4⟩
    have hc : c.val < 8 := hc
    dsimp only at p1 p2 p3 p4
    rw [List.range_succ, List.map_append, List.foldl_append]
    generalize ((List.range c.val).map (i.val, ·)).foldl (stepOf w d.val row) T = S at p4
    have ls : S.length = v.val.length := by simp [← p4.1]
    have keep (z) (k : ℕ) (hk : c.val + 1 ≤ k) : (r.set c z).val[k]! = rows.val[k]! := by
      rw [alloc.vec.Vec.set_val_eq, set_other _ (by omega), p3 k (by omega)]
    simp only [supply.Frame.pick_bits_loop2_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vmut r c (by omega), core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, p3 c.val le_rfl]
    split
    · rename_i lt
      have lt : v.val.length < d.val := by simpa using lt
      cases w
      · obtain ⟨r1, r2⟩ := hr rfl (by omega) c.val hc
        simp only [Bool.false_eq_true, if_false]
        refine spec_bind (independent_turn base _ (i.val, c.val) (p4.2 rfl) r1 r2 (by omega) (by omega) hW) ?_
        rintro ⟨b, base'⟩ ⟨e, sp⟩
        cases b
        · exact (spec_ok _).2 ⟨_, rfl, rfl, p1, by simpa using p2, keep _, p4.1.trans e.symm, fun _ => sp⟩
        · exact spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, rfl, by simp [ev]; omega,
            by simpa using p2, keep _, by rw [ev, List.map_append, p4.1]; exact e.symm, fun _ => sp⟩
      · exact spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, rfl, by simp [ev]; omega,
          by simpa using p2, keep _, by rw [ev, List.map_append, p4.1, stepOf, if_pos rfl, if_pos (by omega)]; rfl, nofun⟩
    · rename_i lt
      rw [stepOf_full (by simpa [ls] using lt)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, p1, by simpa using p2, keep _, p4⟩
  · rintro it it' ⟨v, base, w, r⟩ nx ⟨rfl, -, -, -, p4⟩
    simp only [supply.Frame.pick_bits_loop2_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, p4⟩
theorem others_spec [Fact Words64] (h : IsLogs logs) (v : Valid F.t) (tame : Tame F.t .Bit F.κ) {rest : alloc.vec.Vec Element}
    (hr : AreElems .Bit rest.val (restOf F .Bit)) {nodes : alloc.vec.Vec U8} (hN : List.Forall₂ IsByte nodes.val (F.nodes .Bit))
    {us : alloc.vec.Vec (alloc.vec.Vec (Usize × Element))} (hu : AreUnknowns .Bit us.val (F.unknown .Bit)) {below : alloc.vec.Vec Usize}
    (hb : Under (F.nodes .Bit) (slotsOf F.t F.κ) below.val) (whole : Bool) {e : alloc.vec.Vec (Usize × Usize)} (he : e.val = []) :
    supply.Frame.pick_bits_loop2 ⟨0#usize, rest.len⟩ F.κ e logs rest nodes us (alloc.vec.Vec.new _) below whole ⦃ r =>
      r.val.map pairOf = (F.columns .Bit).foldl (stepOf whole (F.unknown .Bit).length (F.row .Bit)) [] ⦄ := by
  have big := @usize_big
  have := sizes v
  have lr : rest.val.length = F.others := (elems_length hr).trans rest_length
  have lu : us.len.val = (F.unknown .Bit).length := by simpa using hu.length_eq
  have cap : (F.unknown .Bit).length ≤ 2048 := unknowns_le v tame _
  unfold supply.Frame.pick_bits_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec (Usize × alloc.vec.Vec U64) × Bool) => s.2.2 = whole ∧
    Picked whole us.len.val ((us.len.val + 63) / 64) (F.row .Bit) s.1.val s.2.1.val
      (((List.range k).flatMap fun r => (List.range 8).map (r, ·)).foldl (stepOf whole us.len.val (F.row .Bit)) [])) _ _ _ _ (by simp)
    ⟨rfl, by simp [he], fun _ => spans_nil _⟩ ?_ ?_
  · rintro i it it' ⟨e, base, w⟩ hi nx ⟨rfl, p⟩
    have hi : i.val < F.others := by simpa [lr] using hi
    dsimp only at p
    rw [List.range_succ (n := i.val), List.flatMap_append, List.foldl_append, List.flatMap_singleton]
    generalize ((List.range i.val).flatMap fun r => (List.range 8).map (r, ·)).foldl (stepOf w us.len.val (F.row .Bit)) [] = T at p
    have lt : T.length = e.len.val := by simp [← p.1]
    simp only [supply.Frame.pick_bits_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget rest i (by omega), kind_eq]
    refine spec_bind (byte_spec (rest_at hi ▸ elems_at hr (rest_length.symm ▸ hi))) fun a ha => ?_
    refine spec_bind (Pₘ := fun c : Bool => c = decide (F.Cover i.val)) ?_ ?_
    · by_cases g : F.κ = .Gate
      · rw [decide_eq_true g, if_pos rfl]
        step as ⟨i1, e1⟩
        simp [Frame.Cover, g, eq_val, e1, lr]
      · simp [Frame.Cover, g]
    rintro _ rfl
    refine spec_bind (Pₘ := fun c : Bool × Usize => c.1 = w ∧ c.2.val ≤ us.len.val ∧ (w = false → T.length < us.len.val → c.2 = us.len)) ?_ ?_
    · split
      · cases w <;> simp
      · rename_i c
        exact (spec_ok _).2 ⟨rfl, by simp, fun _ c' => absurd ((UScalar.lt_equiv ..).2 (lt ▸ c')) c⟩
    rintro ⟨_, count⟩ ⟨rfl, c1, c2⟩
    refine spec_bind (rows_spec h (spread_nodes v hi) (by simpa using hN) (by simpa using hb) (U := F.unknown .Bit) (by simpa using hu)
      (unknowns_slot tame _) ha _ (fun c => ?_) count (lu ▸ c1)) fun rows ⟨r1, r2⟩ => ?_
    · have := (of_decide_eq_true c).1
      simp [Frame.unknown, this, unknowns, coords]
    refine spec_bind (eight_spec e base i us.len rows p (by omega) (by omega) r1 fun w lt c hc => ?_) ?_
    · obtain rfl : count = us.len := c2 w lt
      refine ⟨lu ▸ (r2 c hc).1, fun u hu => ((r2 c hc).2 u hu).trans ?_⟩
      rw [row_eq (show c < coords .Bit from hc)]
      by_cases g : F.Cover i.val
      · rw [decide_eq_true g, if_pos rfl, if_pos g, coord_power (show u < coords .Bit by
          simpa [lu, Frame.unknown, g.1, unknowns] using hu)]
        simp [eq_comm]
      · rw [decide_eq_false g, if_neg g]; rfl
    · rintro ⟨e', base', _⟩ ⟨rfl, p⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, p⟩
  · rintro it it' ⟨e, base, w⟩ nx ⟨rfl, p⟩
    simp only [supply.Frame.pick_bits_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p.1.trans ?_⟩
    rw [lu, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lr]; rfl

/-- The kinds whose first columns are taken with no test. -/
def wholeKind (κ : Kind) : Bool := decide (κ = .Wire .Whole ∨ κ = .Wire .OneWhole)
theorem pick_bits_spec [Fact Words64] (hx : Head x F) (v : Valid F.t) (hs : F.start < F.t.n.val) (tame : Tame F.t .Bit F.κ) (he : x.extra.val = []) :
    supply.Frame.pick_bits x F.t ⦃ r => Head r F ∧ r.left = x.left ∧
      r.extra.val.map pairOf = (F.columns .Bit).foldl (stepOf (wholeKind F.κ) (F.unknown .Bit).length (F.row .Bit)) [] ⦄ := by
  have := sizes v
  obtain ⟨s, es, e⟩ := slots_ok F.κ F.t
  unfold supply.Frame.pick_bits
  refine spec_bind logs_new fun logs h => spec_bind (nodes_spec hx v hs) ?_
  rintro ⟨long, rest⟩ ⟨hl, hr⟩
  have lr : rest.val.length = F.others := (elems_length hr).trans rest_length
  have ll := (elems_length hl).trans Informs.nodes_length
  simp only [Std.uncurry_apply_pair, hx.1, kind_eq, bind_tc_ok, es]
  refine spec_bind (Pₘ := fun r => AreElems .Bit r.val (F.last .Bit)) ?_ fun last hla => ?_
  · unfold Frame.last
    by_cases g : F.κ = .Gate
    · rw [decide_eq_true g, if_pos rfl, if_pos g]
      step as ⟨i1, e1⟩
      have e1 : i1.val = F.others - 1 := by simpa [lr] using e1
      simp only [vget' rest i1 (by omega), bind_tc_ok]
      refine spec_bind (byte_spec (elems_at hr (by rw [rest_length]; omega))) fun p hp => last_bits_spec h v (holder_lt v _) ?_
      rwa [rest_at (by omega), show F.free + i1.val = F.t.n.val - 1 by omega] at hp
    · rw [decide_eq_false g, if_neg g]; exact (spec_ok _).2 .nil
  refine spec_bind (unknowns_spec v tame _ (F.last .Bit) fun g => ⟨by simpa using hla, by simp [Frame.last, g, weightsOf, slotsAt]⟩) fun us hu => ?_
  refine spec_bind (Pₘ := fun r => List.Forall₂ IsByte r.val (F.nodes .Bit)) ?_ fun nodes hN => ?_
  · unfold supply.Frame.pick_bits_loop0
    refine spec_mono (map_loop IsByte (fun i => (F.nodes .Bit).getD i 0) _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_)
      fun it it' x nx => ?_) fun r h => ?_
    · simp only [supply.Frame.pick_bits_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget long c (by simpa using hc)]
      exact spec_bind (byte_spec (elems_at hl (by simpa [elems_length hl] using hc))) fun a ha => pushed hx ha
    · simp only [supply.Frame.pick_bits_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · convert h
      exact List.ext_getElem (by simp [elems_length hl]) fun i h1 h2 => by simp [h1]
  refine spec_bind (Pₘ := fun r => Under (F.nodes .Bit) (slotsOf F.t F.κ) r.val) ?_ fun below hb => ?_
  · unfold supply.Frame.pick_bits_loop1 Under
    rw [← e]
    refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.Frame.pick_bits_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    · refine spec_bind (logs_product h (by simpa using hN) (by rw [Informs.nodes_length]; omega) ?_) fun a ha => pushed hx ha
      rw [IsByte, cast_byte c (by omega), (spread_nodes v (r := 0) (by omega)).slot _ (by omega)]
    · exact (spec_ok _).2 rfl
  refine spec_bind (Pₘ := fun r => r = (F.κ, wholeKind F.κ)) ?_ ?_
  · rcases F.κ with k | k | k | _ <;> (try cases k) <;> simp [wholeKind]
  rintro _ rfl
  exact spec_bind (others_spec h v tame hr hN hu hb _ he) fun r hr => (spec_ok _).2 ⟨⟨rfl, hx.2⟩, rfl, hr⟩

end Refine.LargeEngine.Proof.Frames

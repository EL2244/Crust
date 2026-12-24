import Refine.GlazeLasting.Proof.Setup.Forms
import Refine.GlazeLasting.Proof.Setup.RowLinks
import Refine.MoulinUnaided.Proof.Program.Bits
import Refine.MoulinUnaided.Proof.Engine.OpenAdd
/-! # The openings of round 4 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open glaze_lasting (params.Form.LATE params.DEGREE error.Abort)
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Refine.MoulinUnaided.Prog.Pl
variable {a : Ask} {o : List Fp} {R : Prog.Run} {p : program.Program} {s : glaze_lasting.setup.shape.Shape}

/-- The entries before (u, v). -/
def upto (u v : ℕ) : List (ℕ × ℕ) := ((List.range u).flatMap fun u => (List.range' u (32 - u)).map (u, ·)) ++ (List.range' u (v - u)).map (u, ·)
theorem upto_succ {u v : ℕ} (h : u ≤ v) : upto u (v + 1) = upto u v ++ [(u, v)] := by
  rw [upto, upto, show v + 1 - u = v - u + 1 by omega, List.range'_concat, List.map_append, ← List.append_assoc, show u + 1 * (v - u) = v by omega]; rfl
theorem upto_row (u : ℕ) : upto u 32 = upto (u + 1) (u + 1) := by simp [upto, List.range_succ]
theorem upto_all : upto 32 32 = triangle := by simp [upto, triangle]
theorem upto_length (u v : ℕ) : (upto u v).length = Ring.place 32 u v := by
  rw [upto, List.length_append, List.length_map, List.length_range', Ring.place, List.length_flatMap]
  simp only [List.length_map, List.length_range']; rfl
theorem place_le : ∀ u < 32, ∀ v < 32, u ≤ v → Ring.place 32 u v < 528 := by decide +kernel
theorem place_end : Ring.place 32 32 32 = 528 := by decide +kernel
theorem mem_upto {u v : ℕ} {x : ℕ × ℕ} (h : x ∈ upto u v) : x.1 < u ∧ x.1 ≤ x.2 ∧ x.2 < 32 ∨ x.1 = u ∧ u ≤ x.2 ∧ x.2 < v := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hi; have := List.mem_range'_1.1 hj; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have := List.mem_range'_1.1 hj; omega
theorem mem_triangle {u v : ℕ} (h : u ≤ v) (hv : v < 32) : (u, v) ∈ triangle :=
  List.mem_flatMap.2 ⟨u, List.mem_range.2 (by omega), List.mem_map.2 ⟨v, List.mem_range'_1.2 ⟨h, by omega⟩, rfl⟩⟩
theorem blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (c : ℕ) : ∑ m ∈ range (256 * c), f m = ∑ j ∈ range c, ∑ i ∈ range 256, f (256 * j + i) := by
  induction c with
  | zero => simp
  | succ c ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ _ c]
theorem hat_val {u i : ℕ} (hu : u < 32) (hi : i < 256) : ∑ j ∈ range 8192, mat .Ntt (256 * u + i) j • val a (a.sk o j) = val a (a.hat o u i) := by
  rw [show 8192 = 256 * 32 by rfl, blocks, sum_eq_single u (fun j _ ne => sum_eq_zero fun t ht => ?_) (fun h => absurd (mem_range.2 hu) h), Ask.hat, map_sum]
  · refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [mat, if_pos (by omega), map_smul, show (256 * u + i) % 256 = i by omega, show (256 * u + t) % 256 = t by omega]
  · have := mem_range.1 ht
    rw [mat, if_neg (by omega), zero_smul]

/-- What entry x opens, and its square on the values V. -/
def entry (a : Ask) (o : List Fp) (x : ℕ × ℕ) : List Moulin.Engine.Form :=
  (List.range 256).map fun i => (if x.1 = x.2 then a.hat o x.1 i else a.hat o x.1 i + a.hat o x.2 i) - a.slot (cover x.1 x.2 i)
def squared (a : Ask) (V : ℕ → Fp) (x : ℕ × ℕ) (i : ℕ) : Val := let d := V (16384 + (8192 + 3 * 8203 + 256 * Ring.place 32 x.1 x.2 + i))
  d ^ 2 • cell (oneOf a) + (2 * d) • cell (cover x.1 x.2 i) + cell (a.product (cover x.1 x.2 i) (cover x.1 x.2 i))
/-- From p on, the entries l have opened, and q holds their squares. -/
structure Sofar (a : Ask) (o : List Fp) (R : Prog.Run) (p : program.Program) (l : List (ℕ × ℕ)) (p' : program.Program) (q : List program.Wires) : Prop where
  step : Prog.Step R p p' (2048 * l.length) ((l.flatMap (entry a o)).map (val a)) {s | s < source (16384 + 256 * l.length)}
  len : q.length = l.length
  each : ∀ x ∈ l, Prog.Has R p' q[Ring.place 32 x.1 x.2]! 256 (squared a R.vals x)

variable [glaze_lasting.Ext]
theorem source_spec (i : Usize) (h : i.val < 2 ^ 20) : s.source i ⦃ r => r.val = source i.val ⦄ := by
  unfold glaze_lasting.setup.shape.Shape.source
  exact spec_bind (mul_is (n := 16384 * 4) (by rw [squared_val, Pl.slots_val]) (by omega)) fun x hx => add_is (by rw [hx]; rfl) (by unfold source; omega)
theorem squares_spec (fit : a.Fits) (g : Good R p) (hL : LayoutIs p.layout a.ciphertexts a.pairs a.shown) (one : oneAt p = oneOf a)
    (count : p.count.val = 16384 + (8192 + 3 * 8203)) (used : ∀ s, Used p s → s < source 16384) (room : Room p (2 ^ 21)) {hat : program.Wires}
    (hh : Prog.Has R p hat 8192 fun i => ∑ j ∈ range 8192, mat .Ntt i j • val a (a.sk o j)) (rdy : Rdys p hat) {n k : Usize} (hn : n.val = 8192) (hk : k.val = 32) (f t N) :
    glaze_lasting.setup.program.open_loop2 ⟨0#usize, k⟩ f t N p n k hat (alloc.vec.Vec.new program.Wires) ⦃ y => Sofar a o R p triangle y.1 y.2.val ⦄ := by
  have dv : params.DEGREE.val = 256 := by simp [params.DEGREE]
  obtain ⟨c1, c2, c3, c4, c5⟩ := sizes fit
  unfold glaze_lasting.setup.program.open_loop2
  refine range_loop _ 32 (fun u (y : program.Program × alloc.vec.Vec program.Wires) => Sofar a o R p (upto u u) y.1 y.2.val) _ _ _ hk (by simp)
    ⟨(Prog.Step.refl g).weaken le_rfl (by simp), rfl, fun x hx => by simp [upto] at hx⟩ ?_ ?_
  swap
  · rintro it ⟨q, w⟩ e h
    simp only [glaze_lasting.setup.program.open_loop2.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, upto_all ▸ h⟩
  rintro u it it' ⟨q0, w0⟩ hu e h0
  simp only [glaze_lasting.setup.program.open_loop2.body, e, bind_tc_ok]
  unfold glaze_lasting.setup.program.open_loop2_loop0
  refine spec_bind (range_loop _ 32 (fun v (y : program.Program × alloc.vec.Vec program.Wires) => u.val ≤ v ∧ Sofar a o R p (upto u v) y.1 y.2.val)
    (fun y => Sofar a o R p (upto (u.val + 1) (u.val + 1)) y.1 y.2.val) _ _ hk hu.le ⟨le_rfl, h0⟩ ?_ ?_) fun y hy => spec.ret ⟨_, rfl, hy⟩
  swap
  · rintro it ⟨q, w⟩ e ⟨_, h⟩
    simp only [glaze_lasting.setup.program.open_loop2_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, upto_row _ ▸ h⟩
  rintro v it it' ⟨q, w⟩ hv e ⟨uv, ⟨st, len, each⟩⟩
  dsimp only at st len each
  have pl := place_le u hu v hv uv
  have ll := upto_length u v
  have sz := st.size; have gq := st.good; have lq := st.layout
  have cq : q.count.val = 16384 + (8192 + 3 * 8203 + 256 * Ring.place 32 u v) := by
    rw [st.count_eq g, count, List.length_map, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun x _ => by simp [entry]]
    simp [ll]; omega
  have hq := hh.mono st.toLater; have rq := rdy.mono hh.valid st.toLater
  have part {c : Usize} (hc : c.val < 32) {β : Type} {F : program.Wires → Result β} {Q : β → Prop}
      (hF : ∀ x, Prog.Has R q x 256 (fun i => val a (a.hat o c.val i)) → Rdys q x → F x ⦃ Q ⦄) :
      (do let i ← params.DEGREE * c; let j ← c + 1#usize; let m ← params.DEGREE * j; let x ← hat.slice i m; F x) ⦃ Q ⦄ := by
    refine spec_bind (mul_is (n := 256 * c.val) (by rw [dv]) (by omega)) fun i hi => spec_bind (add_is (n := c.val + 1) rfl (by omega)) fun j hj => ?_
    refine spec_bind (mul_is (n := 256 * c.val + 256) (by rw [dv, hj]; ring) (by omega)) fun m hm => ?_
    refine spec_bind (slice_spec gq.toFormed hq.valid (by omega) (by rw [hq.len]; omega)) fun x ⟨hx, _⟩ => ?_
    rw [show m.val - i.val = 256 by omega, hi] at hx
    exact hF x (hx.has fun i hi => (hq.den _ (by omega)).trans (hat_val hc hi)) fun i hi => by
      rw [hx.len] at hi; rw [hx.wire i hi]; exact rq _ (by rw [hq.len]; omega)
  simp only [glaze_lasting.setup.program.open_loop2_loop0.body, e, bind_tc_ok]
  refine part hu fun x hx rx => part hv fun y hy ry => ?_
  refine spec_bind (Pₘ := fun z => Quiet R q z.1 259 ∧ Prog.Has R z.1 z.2 256 (fun i => val a (if u.val = v.val then a.hat o u i else a.hat o u i + a.hat o v i)) ∧
    Rdys z.1 z.2) (ite_spec (fun c => spec.ret ⟨(Prog.Step.refl gq).weaken (by omega) le_rfl, hx.congr fun i _ => by rw [if_pos (by rw [c])], rx⟩) fun c => ?_) ?_
  · refine spec_bind (combine_spec gq hx hy fp_one fp_one (by unfold Room at *; omega)) ?_
    rintro ⟨z, q1⟩ ⟨h1, h2, h3⟩
    exact spec.ret ⟨h1, h2.congr fun i _ => by rw [if_neg fun d => c (UScalar.eq_of_val_eq d), map_add, one_smul, one_smul], h3 rx ry⟩
  rintro ⟨q1, z⟩ ⟨s1, hz, rz⟩
  dsimp only at s1 hz rz
  have z1 := s1.size; have l1 := s1.layout; have n1 := s1.count_eq gq
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (mul_is (n := 16384) (by simp [hn]) (by omega)) fun i hi => spec_bind (mul_is (n := 256 * Ring.place 32 u v) (by simp [dv, len, ll]) (by omega)) fun j hj => ?_
  refine spec_bind (add_is (n := 16384 + 256 * Ring.place 32 u v) (by omega) (by omega)) fun m hm => spec_bind (source_spec m (by omega)) fun c hc => ?_
  rw [hm, source] at hc
  have o1 : oneAt q1 = oneOf a := by rw [oneAt, l1, lq]; exact one
  refine spec_bind (slot_spec (by omega)) fun b hb => spec_bind (run_spec s1.good.toFormed (by
    have := (s1.good.toFormed.den_base (w := oneAt q1) le_rfl).2.2; omega)) fun r hr => ?_
  rw [dv] at hr
  have cv (i) : cover u v i = b.val + i := by unfold cover source; omega
  have jn (i) (hi : i < 256) := joins fit (x := b.val + i) (y := b.val + i) rfl (mem_square (by omega) (by omega))
  refine spec_bind (square_call s1.good (by rw [l1, lq]; exact hL) hz rz ⟨hr, fun i hi => by rw [l1, lq, hL.cts_eq]; omega, fun i hi c => ?_, fun i _ j _ e => by omega⟩
    (q := fun i => a.product (b.val + i) (b.val + i)) (fun i hi => ⟨_, (jn i hi).1, rfl⟩) (by unfold Room at *; omega)) ?_
  · rcases s1.used _ c with c | c
    · rcases st.used _ c with c | c
      · have := used _ c; unfold source at this; omega
      · rw [Set.mem_setOf_eq, ll, source] at c; omega
    · exact c
  rintro ⟨y, q2⟩ ⟨s2, h2⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (push_is _ _ (by omega)) fun w' hw' => spec.ret ⟨_, rfl, by omega, ?_, by rw [hw', upto_succ uv]; simp [len], fun x hx => ?_⟩
  · rw [upto_succ uv, List.flatMap_append, List.map_append, List.length_append, List.flatMap_singleton]
    have ent : (entry a o (u.val, v.val)).map (val a) = (List.range 256).map fun i =>
        val a (if u.val = v.val then a.hat o u i else a.hat o u i + a.hat o v i) - cell (b.val + i) := by
      rw [entry, List.map_map]
      exact List.map_congr_left fun i hi => by rw [Function.comp, map_sub, cv, val_slot fit (by have := List.mem_range.1 hi; omega)]
    rw [ent]
    refine (st.trans (quiet_then s1 s2)).weaken (by simp; omega) ?_
    rintro s (c | ⟨i, hi, rfl⟩) <;> simp only [Set.mem_setOf_eq, ll, source, List.length_singleton] at * <;> omega
  · dsimp only
    rw [upto_succ uv] at hx
    rw [hw', bang_push, len, ll]
    rcases List.mem_append.1 hx with hx | hx
    · have lt : Ring.place 32 x.1 x.2 < Ring.place 32 u v := by
        have := (each x hx).len
        by_contra c
        rw [getElem!_neg _ _ (by omega)] at this
        cases this
      rw [if_neg lt.ne]
      exact ((each x hx).mono s1.toLater).mono s2.toLater
    · obtain rfl := List.mem_singleton.1 hx
      rw [if_pos rfl]
      refine h2.congr fun i _ => ?_
      simp only [squared, unit, o1, cv, n1, cq, List.length_nil, add_zero, add_assoc]

/-- After the engine's products. -/
structure Begun (a : Ask) (R : Prog.Run) (p : program.Program) : Prop where
  (good : Good R p) (layout : LayoutIs p.layout a.ciphertexts a.pairs a.shown) (opens : opens R p = a.shown.map cell)
  (values : p.values.val.length = 16384) (fresh : ∀ s, ¬ Used p s) (size : size p ≤ 2 ^ 22)
/-- After the openings. -/
structure Opened (a : Ask) (o : List Fp) (R : Prog.Run) (p : program.Program) (m : glaze_lasting.setup.program.Made) : Prop where
  (layout : LayoutIs p.layout a.ciphertexts a.pairs a.shown) (opens : opens R p = a.shown.map cell ++ (a.opens o).map (val a))
  (sk : Prog.Has R p m.sk 8192 fun i => val a (a.sk o i)) (len : m.squares.val.length = 528)
  squares : ∀ x ∈ triangle, Prog.Has R p m.squares.val[Ring.place 32 x.1 x.2]! 256 (squared a R.vals x)
  row : ∃ S, m.row.val = [S] ∧ Row S ∧ nats S.carried.val = (List.range 8204).map (fun k => if k < 8192 then 16384 + k else 2 ^ 32 - 1) ∧
    S.links.val.length = 8204 ∧ ∀ k, 1 ≤ k → k < 8204 → S.links.val[k]!.val = 16384 + 8192 + 3 * (k - 1)
theorem masks_spec (hs : ShapeIs s a) : s.masks ⦃ r => r.val = 8204 ⦄ := by
  unfold glaze_lasting.setup.shape.Shape.masks
  rw [hs.1]
  exact spec_bind keyed_spec fun x hx => add_is (by rw [hx]; simp [glaze_lasting.params.TIE_LANES]) (by omega)
theorem open_call (hs : ShapeIs s a) (b : Begun a R p) (ho : ∀ i < 16384, R.vals i = o[i]!) : glaze_lasting.setup.program.open s p ⦃ r =>
    ((∀ i < 16384, Sq o[i]!) → ∃ m, r.1 = .Ok m ∧ Good R r.2 ∧ r.2.values = p.values ∧ Opened a o R r.2 m) ∧ (¬ (∀ i < 16384, Sq o[i]!) → r.1 = .Err .Square) ⦄ := by
  have fit := hs.2.2.2; obtain ⟨c1, c2, c3, c4, c5⟩ := sizes fit
  have g := b.good; have hL := b.layout; have sz := b.size; have vl := b.values
  have one : oneAt p = oneOf a := by rw [oneAt, hL.cts_eq, hL.pairs_len]; rfl
  have count : p.count.val = 16384 := by rw [← g.toFormed.opens_length, b.opens, List.length_map, Ask.shown, List.length_range']
  have wires := (g.toFormed.den_base (w := oneAt p) le_rfl).2.2
  unfold glaze_lasting.setup.program.open
  rw [hs.1]
  refine spec_bind keyed_spec fun n hn => spec_bind (rank_spec _) fun k hk => ?_
  replace hk : k.val = 32 := by rw [hk, late_eq]; rfl
  refine spec_bind (mul_is (n := 16384) (by simp [hn]) (by omega)) fun i hi => spec_bind (opened_run_spec g.toFormed (by simp; omega)) fun x hx => ?_
  rw [hi] at hx
  refine spec_bind (inverse_roots_spec (hx.congr (y := fun i => o[i]!) fun i hi => by rw [← ho i hi]; simp)) fun roots hr => ?_
  unfold glaze_lasting.setup.program.open_loop0
  refine spec_bind (range_loop _ 16384 (fun j (z : Bool) => z = true ↔ ∀ i < j, Sq o[i]!) (fun z => z = true ↔ ∀ i < 16384, Sq o[i]!) _ _
    (by simpa using hr.1) (by simp) (by simp) ?_ ?_) fun sound hsound => ?_
  · rintro j it it' z hj e hz
    simp only [glaze_lasting.setup.program.open_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (by rw [hr.1]; exact hj)) fun f hf => spec_bind (MoulinUnaided.Engine.Op.ne_spec _ _) fun c hc => spec.ret ⟨_, rfl, ?_⟩
    have w : Word f (invRoot o[j.val]!) := hf ▸ hr.2 _ hj
    have : f ≠ moulin_core.field.Fp.ZERO ↔ Sq o[j.val]! := by
      rw [← not_iff_not, not_not]
      constructor
      · rintro rfl sq
        have := fp_zero.cast.symm.trans w.cast
        rw [invRoot, if_pos sq] at this
        exact inv_ne_zero (root_ne sq) this.symm
      · intro sq
        rw [invRoot, if_neg sq] at w
        exact UScalar.eq_of_val_eq (w.trans fp_zero.symm)
    rw [Bool.and_eq_true, hz, hc, this, Nat.forall_lt_succ_right]
  · rintro it z e hz
    simp only [glaze_lasting.setup.program.open_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hz⟩
  rw [check_eq, bind_tc_ok]
  by_cases sq : ∀ i < 16384, Sq o[i]!
  swap
  · rw [if_neg (mt hsound.1 sq), break_off, bind_tc_ok]
    simp only [pass_on, bind_tc_ok]
    exact spec.ret ⟨fun h => absurd h sq, fun _ => rfl⟩
  rw [if_pos (hsound.2 sq), go_on, bind_tc_ok]
  have rl := hr.1
  dsimp only
  step as ⟨s1, h1, _⟩
  refine spec_bind (store_spec g (n := 8192) (x := fun i => invRoot o[i]!) ⟨by rw [h1]; simp [List.slice]; omega, fun i hi => by
    rw [h1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, zero_add]; exact hr.2 i (by omega)⟩ (by unfold Room; omega)) ?_
  rintro ⟨k1, p1⟩ ⟨q1, e1⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨s2, h2, _⟩
  have z1 := q1.size
  refine spec_bind (store_spec q1.good (n := 8192) (x := fun i => invRoot o[8192 + i]!) ⟨by rw [h2]; simp; omega, fun i hi => by
    rw [h2, List.getElem!_drop, hn]; exact hr.2 _ (by omega)⟩ (by unfold Room; dsimp only at *; omega)) ?_
  rintro ⟨k2, p2⟩ ⟨q2, e2⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at q1 q2 e1 e2 z1
  replace e1 := e1.mono q2.toLater
  replace q2 := quiet_then q1 q2
  have z2 := q2.size; have w2 := q2.wires; have o2 := oneAt_eq q2.toLater
  refine spec_bind (source_spec _ (by simp)) fun x1 hx1 => spec_bind (slot_spec (by simp [hx1, source])) fun y1 hy1 => ?_
  replace hy1 : y1.val = source 0 := hy1.trans hx1
  refine spec_bind (run_spec q2.good.toFormed (by unfold source at hy1; omega)) fun r1 a1 => spec_bind half_spec fun f1 hf1 => spec_bind (factor_stored R 0 hf1 e1) fun g1 hg1 => ?_
  refine spec_bind (source_spec _ (by omega)) fun x2 hx2 => spec_bind (slot_spec (by rw [hx2, source]; omega)) fun y2 hy2 => ?_
  replace hy2 : y2.val = source 8192 := by rw [hy2, hx2, hn]
  refine spec_bind (run_spec q2.good.toFormed (by unfold source at hy2; omega)) fun r2 a2 => spec_bind half_spec fun f2 hf2 => spec_bind (factor_stored R 0 hf2 e2) fun g2 hg2 => ?_
  rw [hn] at a1 a2
  have b1 := a1.base q2.good.toFormed fun i hi => by unfold source at hy1; omega
  have b2 := a2.base q2.good.toFormed fun i hi => by unfold source at hy2; omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (lanes_spec q2.good (m := 2) (n := 8192) rfl (by decide) (top := 0) (Nat.zero_le _)
    (F := fun j i => if j = 0 then 2⁻¹ * invRoot o[i]! else 2⁻¹ * invRoot o[8192 + i]!) (Y := fun j i => if j = 0 then cell (y1.val + i) else cell (y2.val + i))
    (fun j hj => by interval_cases j; exacts [⟨b1.1, hg1⟩, ⟨b2.1, hg2⟩]) (by unfold Room; omega)) ?_
  rintro ⟨sk, p3⟩ ⟨q3, h3, -, -, r3⟩
  dsimp only at q3 h3 r3
  replace r3 := r3 (Nat.zero_le _) fun j hj => by interval_cases j; exacts [b1.2, b2.2]
  replace h3 : Prog.Has R p3 sk 8192 fun i => val a (a.sk o i) := h3.congr fun i hi => by
    rw [sum_range_succ, sum_range_one, if_pos rfl, if_pos rfl, if_neg one_ne_zero, if_neg one_ne_zero, Ask.sk, Ask.sign, Ask.sign, map_smul, map_add, map_smul, map_smul,
      val_slot fit (by unfold source; omega), val_slot fit (by unfold source; omega), invRoot, invRoot, if_pos (sq _ (by omega)), if_pos (sq _ (by omega)), smul_add,
      smul_smul, smul_smul, hy1, hy2, source, source, source, source, add_zero, add_assoc]
  replace q3 := quiet_then q2 q3
  have z3 := q3.size
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (masks_spec hs) fun _ _ => spec_bind (masks_spec hs) fun m hm => ?_
  unfold glaze_lasting.setup.program.open_loop1
  refine spec_bind (range_loop _ 8204 (fun j (z : alloc.vec.Vec U32) => nats z.val = (List.range j).map id) (fun z => nats z.val = (List.range 8204).map id) _ _
    hm (by simp) rfl ?_ ?_) fun places hp => ?_
  · rintro j it it' z hj e hz
    simp only [glaze_lasting.setup.program.open_loop1.body, e, bind_tc_ok]
    exact spec_bind (to_u32 (by omega)) fun w hw => spec_bind (push_is _ _ (by rw [Pl.nats_len hz]; omega)) fun z' hz' => spec.ret ⟨_, rfl, hz' ▸ nats_push hz hw⟩
  · rintro it z e hz
    simp only [glaze_lasting.setup.program.open_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hz⟩
  refine spec_bind (single_new rfl) fun T hT => spec_bind (masks_spec hs) fun m' hm' => spec_bind (row_new hT hp hm') fun S ⟨S1, S2, S3⟩ => ?_
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ (by exact Nat.one_pos)) ?_
  rintro ⟨S0, back⟩ ⟨hS0, hb⟩
  obtain rfl : S = S0 := hS0.symm
  simp only [Std.uncurry_apply_pair]
  have four (q : program.Program) (l : q.layout = p.layout) : 4 ≤ q.layout.ciphertexts.val := by rw [l, hL.cts_eq]; omega
  refine spec_bind (row_carry S1 S3 q3.good (four _ q3.layout) h3 r3 (fun i _ u => (q3.used _ u).elim (b.fresh _) id) (by unfold Room; omega)) ?_
  rintro ⟨S', p4⟩ ⟨q4, T1, T2, T3⟩
  dsimp only at q4 T1 T2 T3
  rw [q3.count_eq g, count] at T3
  have later3 := q4.toLater
  replace q4 := quiet_then q3 q4
  have z4 := q4.size; have n4 := q4.count_eq g
  rw [List.length_map, List.length_range, count] at n4
  simp only [Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  refine spec_bind (row_links (ss := (back S').slice) T1 (by rw [hb]; rfl) (T2 ▸ S2) q4.good (four _ q4.layout)
    (fun x hx u => (q4.used _ u).elim (b.fresh _) fun ⟨i, _, e⟩ => by dsimp only at e; omega) (by unfold Room; omega)) ?_
  rintro ⟨p5, ss⟩ ⟨q5, S'', U1, U2, U3, U4, U5⟩
  dsimp only at q5 U1
  have later4 := q5.toLater
  replace q5 := q4.trans q5
  have z5 := q5.size; have n5 := q5.count_eq g
  rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range, count] at n5
  have h5 := (h3.mono later3).mono later4
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (map_spec q5.good h5 (m := .Ntt) (by decide : 256 ∣ 8192) (by unfold Room; omega)) ?_
  rintro ⟨hat, p6⟩ ⟨q6, h6, r6⟩
  dsimp only at q6 h6 r6
  have z6 := q6.size; have l6 := q6.layout.trans q5.layout
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (squares_spec fit q6.good (l6 ▸ hL) (by rw [oneAt, l6]; exact one) (by rw [q6.count_eq q5.good, n5]; rfl) (fun x u => ?_) (by unfold Room; omega) h6
    (r6 ((r3.mono h3.valid later3).mono (h3.mono later3).valid later4)) hn hk _ _ _) ?_
  · rcases q6.used _ u with u | u
    · rcases q5.used _ u with u | ⟨i, _, e⟩ | u
      · exact (b.fresh _ u).elim
      · unfold source; dsimp only at e; omega
      · unfold source; rw [Set.mem_setOf_eq] at u; omega
    · exact u.elim
  rintro ⟨p7, q⟩ ⟨q7, len, each⟩
  refine spec.ret ⟨fun _ => ⟨_, rfl, q7.good, q7.same.trans (q6.same.trans q5.same), (q7.layout.trans l6) ▸ hL, ?_, (h5.mono q6.toLater).mono q7.toLater,
    len.trans (upto_all ▸ (upto_length ..).trans place_end), each, S'', U1, U2, U3 ▸ T3, U4, n4 ▸ U5⟩, fun h => absurd sq h⟩
  rw [q7.opens, q6.opens, q5.opens, b.opens, List.append_nil, List.append_assoc, Ask.opens, List.map_append, List.map_append, List.map_map, List.map_map]
  refine congrArg _ (congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i hi => ?_)) rfl)
  · rw [Function.comp, map_sub, val_slot fit (by have := List.mem_range.1 hi; omega)]
  · have := List.mem_range.1 hi
    rw [Function.comp, map_sub, val_slot fit (by omega), val_slot fit (by omega)]
end Refine.GlazeLasting.Setup.Prg

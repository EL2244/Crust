import Refine.GyreHelpedBatch.Proof.DealParts
/-! # Taking a dealing -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Refine.GyreHelped.Hand (strings_at wipe_words holds_range)

variable [X : Streams] [Wide] {O : Oracles} {geo : pack.Geometry} {g : Geometry}
theorem draw_loop {s : X.Stream} {f : ℕ → Fq} (h : Yields X s fun n => f (n + 0)) (n : Usize) (hn : n.val < 2 ^ 32)
    (r : alloc.vec.Vec U32) (hr : r.val = []) :
    deal.points_of_loop0 ⟨0#usize, n⟩ r s ⦃ o => Holds o.val ((List.range n.val).map f) ⦄ := by
  have := Wide.max
  unfold deal.points_of_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U32 × hash.Stream) => Holds x.1.val ((List.range k).map f) ∧
    Yields X x.2 fun i => f (i + k)) _ _ _ _ (by simp) ⟨by rw [hr]; rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi e ⟨g1, g2⟩
    have hl : o.val.length = i.val := by simpa using g1.length
    simp only [deal.points_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with Yields.next g2 as ⟨a, s', f1, f2⟩
    step with alloc.vec.Vec.push_spec o a (by omega) as ⟨o', ho⟩
    exact ⟨_, rfl, by rw [ho, List.range_succ, List.map_append]; exact g1.push f1, f2⟩
  · rintro it it' ⟨o, s⟩ e ⟨g1, g2⟩
    simp only [deal.points_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1⟩
theorem unpad_loop {s : X.Stream} {f : ℕ → Fq} {got : List Fq} (v : Slice U32) (hv : Holds v.val got) (a n : Usize)
    (h : Yields X s fun n => f (n + a.val)) (hn : a.val + n.val ≤ got.length) (small : got.length < 2 ^ 32)
    (r : alloc.vec.Vec U32) (hr : r.val = []) :
    deal.points_of_loop3 ⟨0#usize, n⟩ v s r a ⦃ s' o a' => (Yields X s' fun i => f (i + a'.val)) ∧ a'.val = a.val + n.val ∧
      Holds o.val ((List.range n.val).map fun u => got.getD (a.val + u) 0 - f (a.val + u)) ⦄ := by
  have := Wide.max
  have lv := hv.length
  unfold deal.points_of_loop3
  refine index_loop _ (fun k (x : hash.Stream × alloc.vec.Vec U32 × Usize) => (Yields X x.1 fun i => f (i + x.2.2.val)) ∧
    x.2.2.val = a.val + k ∧ Holds x.2.1.val ((List.range k).map fun u => got.getD (a.val + u) 0 - f (a.val + u)))
    _ _ _ _ (by simp) ⟨h, rfl, by rw [hr]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, o, b⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have hl : o.val.length = i.val := by simpa using g3.length
    simp only [deal.points_of_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get v b (by omega) as ⟨x, hx⟩
    step with Yields.next g1 as ⟨p, s', f1, f2⟩
    step with sub_is (hx ▸ hv.getD (by omega)) f1 as ⟨y, hy⟩
    step with alloc.vec.Vec.push_spec o y (by omega) as ⟨o', ho⟩
    step as ⟨b', hb⟩
    exact ⟨_, rfl, hb ▸ f2, by dsimp only; omega, by rw [ho, List.range_succ, List.map_append]; exact g3.push (by rwa [g2] at hy)⟩
  · rintro it it' ⟨s, o, b⟩ e g
    simp only [deal.points_of_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g⟩
theorem unpad_loop' {s : X.Stream} {f : ℕ → Fq} {got : List Fq} (v : Slice U32) (hv : Holds v.val got) (a n : Usize)
    (h : Yields X s fun n => f (n + a.val)) (hn : a.val + n.val ≤ got.length) (small : got.length < 2 ^ 32)
    (r : alloc.vec.Vec U32) (hr : r.val = []) :
    deal.points_of_loop1 ⟨0#usize, n⟩ v s r a ⦃ o =>
      Holds o.val ((List.range n.val).map fun u => got.getD (a.val + u) 0 - f (a.val + u)) ⦄ := by
  have := Wide.max
  have lv := hv.length
  unfold deal.points_of_loop1
  refine index_loop _ (fun k (x : hash.Stream × alloc.vec.Vec U32 × Usize) => (Yields X x.1 fun i => f (i + x.2.2.val)) ∧
    x.2.2.val = a.val + k ∧ Holds x.2.1.val ((List.range k).map fun u => got.getD (a.val + u) 0 - f (a.val + u)))
    _ _ _ _ (by simp) ⟨h, rfl, by rw [hr]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, o, b⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have hl : o.val.length = i.val := by simpa using g3.length
    simp only [deal.points_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get v b (by omega) as ⟨x, hx⟩
    step with Yields.next g1 as ⟨p, s', f1, f2⟩
    step with sub_is (hx ▸ hv.getD (by omega)) f1 as ⟨y, hy⟩
    step with alloc.vec.Vec.push_spec o y (by omega) as ⟨o', ho⟩
    step as ⟨b', hb⟩
    exact ⟨_, rfl, hb ▸ f2, by dsimp only; omega, by rw [ho, List.range_succ, List.map_append]; exact g3.push (by rwa [g2] at hy)⟩
  · rintro it it' ⟨s, o, b⟩ e g
    simp only [deal.points_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g.2.2⟩

theorem points_of_spec (hX : Draws X O) (h : IsGeometry geo g) {me a : Fin g.M} (ne : a ≠ me) {key : Fin g.M → Bytes} (k rid phase)
    (i j : Usize) (hi : i.val = a) (hj : j.val = me) (hk : bytes k.val = key a) {c : Deal.Count} (dr dc : Usize)
    (hr : dr.val = Deal.dealings g c.random) (hc : dc.val = Deal.dealings g c.cover) (sr : dr.val ≤ 2 ^ 24) (sc : dc.val ≤ 2 ^ 24)
    (v : Slice U32) {got} (hv : Holds v.val got) (due : got.length = sentCount c a me) :
    deal.points_of geo (i, j) k rid phase v (dr, dc) ⦃ r w =>
      Holds r.val ((List.range dr.val).map (Deal.takenRandom g (streams O me key (bytes rid.val) phase.val) a me got)) ∧
      Holds w.val ((List.range dc.val).map (Deal.takenCover g c (streams O me key (bytes rid.val) phase.val) a me got)) ⦄ := by
  have pair (what) := pair_spec hX h.valid (me := me) (key := key) k rid phase what i j hi hj (by rw [if_neg ne]; exact hk)
  rw [sentCount_eq, if_neg ne, ← hr, ← hc] at due
  generalize streams O me key (bytes rid.val) phase.val = st at pair ⊢
  unfold deal.points_of
  simp only [show deal.points_of_loop2 = deal.points_of_loop0 from rfl, show deal.points_of_loop5 = deal.points_of_loop0 from rfl,
    show deal.points_of_loop4 = deal.points_of_loop1 from rfl]
  step with pair .Pad as ⟨pad, hpad⟩
  step with seeded_spec h i j hi hj as ⟨b, hb⟩
  unfold Deal.takenRandom Deal.takenCover
  simp only [if_neg ne, ← hr]
  by_cases c1 : me ∈ Deal.seeded g a
  · rw [if_pos (hb.2 c1)]
    step with pair .Random as ⟨s, hs⟩
    step with draw_loop (f := fun n => st a me (Deal.place .random n)) hs dr (by omega) _ (with_capacity_val _) as ⟨r, h1⟩
    step with solved_spec h i j hi hj as ⟨y, hy⟩
    simp only [if_pos c1] at due ⊢
    by_cases c2 : me ∈ Deal.solved g a
    · rw [if_pos (hy.2 c2)]
      simp only [if_pos c2] at due ⊢
      step with unpad_loop' (f := fun n => st a me (Deal.place .pad n)) v hv 0#usize dc hpad (by simp; omega) (by omega) _ (with_capacity_val _) as ⟨w, h2⟩
      exact ⟨h1, h2⟩
    · rw [if_neg (mt hy.1 c2)]
      simp only [if_neg c2]
      step with pair .Cover as ⟨s', hs'⟩
      step with draw_loop (f := fun n => st a me (Deal.place .cover n)) hs' dc (by omega) _ (with_capacity_val _) as ⟨w, h2⟩
      exact ⟨h1, h2⟩
  · rw [if_neg (mt hb.1 c1)]
    simp only [if_neg c1] at due ⊢
    step with unpad_loop (f := fun n => st a me (Deal.place .pad n)) v hv 0#usize dr hpad (by simp; omega)
      (by split_ifs at due <;> omega) _ (with_capacity_val _) as ⟨pad', r, t, y1, e1, h1⟩
    have e1 : t.val = dr.val := by simpa using e1
    have h1 : Holds r.val ((List.range dr.val).map fun u => got.getD u 0 - st a me (Deal.place .pad u)) := by simpa using h1
    step with solved_spec h i j hi hj as ⟨y, hy⟩
    by_cases c2 : me ∈ Deal.solved g a
    · rw [if_pos (hy.2 c2)]
      simp only [if_pos c2] at due ⊢
      step with unpad_loop' (f := fun n => st a me (Deal.place .pad n)) v hv t dc y1 (by omega) (by omega) _ (with_capacity_val _) as ⟨w, h2⟩
      exact ⟨h1, e1 ▸ h2⟩
    · rw [if_neg (mt hy.1 c2)]
      simp only [if_neg c2]
      step with pair .Cover as ⟨s', hs'⟩
      step with draw_loop (f := fun n => st a me (Deal.place .cover n)) hs' dc (by omega) _ (with_capacity_val _) as ⟨w, h2⟩
      exact ⟨h1, h2⟩

omit X in
theorem extract_spec (h : IsGeometry geo g) (pts : Slice (alloc.vec.Vec U32)) (p : Fin g.M → ℕ → Fq) (d n : Usize)
    (hd : d.val = Deal.dealings g n) (hn : n.val ≤ 2 ^ 24) (hp : Rows pts.val (ofFn fun a => (List.range d.val).map (p a))) :
    deal.extract geo pts d n ⦃ r => Holds r.val ((List.range n.val).map (Deal.extract g p)) ⦄ := by
  have := Wide.max
  have hf := h.valid.facts
  obtain ⟨sm, sh, -, -⟩ := h.dims
  obtain ⟨lp, hp⟩ := rows_at.1 hp
  obtain ⟨le, he⟩ := rows_at.1 h.extract
  unfold deal.extract deal.extract_loop0
  step as ⟨rows, hrows⟩
  have hrows : rows.val = g.M - g.h := by omega
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 geo.m rfl as ⟨col, _, lc⟩
  refine WP.spec_bind (index_loop _ (fun u (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => x.2.val.length = g.M ∧
    Holds x.1.val ((List.range (min n.val (u * (g.M - g.h)))).map (Deal.extract g p)))
    (fun x : alloc.vec.Vec U32 × alloc.vec.Vec U32 => Holds x.1.val ((List.range n.val).map (Deal.extract g p))) _ _ _ (by simp)
    ⟨by simpa [sm] using lc, by simp; rfl⟩ ?_ ?_) ?_
  · rintro u it it' ⟨out, col⟩ hu e ⟨lc, ho⟩
    dsimp only at lc ho
    simp only [deal.extract_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have fill : deal.extract_loop0_loop0 ⟨0#usize, geo.m⟩ pts col u ⦃ r => Holds r.val (ofFn fun a => p a u.val) ⦄ := by
      unfold deal.extract_loop0_loop0
      refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val.length = g.M ∧ ∀ a : Fin g.M, a.val < k → Is x.val[a.val]! (p a u.val))
        _ _ _ _ (by simp) ⟨lc, by simp⟩ ?_ ?_
      · rintro i it it' x hi e ⟨lx, hx⟩
        have hi : i.val < g.M := sm ▸ hi
        simp only [deal.extract_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
          alloc.vec.Vec.index_mut_slice_index]
        step with slice_get pts i (by omega) as ⟨v, hv⟩
        have row := hp ⟨i.val, hi⟩
        rw [← hv] at row
        step with vec_get v u (by simpa [row.length] using hu) as ⟨y, hy⟩
        step as ⟨_, back, _, hback⟩
        refine ⟨_, rfl, by simp [hback, lx], fun a ha => ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
        split_ifs with c
        · rw [show a = ⟨i.val, hi⟩ from Fin.ext c, hy]; exact row.range_get hu
        · exact hx a (by omega)
      · rintro it it' x e ⟨lx, hx⟩
        simp only [deal.extract_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, holds_ofFn lx fun a => hx a (by have := a.2; omega)⟩
    step with fill as ⟨col', hcol⟩
    have outs : deal.extract_loop0_loop1 ⟨0#usize, rows⟩ geo.extract n out col' ⦃ r =>
        Holds r.val ((List.range (min n.val (u.val * (g.M - g.h) + rows.val))).map (Deal.extract g p)) ⦄ := by
      unfold deal.extract_loop0_loop1
      refine index_loop _ (fun k (x : alloc.vec.Vec U32) =>
        Holds x.val ((List.range (min n.val (u.val * (g.M - g.h) + k))).map (Deal.extract g p))) _ _ _ _ (by simp) ho ?_ ?_
      · intro o it it' x ho e hx
        have ho : o.val < g.M - g.h := hrows ▸ ho
        have lx : x.val.length = min n.val (u.val * (g.M - g.h) + o.val) := by simpa using hx.length
        simp only [deal.extract_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
        split
        · have lt : x.val.length < n.val := by scalar_tac
          step with vec_get geo.extract o (by omega) as ⟨v, hv⟩
          have row := he ⟨o.val, ho⟩
          rw [← hv] at row
          step with dot_spec _ _ row.deref hcol.deref (by simp) as ⟨y, hy⟩
          step with alloc.vec.Vec.push_spec x y (by omega) as ⟨x', hx'⟩
          refine ⟨_, rfl, ?_⟩
          rw [hx', show min n.val (u.val * (g.M - g.h) + (o.val + 1)) = min n.val (u.val * (g.M - g.h) + o.val) + 1 by omega,
            List.range_succ, List.map_append]
          refine hx.push ?_
          rw [sum_ofFn] at hy
          rwa [Deal.extract, show min n.val (u.val * (g.M - g.h) + o.val) = o.val + (g.M - g.h) * u.val by rw [mul_comm] at *; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ho, Nat.zero_add]
        · have : n.val ≤ x.val.length := by scalar_tac
          refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
          rwa [show min n.val (u.val * (g.M - g.h) + (o.val + 1)) = min n.val (u.val * (g.M - g.h) + o.val) by omega]
      · intro it it' x e hx
        simp only [deal.extract_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, hx⟩
    step with outs as ⟨out', hout⟩
    exact ⟨_, rfl, by simpa using hcol.length, by rwa [Nat.succ_mul, ← hrows] at *⟩
  · rintro it it' ⟨out, col⟩ e ⟨lc, ho⟩
    simp only [deal.extract_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    have : n.val ≤ d.val * (g.M - g.h) := by
      rw [hd, Deal.dealings]
      have := Nat.div_add_mod (n.val + (g.M - g.h) - 1) (g.M - g.h)
      have := Nat.mod_lt (n.val + (g.M - g.h) - 1) (show 0 < g.M - g.h by omega)
      rw [mul_comm]; omega
    rwa [min_eq_left this] at ho
  · rintro ⟨out, col⟩ ho
    simp only [wipe_words, bind_tc_ok, Std.uncurry_apply_pair]
    exact (WP.spec_ok _).2 ho

theorem receive_spec (hX : Draws X O) (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (keys : Slice (Array U8 32#usize)) {key}
    (rid : Array U8 64#usize) (phase : U8) (nr nc : Usize) (hi : i.val = me) (hk : Strings keys.val (ofFn key))
    (sr : nr.val ≤ 2 ^ 24) (sc : nc.val ≤ 2 ^ 24) (incoming : Slice (alloc.vec.Vec U32)) {got own} (hin : Rows incoming.val (ofFn got))
    (due : ∀ a, (got a).length = sentCount ⟨nr, nc⟩ a me) (hown : IsOwn own ⟨nr, nc⟩ (streams O me key (bytes rid.val) phase.val) me) :
    deal.receive geo i keys rid phase incoming own (nr, nc) ⦃ r w =>
      Holds r.val ((List.range nr).map (Deal.tape g (streams O me key (bytes rid.val) phase.val) got me)) ∧
      Holds w.val ((List.range nc).map (Deal.covers g ⟨nr, nc⟩ (streams O me key (bytes rid.val) phase.val) got me)) ⦄ := by
  have := Wide.max
  have hf := h.valid.facts
  have sm := h.dims.1
  obtain ⟨lk, hk⟩ := strings_at hk
  obtain ⟨li, hin⟩ := rows_at.1 hin
  unfold deal.receive deal.receive_loop0
  step with dealings_spec h nr as ⟨dr, hr⟩
  step with dealings_spec h nc as ⟨dc, hc⟩
  have br := dealings_le h.valid nr
  have bc := dealings_le h.valid nc
  have points (a : Fin g.M) (ne : a ≠ me) (k) (j : Usize) (hj) (hk) := points_of_spec hX h ne (key := key) k rid phase j i hj hi hk
    (c := ⟨nr, nc⟩) dr dc hr hc (by omega) (by omega)
  generalize streams O me key (bytes rid.val) phase.val = st at points hown ⊢
  let R (a : Fin g.M) := (List.range dr.val).map (Deal.takenRandom g st a me (got a))
  let C (a : Fin g.M) := (List.range dc.val).map (Deal.takenCover g ⟨nr, nc⟩ st a me (got a))
  refine WP.spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    Rows x.1.val ((ofFn R).take k) ∧ Rows x.2.val ((ofFn C).take k))
    (fun x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U32) => Rows x.1.val (ofFn R) ∧ Rows x.2.val (ofFn C))
    _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨hx, hy⟩
    have hj : j.val < g.M := sm ▸ hj
    have lx : x.val.length = j.val := by simpa [hj.le] using hx.length_eq
    have ly : y.val.length = j.val := by simpa [hj.le] using hy.length_eq
    have more {l : List (alloc.vec.Vec U32)} {F : Fin g.M → List Fq} (hl : Rows l ((ofFn F).take j.val)) {v : alloc.vec.Vec U32}
        (hv : Holds v.val (F ⟨j.val, hj⟩)) : Rows (l ++ [v]) ((ofFn F).take (j.val + 1)) := by
      rw [List.take_add_one, List.getElem?_ofFn, dif_pos hj]
      exact List.rel_append hl (.cons hv .nil)
    simp only [deal.receive_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, clone_words]
    split
    · rename_i c
      have c : (⟨j.val, hj⟩ : Fin g.M) = me := Fin.ext (show j.val = me.val by rw [← hi, c])
      step with alloc.vec.Vec.push_spec x own.randoms (by omega) as ⟨x', hx'⟩
      step with alloc.vec.Vec.push_spec y own.covers (by omega) as ⟨y', hy'⟩
      refine ⟨_, rfl, hx' ▸ more hx ?_, hy' ▸ more hy ?_⟩
      · rw [c]; unfold R Deal.takenRandom; simpa only [if_true, hr] using hown.randoms
      · rw [c]; unfold C Deal.takenCover; simpa only [if_true, hc] using hown.covers
    · rename_i c
      have c : (⟨j.val, hj⟩ : Fin g.M) ≠ me := fun k => c (UScalar.eq_of_val_eq (by rw [hi, ← k]))
      step with slice_get keys j (by omega) as ⟨k, hk'⟩
      step with slice_get incoming j (by omega) as ⟨v, hv⟩
      step with points _ c k j rfl (hk' ▸ hk ⟨j.val, hj⟩) v.deref (hv ▸ hin ⟨j.val, hj⟩).deref (due _) as ⟨r, w, h1, h2⟩
      step with alloc.vec.Vec.push_spec x r (by omega) as ⟨x', hx'⟩
      step with alloc.vec.Vec.push_spec y w (by omega) as ⟨y', hy'⟩
      exact ⟨_, rfl, hx' ▸ more hx h1, hy' ▸ more hy h2⟩
  · rintro it it' ⟨x, y⟩ e ⟨hx, hy⟩
    simp only [deal.receive_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [sm])] at hx hy
    exact ⟨_, rfl, hx, hy⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Std.uncurry_apply_pair]
  step with extract_spec h x.deref _ dr nr hr sr (by rw [deref_val]; exact hx) as ⟨r, h1⟩
  step with extract_spec h y.deref _ dc nc hc sc (by rw [deref_val]; exact hy) as ⟨w, h2⟩
  have wipe : deal.receive_loop1 ⟨0#usize, geo.m⟩ x y ⦃ _ => True ⦄ := by
    unfold deal.receive_loop1
    refine index_loop _ (fun _ (z : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U32)) =>
      z.1.val.length = g.M ∧ z.2.val.length = g.M) _ _ _ _ (by simp) ⟨(rows_at.1 hx).1, (rows_at.1 hy).1⟩ ?_ ?_
    · rintro j it it' ⟨x, y⟩ hj e ⟨lx, ly⟩
      have hj : j.val < g.M := sm ▸ hj
      dsimp only at lx ly
      simp only [deal.receive_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨u, back, _, hback⟩
      simp only [wipe_words, bind_tc_ok]
      step as ⟨u', back', _, hback'⟩
      exact ⟨_, rfl, by simp [hback, lx], by simp [hback', ly]⟩
    · rintro it it' ⟨x, y⟩ e _
      simp [deal.receive_loop1.body, e]
  step with wipe
  exact ⟨h1, h2⟩
end Refine.GyreHelpedBatch

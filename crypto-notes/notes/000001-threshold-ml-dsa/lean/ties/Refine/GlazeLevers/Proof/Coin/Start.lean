import Refine.GlazeLevers.Proof.Coin.Formulas
import Refine.GlazeLasting.Proof.Lanes.Lane
/-! # Squares, spare sums and Program::start -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms Alike need)
open GlazeLasting.Coin hiding Word.congr
open _root_.Glaze.Lasting (root)
open ControlFlow
open GlazeLasting.Lanes (slice_at)
theorem places_spec (w : Words64) {l L} (block : Usize) (h : LayoutIs l L) (hb : block.val < L.blocks) :
    program.square_places l block ⦃ r => nats r.val = L.squarePlaces block.val ⦄ := by
  have hL := h.good; have hn := h.fields.1; have := hL.sources_le; have := hL.coins_le; have := Nat.mul_le_mul hL.per_le hL.sources_le.2; have := Lay.big w
  unfold program.square_places program.square_places_loop Layout.squarePlaces
  step with Lay.sources_spec w h as ⟨i, hi⟩
  have : l.per_block.val * i.val = L.per * L.sources := by rw [hn, hi]
  step as ⟨i1, h1⟩; step with Lay.sources_spec w h as ⟨i2, h2⟩
  have : l.per_block.val * i2.val = L.per * L.sources := by rw [hn, h2]
  step as ⟨i3, h3⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).map fun x => L.source (block.val * L.per + x / L.sources) (x % L.sources))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro x it it' v hx e hv
    have d : x.val / L.sources < L.per := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have k := Layout.coin_lt hb d; have m := Nat.mod_lt x.val (show 0 < L.sources by omega)
    have : v.val.length = x.val := by simpa [nats] using congrArg List.length hv
    have : block.val * l.per_block.val = block.val * L.per := by rw [hn]
    simp only [program.square_places_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j1, g1⟩; step with Lay.sources_spec w h as ⟨j2, g2⟩; step as ⟨j3, g3⟩; rw [g2] at g3
    step as ⟨j4, g4⟩; step with Lay.sources_spec w h as ⟨j5, g5⟩; step as ⟨j6, g6⟩; rw [g5] at g6
    have e4 : j4.val = block.val * L.per + x.val / L.sources := by omega
    step with Lay.source_spec w h j4 j6 (Layout.value_lt (by omega) (by unfold Layout.squares; omega)) as ⟨j7, g7⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [hv1, List.range_succ, List.map_append, ← hv, List.map_singleton, ← e4, ← g6, ← g7]; simp [nats]⟩
  · intro it it' v e hv
    simp only [program.square_places_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [show i3.val = L.per * L.sources by omega] at hv⟩
theorem squares_spec [Ext] (w : Words64) {l L} (block : Usize) {products : Slice U64} {b : List F} (h : LayoutIs l L) (hk : block.val < L.blocks)
    (hb : Holding products.val b) (hl : 256 * L.samples ≤ b.length) :
    program.squares l block products ⦃ r => Holding r.val ((L.squarePlaces block.val).map (b[·]!)) ⦄ := by
  have hL := h.good; have := hL.sources_le; have := Nat.mul_le_mul hL.per_le hL.sources_le.2
  have lt : ∀ y ∈ L.squarePlaces block.val, y < b.length := fun y m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have := Nat.mod_lt x (show 0 < L.sources by omega)
    exact (hL.source_lt (Layout.coin_lt hk (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa using hx))) (by unfold Layout.squares; omega)).trans_le hl
  have len : (L.squarePlaces block.val).length = L.per * L.sources := by simp [Layout.squarePlaces]
  unfold program.squares program.squares_loop
  step with places_spec w block h hk as ⟨p, hp⟩
  generalize L.squarePlaces block.val = S at *
  have lp : p.val.length = S.length := by simp [← hp, nats]
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => Holding v.val ((S.take k).map (b[·]!))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro x it it' v hx e hv
    have hx : x.val < S.length := by simpa [lp] using hx
    have lv := holding_length hv
    simp only [List.length_map, List.length_take] at lv
    simp only [program.squares_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : S[x.val] = i.val := by simp [← hp, nats, hi]
    step with slice_at (Has.of hb) i (ei ▸ lt _ (List.getElem_mem hx)) as ⟨f, hf⟩
    refine spec_bind (MoulinUnaided.secret_push _ v f (by have := usize_big; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, List.take_add_one, List.getElem?_eq_getElem hx, List.map_append, ei]
    exact holding_append hv (congrArg (fun x => [x]) hf)
  · intro it it' v e hv
    simp only [program.squares_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lp])] at hv⟩
theorem spare_sums_spec (w : Words64) {l L} (h : LayoutIs l L) {slots squares : Slice U64} {a b : List F} (ha : Holding slots.val a) (hb : Holding squares.val b)
    (hh : L.Holds a b) : program.spare_sums l slots squares ⦃ v => Has v.val (5 * L.groups) fun x =>
      ∑ i ∈ Finset.range L.squares, L.weight i * b[L.spare (x / 5) (x % 5) i]! - a[L.spare (x / 5) (x % 5) L.squares]! ⦄ := by
  unfold program.spare_sums program.spare_sums_loop0
  have := Lay.lanes_val; have := h.fields.2.2.1; have := h.fits.1.2.2.2.1; have := hh.1; have := hh.2; have := L.samples_le
  have A := Has.of ha; have B := Has.of hb; have := A.1; have := B.1
  step as ⟨n, hn⟩; step with zeros_spec as ⟨z, hz⟩
  have hn : n.val = 5 * L.groups := by simp_all
  rw [hn] at hz
  simp only [secret_new, secret_deref, bind_tc_ok]
  generalize hf : (fun x => ∑ i ∈ Finset.range L.squares, L.weight i * b[L.spare (x / 5) (x % 5) i]! - a[L.spare (x / 5) (x % 5) L.squares]!) = f
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Has y.val (5 * L.groups) fun x => if x < k then f x else 0) _ _ _ _ (by simp) (hz.congr (by simp)) ?_ ?_
  · intro x it it' y hx e hy
    have hx : x.val < 5 * L.groups := by simpa [hz.1] using hx
    have := hy.1
    simp only [program.spare_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref_mut]
    step as ⟨g, hg⟩; step as ⟨c, hc⟩
    have hg : g.val = x.val / 5 := by simp_all
    have hc : c.val = x.val % 5 := by simp_all
    have lt := fun i (hi : i ≤ L.squares) => h.good.spare_lt (show g.val < L.groups by omega) (show c.val < 5 by omega) hi
    step with (Lay.spare_spec w h g c (by omega) (by omega)).2 as ⟨p, hp⟩
    have := lt _ le_rfl
    step as ⟨u, hu⟩
    step with MoulinUnaided.fp_neg (hu ▸ A.get (i := p.val) (by omega)) as ⟨m, hm⟩
    step as ⟨_, back, _, hback⟩; step with Lay.squares_spec w h as ⟨s, hs⟩
    unfold program.spare_sums_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U64) => Has y.val (5 * L.groups) (Function.update (fun j => if j < x.val then f j else 0) x.val
      (∑ i ∈ Finset.range k, L.weight i * b[L.spare g.val c.val i]! - a[p.val]!))) (fun y => Has y.val (5 * L.groups) fun j => if j < x.val + 1 then f j else 0)
      _ _ _ (by simp) ?_ ?_ ?_) fun y' hy' => (spec_ok _).2 ⟨y', rfl, hy'⟩
    · rw [hback, alloc.vec.Vec.set_val_eq]; simpa using hy.set x.val hm
    · intro i it it' y hi e hy
      have := hy.1; have := lt i.val (by omega)
      simp only [program.spare_sums_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_deref_mut]
      step as ⟨u, hu⟩; step with weight_spec h as ⟨v, hv⟩; step with Lay.spare_one w h g c i (by omega) (by omega) (by omega) as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step with MoulinUnaided.fp_mul hv (hr ▸ B.get (i := q.val) (by omega)) as ⟨r1, h1⟩
      step with MoulinUnaided.fp_add (hu ▸ hy.get (i := x.val) (by omega)) h1 as ⟨r2, h2⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      have := hy.set x.val h2
      rw [Function.update_idem, Function.update_self, hq] at this
      exact this.congr fun j _ => by rw [Finset.sum_range_succ]; congr 1; ring
    · intro it it' y e hy
      simp only [program.spare_sums_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, hy.congr fun j _ => ?_⟩
      by_cases q : j = x.val
      · rw [q, Function.update_self, if_pos (by omega), ← hf, hs, hp, hg, hc]
      · rw [Function.update_of_ne q]; split <;> split <;> first | rfl | omega
  · intro it it' y e hy
    simp only [program.spare_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hy.congr fun j hj => if_pos (by simpa [hz.1] using hj)⟩

/-- A loop whose turn i writes g i at place a + i. -/
theorem write_loop (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) (Slice U64))) {n a : ℕ} (m : Usize) {f g : ℕ → F} {own : Slice U64}
    (h0 : Has own.val n f) (hs : ∀ (i : Usize) it it' (x : Slice U64), i.val < m.val → nextOf it = ok (some i, it') → x.val.length = n →
      body (it, x) ⦃ r => ∃ y v, r = cont (it', y) ∧ y.val = x.val.set (a + i.val) v ∧ Word v (g i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, m⟩, own) ⦃ r => Has r.val n fun j => if a ≤ j ∧ j < a + m.val then g (j - a) else f j ⦄ := by
  refine index_loop body (fun k x => Has x.val n fun j => if a ≤ j ∧ j < a + k then g (j - a) else f j) _ _ _ _ (by simp)
    (h0.congr fun j _ => (if_neg (by simp)).symm) ?_ fun it it' x e hx => spec_mono (hd it it' x e) fun r hr => ⟨x, hr, hx⟩
  intro i it it' x hi e hx
  refine spec_mono (hs i it it' x hi e hx.1) ?_
  rintro _ ⟨y, v, rfl, hy, hv⟩
  refine ⟨y, rfl, hy ▸ (hx.set _ hv).congr fun j _ => ?_⟩
  by_cases c : j = a + i.val
  · rw [c, Function.update_self, if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
set_option maxHeartbeats 1000000 in
theorem fill_spec (w : Words64) {l t} {s : Program} (h : LayoutIs l s.L) (ht : TapeIs t s.L s.far) {block : Usize} (eb : block.val = s.block) (hk : s.block < s.L.blocks)
    {slots products : Slice U64} (ha : Holding slots.val s.slots) (hb : Holding products.val s.products) (hh : s.L.Holds s.slots s.products) {size : Usize}
    (hs : size.val = s.L.atoms + 55) {inv cells : alloc.vec.Vec U64}
    (hi : Has inv.val (s.L.per * s.L.sources) fun i => (root s.record.squares[i]!)⁻¹) (hc : Has cells.val (s.L.per * (s.L.atoms + 55)) fun _ => 0) :
    program.Program.start_loop1 l ⟨0#usize, l.per_block⟩ l.per_block l.blocks l.groups l.chain l.index l.tree l.class l.asked l.masks l.slots l.samples l.crosses l.last
      block slots products s.least t.chain t.sources t.masks t.crosses t.rounds t.end inv size cells ⦃ r =>
      Grid r.val (s.L.atoms + 55) s.L.per fun k => join s.L.atoms (s.atom k) (s.L.start (s.atom k) (s.record.q s.L k)) ⦄ := by
  unfold program.Program.start_loop1
  have hL := h.good; have hn := h.fields.1
  have := hL.atoms_le; have := hL.per_le; have := hL.coins_le; have := atom_lt s.L; have e2 := ht.2.1; have e5 := ht.2.2.1; have := hL.sources_le
  have e3 : s.L.one = s.L.sources + s.L.masks + 1 := rfl
  have e4 : s.L.squares = s.L.sources + s.L.masks := rfl
  have A := Has.of ha; have B := Has.of hb; have := hi.1; have := hh.1; have := hh.2; have := s.L.samples_le; have len := crosses_len ht
  generalize hG : (fun k => join s.L.atoms (s.atom k) (s.L.start (s.atom k) (s.record.q s.L k))) = G
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Grid y.val (s.L.atoms + 55) s.L.per fun j => if j < k then G j else 0) _ _ _ _ (by simp)
    ((Grid.of hc).congr (by simp)) ?_ ?_
  · intro k it it' y hw e hy
    have hw : k.val < s.L.per := by omega
    have := hy.1; have := cell_le (s.L.atoms + 55) hw; have := Nat.mul_le_mul hL.per_le (show s.L.atoms + 55 ≤ 240 by omega)
    have kc := Layout.coin_lt hk hw; have := cell_le s.L.sources hw; have := Nat.mul_le_mul hL.per_le hL.sources_le.2
    simp only [program.Program.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref_mut]
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; rw [hs] at h3
    have : i4.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h4, hs, Nat.succ_mul]
    step as ⟨i5, h5⟩
    step as ⟨own, back, ho, ho', hback⟩
    have row := hy.row hw
    rw [if_neg (by omega), ← h3, show i3.val + (s.L.atoms + 55) = i5.val by omega, ← ho] at row
    have : block.val * l.per_block.val = s.block * s.L.per := by rw [eb, hn]
    step as ⟨i14, h14⟩; step as ⟨c, hc⟩
    have ec : c.val = s.block * s.L.per + k.val := by omega
    rw [← ec] at kc
    step with one_spec hL ht as ⟨o, h6⟩
    unfold program.Program.start_loop1_loop0 program.Program.start_loop1_loop1 program.Program.start_loop1_loop2
    refine spec_bind (write_loop _ (a := 0) o (g := fun i => s.slots[s.L.source c.val i]!) row ?_ ?_) fun own1 r1 => ?_
    · intro i it it' x hi e hx
      have := hL.source_lt kc (show i.val ≤ s.L.squares by omega)
      simp only [program.Program.start_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with Lay.source_spec w h c i (Layout.value_lt kc (by omega)) as ⟨p, hp⟩; step with slice_at A p (by omega) as ⟨f, hf⟩; step as ⟨z, hz⟩
      exact ⟨z, f, rfl, by simp [hz], hp ▸ hf⟩
    · intro it it' x e
      simp only [program.Program.start_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine spec_bind (Pₘ := fun f => Word f (if s.least then 1 else 0 : F)) (by split <;> simp [*, word_one, word_zero]) fun f hf => ?_
    have := r1.1
    step with one_spec hL ht as ⟨o1, h10⟩; step as ⟨own2, h2⟩
    have r2 := r1.set o1.val hf
    rw [← Slice.set_val_eq, ← h2, h10] at r2
    refine spec_bind (write_loop _ (a := s.L.one + 1) t.masks (g := fun i => s.products[s.L.source c.val (s.L.sources + i)]!) r2 ?_ ?_) fun own3 r3 => ?_
    · intro i it it' x hi e hx
      have := hL.source_lt kc (show s.L.sources + i.val ≤ s.L.squares by omega)
      simp only [program.Program.start_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with Lay.mask_spec w h c i kc (by omega) as ⟨p, hp⟩; step with slice_at B p (by omega) as ⟨f, hf⟩
      step with one_spec hL ht as ⟨j1, g1⟩; step as ⟨j2, g2⟩; step as ⟨j3, g3⟩; step as ⟨z, hz⟩
      exact ⟨z, f, rfl, by simp [hz, g3, g2, g1], hp ▸ hf⟩
    · intro it it' x e
      simp only [program.Program.start_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine spec_bind (write_loop _ (a := s.L.crossed) t.crosses.len (g := fun i => s.products[s.L.cross c.val s.L.crosses[i]!.1 s.L.crosses[i]!.2.1]!) r3 ?_ ?_)
      fun own4 r4 => ?_
    · intro i it it' x hi e hx
      have hi : i.val < s.L.crosses.length := by simpa [len] using hi
      have m := List.getElem_mem hi
      have := hL.cross_lt kc m; have jn := Layout.cross_joined m
      simp only [program.Program.start_loop1_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩; step as ⟨p, hp⟩; step as ⟨u', hu'⟩; step as ⟨q, hq⟩
      have ex : (s.L.crosses[i.val]'hi).1 = p.val ∧ (s.L.crosses[i.val]'hi).2.1 = q.val := by simp [← ht.2.2.2.2.2, threes, hp, hq, hu, hu']
      rw [ex.1, ex.2] at this jn
      step with Lay.cross_spec w h c p q kc jn as ⟨j0, g0⟩; step with slice_at B j0 (by omega) as ⟨f, hf⟩
      step with crossed_spec hL ht as ⟨j1, g1⟩; step as ⟨j2, g2⟩; step as ⟨z, hz⟩
      exact ⟨z, f, rfl, by simp [hz, g2, g1], by rw [getElem!_pos s.L.crosses _ hi, ex.1, ex.2, ← g0]; exact hf⟩
    · intro it it' x e
      simp only [program.Program.start_loop1_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    have : k.val * t.sources.val = k.val * s.L.sources := by rw [e2]
    step as ⟨i16, h16⟩; rw [e2] at h16
    step as ⟨s6, hs6, _⟩
    have i1 := hi.drop i16.val
    rw [← hs6] at i1
    have g : Grid own4.val 1 (s.L.atoms + 55) (join s.L.atoms (flat ∘ s.atom k.val) 0) := by
      rw [show (0 : ℕ → ℕ → F) = flat ∘ (0 : ℕ → F) from rfl, join_flat]
      refine Has.one (r4.congr fun j _ => ?_)
      have : t.crosses.len.val = s.L.crosses.length := by simpa using len
      simp only [join, Program.atom, ← ec, Function.update_apply, Nat.sub_sub]
      split_ifs <;> first | rfl | omega
    step with start_spec (q := s.record.q s.L k.val) (width := 1#usize) hL ht rfl (by have := i1.1; simp only [Slice.length]; omega)
      (fun j hj => Word.congr (i1.2 j (by omega)) (by rw [h16, Record.q, Nat.mod_eq_of_lt hw])) g as ⟨own5, h4'⟩
    rw [Layout.start_map, join_flat] at h4'
    refine ⟨_, rfl, ?_⟩
    rw [hback, h3, vec_setSlice]
    refine (hy.put h4'.one hw).congr fun j _ x _ => ?_
    by_cases c : j = k.val
    · rw [c, Function.update_self, if_pos (by omega), ← hG]
    · rw [Function.update_of_ne c]; split <;> split <;> first | rfl | omega
  · intro it it' y e hy
    simp only [program.Program.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hy.congr fun j hj x _ => by rw [if_pos (by omega)]⟩

set_option maxHeartbeats 1000000 in
theorem program_start (w : Words64) {l L} (far : U64) (block : Usize) {slots products : Slice U64} {a b} (least) {opened : alloc.vec.Vec U64} {x} (h : LayoutIs l L)
    (hf : far.val < 2 ^ 63) (hk : block.val < L.blocks) (ha : Holding slots.val a) (hb : Holding products.val b) (hh : L.Holds a b) (hx : Holding opened.val x) :
    program.Program.start l far block slots products least opened ⦃ r => Alike ProgramIs r (Program.start L far.val block.val a b least x) ⦄ := by
  unfold program.Program.start Program.start
  have hL := h.good
  have := hL.atoms_le; have := hL.per_le; have := hL.masks_le; have X := Has.of hx; have := X.1; have hn := h.fields.1
  have := Nat.mul_le_mul hL.per_le hL.sources_le.2; have := Nat.mul_le_mul hL.per_le (show L.atoms + 55 ≤ 240 by omega)
  have := Nat.mul_le_mul hL.per_le (show L.masks + 1 ≤ 62 by omega)
  step with tape_new w h far hf as ⟨t, ht⟩
  have e2 := ht.2.1; have e3 := ht.2.2.1
  have : l.per_block.val * t.sources.val = L.per * L.sources := by rw [hn, e2]
  step as ⟨i1, h1⟩; rw [hn, e2] at h1
  rw [GlazeLasting.check_eq]
  by_cases c : x.length = L.per * L.sources
  swap
  · rw [decide_eq_false (by scalar_tac)]
    simp only [need, if_neg c, Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [refused]; exact (spec_ok _).2 rfl
  rw [decide_eq_true (by scalar_tac)]
  simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step with inverses_spec (s := opened.deref) (by rwa [deref_val]) as ⟨inv, hinv⟩
  refine spec_bind (Pₘ := fun r => (r = true ↔ ∀ y ∈ x, y ≠ 0 ∧ IsSquare y)) ?_ fun sound hs => ?_
  · unfold program.Program.start_loop0
    refine spec_mono (all_loop _ (fun i => (root x[i]!)⁻¹ ≠ 0) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
    · intro i it it' y _ hi e
      have hi : i.val < inv.val.length := by simpa using hi
      simp only [program.Program.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩; step with fp_ne (hu ▸ hinv.get hi) word_zero as ⟨b, hb⟩
      exact ⟨_, rfl, by rw [Bool.and_eq_true, hb]⟩
    · intro it it' y e
      simp only [program.Program.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · rw [hr]
      simp only [root_ne, true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length, hinv.1]
      refine ⟨fun q y hy => ?_, fun q j _ hj => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have := q i (by simp) hi; rwa [getElem!_pos x i hi] at this
      · rw [getElem!_pos x j hj]; exact q _ (List.getElem_mem _)
  rw [GlazeLasting.check_eq]
  cases sound
  · have : ¬ ∀ y ∈ x, y ≠ 0 ∧ IsSquare y := fun q => by simpa using hs.2 q
    simp only [need, if_pos c, if_neg this, Bool.false_eq_true, if_false, bind_tc_ok]
    rw [refused]; exact (spec_ok _).2 rfl
  simp only [if_true, bind_tc_ok, need, if_pos c, if_pos (hs.1 rfl), secret_new]
  step with atoms_spec hL ht as ⟨A, hA⟩; step as ⟨i4, h4⟩; step as ⟨size, hsize⟩
  have hsize : size.val = L.atoms + 55 := by rw [hsize, hA, h4]
  have : l.per_block.val * size.val = L.per * (L.atoms + 55) := by rw [hn, hsize]
  step as ⟨i6, h6⟩; rw [hn, hsize] at h6
  step with zeros_spec as ⟨z, hz⟩
  have F := fill_spec w (s := ⟨L, far.val, block.val, a, b, least, 0, x, .replicate (L.per * (L.masks + 1)) 0⟩) h ht rfl hk ha hb hh hsize (c ▸ hinv) (h6 ▸ hz)
  step with F as ⟨cells, hcells⟩
  step as ⟨i8, h8⟩
  have : l.per_block.val * i8.val = L.per * (L.masks + 1) := by rw [hn, h8, e3]
  step as ⟨i9, h9⟩; rw [h8, hn, e3] at h9
  step with zeros_spec as ⟨z1, hz1⟩
  refine ⟨⟨hL, by simp⟩, ht, ⟨hn, rfl, by simp [Layout.served_zero]⟩, ?_, hx, ?_, c, by simp⟩
  · simp only [join_rows]; exact hcells.holding
  · exact hz1.holding (by simp [h9]) fun i hi => by simp [← h9, hi]

end Refine.GlazeLevers.Coin

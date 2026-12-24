import Refine.FrazilLarge.Proof.Dealer.Test
import Refine.FrazilLarge.Proof.View.Weights
import Refine.LargeEngine.Proof.Calls
/-! The points of all holders. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
open Refine.LargeEngine.Calls
namespace Proof.Dealer
open Refine.LargeEngine.Proof

/-- A fold that has a value has one after each step. -/
theorem fold_prefix {σ : Type} (f : σ → ℕ → Option σ) (a : σ) {n : ℕ} {x : σ} (h : (List.range n).foldlM f a = some x) {k : ℕ} (hk : k < n) :
    ∃ y z, (List.range k).foldlM f a = some y ∧ f y k = some z ∧ (List.range (k + 1)).foldlM f a = some z := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have e := h
    rw [List.range_succ, List.foldlM_append] at e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · exact ih hy c
    · exact ⟨y, x, hy, by simpa using e, h⟩
theorem drawPlanes_step {ρ : Ring} {bits count n : ℕ} {s : Source} {x} (h : drawPlanes ρ bits count n s = some x) {k : ℕ} (hk : k < n) {y}
    (hy : drawPlanes ρ bits count k s = some y) : ∃ v s', drawPlane ρ bits count y.2 = some (v, s') ∧
      drawPlanes ρ bits count (k + 1) s = some (y.1 ++ [v], s') := by
  obtain ⟨y', z, e1, e2, e3⟩ := fold_prefix _ _ h hk
  obtain rfl := Option.some.inj (hy.symm.trans e1)
  obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 e2
  exact ⟨_, _, e, e3⟩

variable {Self : Type} {ty : UScalarTy} (B : large_engine.base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
/-- The slots, and after them the planes l. -/
def known (g : Grid) (n : ℕ) (l : List (List ℕ)) : Grid :=
  ⟨g.planes + n, g.count, fun c => if c < g.planes then g.val c else (Grid.ofLists g.count l).val (c - g.planes)⟩
include L
theorem draw_loop (g : Grid) (n : ℕ) (src : Source) (x) (e : drawPlanes ρ (bitsOf ρ) g.count n src = some x) (a b count : Usize)
    (ha : a.val = g.planes) (hb : b.val = g.planes + n) (hc : count.val = g.count) (st : mldsa.keccak.Stream) (hs : From st src)
    (y : Planes Self (UScalar ty)) (hy : Holds ρ y (known g n [])) :
    dealer.share_loop0 B ⟨a, b⟩ count st y ⦃ st' y' => From st' x.2 ∧ Holds ρ y' (known g n x.1) ⦄ := by
  have : Fact Words64 := ⟨L.words64⟩
  have cap : g.count < 2 ^ 44 := hy.caps.2
  unfold dealer.share_loop0
  refine index_loop _ (fun k (s : _ × Planes Self (UScalar ty)) => g.planes ≤ k ∧ ∃ z, drawPlanes ρ (bitsOf ρ) g.count (k - g.planes) src = some z ∧
    z.1.length = k - g.planes ∧ From s.1 z.2 ∧ Holds ρ s.2 (known g n z.1)) _ _ _ _ (by omega)
    ⟨ha.ge, ([], src), by rw [ha, Nat.sub_self]; rfl, by simp [ha], hs, hy⟩ ?_ ?_
  · rintro k it it' ⟨s, y⟩ hk e' ⟨h0, z, h1, h2, h3, h4⟩
    obtain ⟨v, s', e1, e2⟩ := drawPlanes_step e (by omega) h1
    simp only [dealer.share_loop0.body, e', bind_tc_ok, L.ring]
    step with LargeEngine.Calls.Planes.plane_mut_spec B y _ h4 k (by show _ < g.planes + n; omega) as ⟨l, back, hl, hb'⟩
    step as ⟨bits, hbits⟩
    step with Base.draw_spec B s z.2 l count bits v s' h3 (by rw [hbits, hc]; exact e1) (by rw [hbits]; cases ρ <;> simp [Width, bitsOf])
      (by omega) (hc ▸ hl.length) as ⟨t, l', ht, hl'⟩
    refine ⟨_, rfl, by omega, _, by rw [show k.val + 1 - g.planes = k.val - g.planes + 1 by omega]; exact e2, by simp; omega, ht,
      (hb' l' _ (hc ▸ hl')).congr_int rfl rfl fun c _ i _ => ?_⟩
    rw [setPlane_val]
    simp only [known, ofLists_val]
    split
    · subst c
      rw [if_neg (by omega), ← h2, ofLists_val, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    · split
      · rfl
      · rw [ofLists_val, ofLists_val]
        rcases Nat.lt_or_ge (c - g.planes) z.1.length with d | d
        · rw [List.getD_append _ _ _ _ d]
        · rw [List.getD_eq_default _ _ d, List.getD_eq_default (z.1 ++ [v]) _ (by simp; omega)]
  · rintro it it' ⟨s, y⟩ e' ⟨-, z, h1, -, h3, h4⟩
    simp only [dealer.share_loop0.body, e', bind_tc_ok]
    rw [hb, Nat.add_sub_cancel_left, e] at h1
    obtain rfl := Option.some.inj h1
    exact (spec_ok _).2 ⟨_, rfl, h3, h4⟩
theorem slots_loop (t : large_engine.points.Terms) (n : Usize) (hn : n.val ≤ 256) :
    dealer.share_loop1 B ⟨0#usize, n⟩ t.n t.f t.slots t.base t.numbers (alloc.vec.Vec.new _) ⦃ r =>
      AreElems ρ r.val ((List.range n.val).map (slotAt ρ)) ⦄ := by
  have := usize_big
  unfold dealer.share_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec Element) => AreElems ρ r.val ((List.range k).map (slotAt ρ))) _ _ _ _ (by simp) .nil ?_ ?_
  · intro k it it' x hk e hx
    have l : x.val.length = k.val := by simpa using hx.length_eq
    simp only [dealer.share_loop1.body, e, bind_tc_ok]
    step with Terms.slot_spec B _ k (by omega) as ⟨a, ha⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, List.range_succ, List.map_append]; exact List.rel_append hx (.cons ha .nil)⟩
  · intro it it' x e hx
    simp only [dealer.share_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
omit L in
theorem holders_loop (n : Usize) : dealer.share_loop2 ⟨0#usize, n⟩ (alloc.vec.Vec.with_capacity Usize n) ⦃ r => nats r.val = List.range n.val ⦄ := by
  unfold dealer.share_loop2
  refine index_loop _ (fun i (x : alloc.vec.Vec Usize) => nats x.val = List.range i) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have l : x.val.length = i.val := by simpa using congrArg List.length hx
    simp only [dealer.share_loop2.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, nats_append, hx, List.range_succ]; rfl⟩
  · intro it it' x e hx
    simp only [dealer.share_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
omit L in
theorem holds_rows {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) {a : ℕ} {w count : Usize} (ha : a + w.val ≤ g.planes)
    (hc : count.val = g.count) {v : alloc.vec.Vec (UScalar ty)}
    (hv : v.val = x.data.val.slice (a * wordsFor ρ g.count) ((a + w.val) * wordsFor ρ g.count)) :
    Holds ρ (⟨w, count, v⟩ : Planes Self _) (g.rows a w.val) := by
  have := Nat.mul_le_mul_right (wordsFor ρ g.count) ha
  have l := h.length
  rw [List.slice, Nat.add_mul, Nat.add_sub_cancel_left] at hv
  rw [Nat.add_mul] at this
  refine ⟨rfl, hc, ⟨by have := h.caps.1; show w.val < _; omega, h.caps.2⟩, by simp [hv]; omega, fun c hc => ?_⟩
  have := succ_mul_le (n := wordsFor ρ g.count) (show c < w.val from hc)
  have e := h.plane (a + c) (by have : c < w.val := hc; omega)
  rwa [rows_count, hv, List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop, ← Nat.add_mul]
theorem parts_loop (p : Profile) (hn : p.terms.n.val ≤ 100) (a count w words : Usize) (x y : Planes Self (UScalar ty)) (g h : Grid)
    (hx : Holds ρ x g) (hy : Holds ρ y h) (hw : w.val ≤ 8) (c1 : count.val = g.count) (c2 : h.count = g.count) (c3 : words.val = wordsFor ρ g.count)
    (p1 : a.val + p.terms.f.val * w.val ≤ g.planes) (p2 : (p.terms.n.val - p.terms.f.val) * w.val ≤ h.planes) :
    dealer.share_loop3 B p ⟨0#usize, p.terms.n⟩ a count w words (alloc.vec.Vec.with_capacity _ p.terms.n) x y ⦃ r =>
      List.Forall₂ (Holds ρ) r.val ((List.range p.terms.n.val).map fun j =>
        if j < p.terms.f.val then g.rows (a.val + j * w.val) w.val else h.rows ((j - p.terms.f.val) * w.val) w.val) ⦄ := by
  have := max64 L.words64
  have := hx.caps
  have := hy.caps
  unfold dealer.share_loop3
  refine index_loop _ (fun k (r : alloc.vec.Vec (Planes Self (UScalar ty))) => List.Forall₂ (Holds ρ) r.val ((List.range k).map fun j =>
    if j < p.terms.f.val then g.rows (a.val + j * w.val) w.val else h.rows ((j - p.terms.f.val) * w.val) w.val)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro k it it' o hk e ho
    have l : o.val.length = k.val := by simpa using ho.length_eq
    simp only [dealer.share_loop3.body, e, bind_tc_ok]
    apply spec_bind (Pₘ := fun z : Planes Self (UScalar ty) × Usize => ∃ u, Holds ρ z.1 u ∧ u.count = g.count ∧ z.2.val + w.val ≤ u.planes ∧
      u.rows z.2.val w.val = if k.val < p.terms.f.val then g.rows (a.val + k.val * w.val) w.val else h.rows ((k.val - p.terms.f.val) * w.val) w.val)
    · split
      · have c : k.val < p.terms.f.val := by scalar_tac
        have := succ_mul_le (n := w.val) c
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        exact ⟨g, hx, rfl, by omega, by rw [if_pos c, hj, hi]⟩
      · have c : ¬ k.val < p.terms.f.val := by scalar_tac
        have := succ_mul_le (n := w.val) (show k.val - p.terms.f.val < p.terms.n.val - p.terms.f.val by omega)
        step as ⟨i, hi⟩
        rw [← hi] at this
        step as ⟨j, hj⟩
        exact ⟨h, hy, c2, by omega, by rw [if_neg c, hj, hi]⟩
    rintro ⟨z, i⟩ ⟨u, u1, u2, u3, u4⟩
    dsimp only at u1 u3 u4 ⊢
    have := u1.small
    have len := u1.length
    rw [u2, ← c3] at len
    have b := Nat.mul_le_mul_right words.val u3
    have b' := Nat.mul_le_mul_right words.val (Nat.le_add_right i.val w.val)
    have := u1.caps
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [← h3] at b b'
    step as ⟨i4, h4⟩
    step as ⟨s, hs, _⟩
    step with Base.to_vec_spec B as ⟨v, hv⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', List.range_succ, List.map_append, List.map_singleton, ← u4]
    exact List.rel_append ho (.cons (holds_rows u1 u3 (c1.trans u2.symm) (by rw [hv, hs, h4, h3, h2, c3, u2])) .nil)
  · intro it it' o e ho
    simp only [dealer.share_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem share_spec (e : ρ ≠ .Huge) (p : Profile) (hp : Seated p) (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
    (k : ℕ) (hk : k ≤ 17) (hg : g.planes = k * coords ρ) (st : mldsa.keccak.Stream) (src : Source) (hs : From st src) (y)
    (hy : shared ρ p g src = some y) : dealer.share B p x st ⦃ r st' => List.Forall₂ (Holds ρ) r.val y.1 ∧ From st' y.2 ⦄ := by
  have : Fact Words64 := ⟨L.words64⟩
  have := max64 L.words64
  have sz := hp.sizes
  have w1 := coords_pos ρ
  have w8 := coords_le ρ
  have caps := hx.caps
  have := Nat.mul_le_mul hk w8
  have fw : p.terms.f.val * coords ρ ≤ 33 * 8 := Nat.mul_le_mul (by omega) w8
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  have pl := hx.planes
  have ct := hx.count
  unfold dealer.share
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step with LargeEngine.Calls.Planes.words_spec B x g hx as ⟨words, hwords⟩
  rw [← hw] at fw
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with LargeEngine.Calls.Planes.new_spec B i1 x.count (by omega) (by omega) as ⟨z0, hz0⟩
  have l0 := hz0.length
  have lx := hx.length
  simp only [zero_planes, zero_count, ct, hi1, pl, Nat.add_mul] at l0
  step as ⟨s1, back, g1, g2, g3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s1 x.data.deref (by simpa using g2) as ⟨s3, g4⟩
  have first : Holds ρ ({ z0 with data := back s3 } : Planes Self _) (known g (p.terms.f.val * coords ρ) []) := by
    have ed : (back s3).val = z0.data.val.setSlice! 0 x.data.val := by rw [g3, g4, deref_val]
    refine holds_of_see (by rw [← hw]; exact hz0.planes.trans (by rw [zero_planes, hi1, hi, pl]; rfl)) (hz0.count.trans ct)
      ⟨by show g.planes + _ < _; rw [← hw]; omega, caps.2⟩ (by simp [ed, l0, known, Nat.add_mul, hi, hw]) (ed ▸ hz0.reduced.setSlice hx.reduced _)
      fun c hc j hj => ?_
    have hj : j < per ρ * wordsFor ρ g.count := hj
    show see ρ (back s3).val (c * (per ρ * wordsFor ρ g.count) + j) = if j < g.count then _ else 0
    rw [ed, see_setSlice _ _ (by omega), Nat.mul_zero, Nat.zero_add, Nat.sub_zero, lx, Nat.mul_left_comm (per ρ) g.planes]
    by_cases d : c < g.planes
    · rw [if_pos ⟨Nat.zero_le _, index_lt d hj⟩, hx.see d hj]; simp [known, d]
    · have := Nat.mul_le_mul_right (per ρ * wordsFor ρ g.count) (not_lt.1 d)
      have u := hz0.see (c := c) (i := j) (by rw [zero_planes, hi1, hi, pl, hw]; exact hc) (by rw [zero_count, ct]; exact hj)
      rw [zero_count, ct] at u
      rw [if_neg (by omega), u]; simp [known, d]
  step with draw_loop B g _ src z hz x.planes z0.planes x.count pl (first.planes) ct st hs _ first as ⟨s4, kn, hs4, hkn⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = k := by rw [h3, pl, hg, hw, Nat.mul_div_cancel _ w1]
  step with slots_loop B p.terms i3 (by omega) as ⟨nodes, hnodes⟩
  step with holders_loop as ⟨hold, hhold⟩
  have lh : hold.val.length = p.terms.n.val := by simpa using congrArg List.length hhold
  have inside : ∀ l ∈ hold.val, l.val < p.terms.n.val := fun l hl => List.mem_range.1 (hhold ▸ List.mem_map_of_mem hl)
  have : p.terms.f.val ≤ hold.length := by show _ ≤ hold.val.length; omega
  step as ⟨s5, h5, _⟩
  have e5 : nats s5.val = List.range p.terms.f.val := by
    rw [h5, List.slice, List.drop_zero, Nat.sub_zero, nats, List.map_take, ← nats, hhold, List.take_range, min_eq_left (by omega)]
  step with View.nodes_spec B p hp s5 (fun l hl => inside l (List.mem_of_mem_drop (List.mem_of_mem_take (h5 ▸ hl)))) as ⟨v1, hv1⟩
  have ln := elems_length hnodes
  have l1 := elems_length hv1
  simp only [e5, List.length_map, List.length_range] at ln l1
  step with extend_spec' (core.clone.CloneArray 8#usize core.clone.CloneU64) (fun x => by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x fun _ _ => rfl)
    exact e) nodes v1.deref (by simp; omega) as ⟨all, hall⟩
  step as ⟨s8, h8, _⟩
  have e8 : nats s8.val = List.range' p.terms.f.val (p.terms.n.val - p.terms.f.val) := by
    rw [h8, nats, List.map_drop, ← nats, hhold, List.range_eq_range', List.drop_range']; simp
  step with View.nodes_spec B p hp s8 (fun l hl => inside l (List.mem_of_mem_drop (h8 ▸ hl))) as ⟨v2, hv2⟩
  rw [e5] at hv1
  rw [e8] at hv2
  have both : AreElems ρ all.deref.val ((List.range (g.planes / coords ρ)).map (slotAt ρ) ++ (List.range p.terms.f.val).map (pointAt p.terms ρ)) := by
    rw [deref_val, hall, deref_val, hg, Nat.mul_div_cancel _ w1, ← h3]; exact List.rel_append hnodes hv1
  have lb := elems_length both
  generalize (List.range (g.planes / coords ρ)).map (slotAt ρ) ++ (List.range p.terms.f.val).map (pointAt p.terms ρ) = N at both lb ⊢
  have la : all.val.length = k + p.terms.f.val := by simp [hall]; omega
  rw [deref_val, la] at lb
  step with points.lagrange_spec B e all.deref v2.deref N _ both (deref_val v2 ▸ hv2) (by omega) (by simp; omega) as ⟨ws, hws⟩
  have lw := weightTable_length N ((List.range' p.terms.f.val (p.terms.n.val - p.terms.f.val)).map (pointAt p.terms ρ))
  have cols : all.len.val = N.length := by simp; omega
  have rows : (weightTable N ((List.range' p.terms.f.val (p.terms.n.val - p.terms.f.val)).map (pointAt p.terms ρ))).length / N.length =
      p.terms.n.val - p.terms.f.val := by rw [lw, Nat.mul_div_cancel _ (by omega)]; simp
  step with points.expand_spec B e ws.deref all.len _ (deref_val ws ▸ hws) (by omega) (by omega) (by rw [lw, cols]; exact Dvd.intro_left _ rfl)
    (by rw [cols, rows]; omega) as ⟨m, hm, _⟩
  rw [cols] at hm
  step with Matrix.times_spec B m _ hm kn _ hkn (by simp [known, ← lb, hg, Nat.add_mul]) as ⟨rest, hrest⟩
  step with parts_loop B p sz.2.1 x.planes x.count w words kn rest _ _ hkn hrest (by omega) ct rfl hwords (by simp [known, pl, hw])
    (by simp only [times_planes, expand_rows, rows, hw, le_refl]) as ⟨out, hout⟩
  refine ⟨?_, hs4⟩
  convert hout using 3 with j
  rw [hw]
  refine if_congr Iff.rfl ?_ rfl
  simp only [Grid.rows, known, pl]
  congr 1
  funext c
  rw [if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]

end Proof.Dealer
end Refine.FrazilLarge

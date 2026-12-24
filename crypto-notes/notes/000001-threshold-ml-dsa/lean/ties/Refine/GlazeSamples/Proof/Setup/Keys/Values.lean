import Refine.GlazeSamples.Proof.Setup.Keys.Small
import Refine.GlazeSamples.Proof.Bytes
import Refine.GlazeLasting.Proof.Setup.Rows.Own
/-! # The values, the own secret and the listed samples -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Keys.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (Runs strs text)
open GlazeJoined (cut)
open GlazeLasting (IsPrefix)
open GlazeLasting.Setup (Ask)
open GlazeLasting.Setup.Turns (back_val clone32 copied copy_ok filled slice_range vec_mut zd zm zn)
open GlazeLasting.Trees (Grown IsNames title)
open MoulinUnaided.Ring (big big_sub wrap_eq)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Tags (All Holds all_replicate columns_eq room sec_deref sec_mut sec_new)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 mul32 sub32)
open _root_.Refine.GlazeSamples.Tie (Residues)
open GlazeLasting (AreZ DrawsIs IsChain IsZ PairsIs Spells ZQ)
open GlazeLasting.Draws (chain near stream)
open _root_.Refine.MoulinUnaided (secret_push secret_extend Stores RowsOf)
open glaze_lasting (zq.Zq)

theorem said (l : String) (h : l ∈ ["g", "mu", "os", "mask", "er", "root", "dt", "glaze-lasting/mask-pad"]) : Spells (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem next {α γ β : Type} {x : Result α} {f : α → Result γ} {s : Option β} {R : γ → β → Prop} {Q : α → Prop} (h : x ⦃ Q ⦄) (k : ∀ a, Q a → Runs (f a) s R) :
    Runs (x >>= f) s R := Glaze.Runs.step (spec_mono h k)
theorem tail_mut {T : Type} (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ x => x.1.val = v.val.drop a.val ∧
      ∀ s' : Slice T, s'.val.length = v.val.length - a.val → (x.2 s').val = v.val.take a.val ++ s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := eb s'
  have m : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  rw [this]
  simp only [List.setSlice!, m, List.take_length]
  rw [List.drop_of_length_le (by omega), List.append_nil]
theorem read_part (f) {a n N : ℕ} (h : a + n ≤ N) : ((Mldsa.read f 0 N).drop a).take n = Mldsa.read f a n :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun k _ _ => by simp [Mldsa.read]
theorem samples_length (n v) : (Packed.samples n v).length = (n * v.length + 7) / 8 := by simp [Packed.samples, le]
theorem chain_length [moulin_core.Ext] (key l k n last count) : (chain key l k n last count).length = count := by simp [chain]
theorem chained {v : List I192} {l : List ℤ} (h : v.map big = l) : Tags.Bigs v l.length (l[·]!) :=
  ⟨by simp [← h], fun i hi => by simp [← h, hi]⟩
variable [X : Ext] [A : GlazeLasting.Arith.Laws] [S : GlazeLasting.Streams.Laws] [D : GlazeLasting.Streams.Wide]
theorem near_loop {R first} {M : RowsOf 1 8204} (hS : Stores R first M) (g : alloc.vec.Vec I192) {y : List ℤ} (hg : g.val.map big = y) (lg : y.length = 12)
    (small : ∀ x ∈ g.val, |big x| < 2 ^ 190) (n : Usize) (hn : n.val = 8192) (v : alloc.vec.Vec zq.Zq) {u} (hv : AreZ v.val u) (lu : u.length = 8192) :
    setup.keys.values_loop ⟨0#usize, params.TIE_LANES⟩ R g n v ⦃ r => AreZ (show alloc.vec.Vec zq.Zq from r).val
      (u ++ listOf 12 fun l => (near y[l]! (M.mask 0 (.ofNat _ (8192 + l))) : ZQ)) ⦄ := by
  have t := Shape.Own.tie_lanes_val; have := room
  have lg' : g.val.length = 12 := by rw [← lg, ← hg, List.length_map]
  unfold setup.keys.values_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (u ++ listOf k fun l => (near y[l]! (M.mask 0 (.ofNat _ (8192 + l))) : ZQ))) _ _ _ _ (by simp)
    (by simpa [listOf] using hv) ?_ ?_
  · intro l it it' r hl e hr
    have lr : r.val.length = 8192 + l.val := by rw [hr.length]; simp [listOf, lu]
    simp only [setup.keys.values_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref]
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    refine spec_bind (MoulinUnaided.rows_mask hS (r := 0#usize) (k := i) (by decide) (by omega)) fun f hf => ?_
    refine spec_bind (S.near x hf (small _ (hx ▸ List.getElem_mem _))) fun w hw => spec_bind (A.from_big w) fun z hz => ?_
    refine spec_bind (secret_push _ r z (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', listOf, List.range_succ, List.map_append, ← List.append_assoc]
    refine hr.push (hz.congr ?_)
    have ei : (⟨i.val, by omega⟩ : Fin 8204) = .ofNat _ (8192 + l.val) := Fin.ext (by simp; omega)
    dsimp only
    rw [hw, ← hg, getElem!_pos (g.val.map big) _ (by simp; omega), List.getElem_map, ← hx, ei, show (⟨(0#usize).val, by decide⟩ : Fin 1) = 0 from rfl]
  · intro it it' r e hr
    simp only [setup.keys.values_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, t ▸ hr⟩
theorem values_runs {p π d key v R first} {M : RowsOf 1 8204} (dg) (tied : Slice zq.Zq) (hp : PairsIs p π) (hd : DrawsIs d key) (ht : AreZ tied.val v) (lv : v.length = 8192)
    (hS : Stores R first M) : Runs (setup.keys.values p d dg tied R) (Keys.values π key (bytes dg.val) v fun l => M.mask 0 (.ofNat _ (8192 + l))) fun r y =>
      AreZ r.val y ∧ y.length = 8207 := by
  have t := Shape.Own.tie_lanes_val; have := room; have lt := ht.length; have two := Tie.Weighing.tossed2
  have ch : IsChain params.TIE 18 0 := by unfold params.TIE; exact ⟨rfl, MoulinUnaided.Ring.big_zero, by omega, by positivity⟩
  have ln : tied.len.val = 8192 := by simp [lt, lv]
  unfold setup.keys.values Keys.values
  simp only [sec_new, sec_mut, sec_deref, bind_tc_ok, uncurry_apply_pair, lift]
  refine Glaze.Runs.step (spec_mono (D.chain 0#usize params.TIE_LANES hd (said "g" (by simp)) ch (by omega)) fun g ⟨g1, g2⟩ => Glaze.Runs.step ?_)
  rw [t] at g1
  step as ⟨i, hi⟩
  refine Glaze.Runs.step ?_
  step as ⟨i1, h1⟩
  refine Glaze.Runs.step ?_
  step as ⟨i2, h2⟩
  refine Glaze.Runs.step (spec_mono (secret_extend _ (fun _ => rfl) _ tied (by simp [with_capacity_val])) fun o1 e1 => Glaze.Runs.step (spec_mono
    (near_loop hS g g1 (chain_length ..) (fun x hx => (g2 x hx).trans_lt (by decide +kernel)) _ ln o1 (u := v) (by rw [e1, with_capacity_val]; exact ht) lv) fun o2 e2 => ?_))
  rw [show (0#usize).val = 0 from rfl] at e2
  generalize hu : (v ++ listOf 12 _) = u at e2 ⊢
  have lu : u.length = 8204 := by rw [← hu]; simp [listOf, lv]
  have l2 : (alloc.vec.Vec.val o2).length = u.length := e2.length
  refine Glaze.Runs.step (spec_mono (secret_push _ o2 _ (by omega)) fun o3 e3 => Glaze.Runs.step ?_)
  step as ⟨i3, h3⟩
  have e4 : i3.val = (alloc.vec.Vec.val o2).length := by omega
  refine next (tail_mut o3 i3 (by rw [e3, e4]; simp)) ?_
  rintro ⟨s, back⟩ ⟨s1, s2⟩
  simp only [e3, e4, List.drop_left, List.take_left, List.length_append, List.length_singleton, Nat.add_sub_cancel_left] at s1 s2
  refine Glaze.Runs.bind (GlazeLasting.Setup.Rows.pad_on dg s hp (said _ (by simp)) (v := [0]) (s1 ▸ .cons A.zero .nil) (by simp)) fun m y _ ⟨m1, m2⟩ => ?_
  have U := S.uniform_q 0#usize params.TOSSED hd (said "mu" (by simp))
  rw [two] at U
  refine Glaze.Runs.bind U fun q z _ ⟨q1, q2⟩ => ?_
  have b := s2 m (m1.length.trans m2)
  have lm : m.val.length = 1 := m1.length.trans m2
  have lq := q1.length
  refine Glaze.Runs.some (spec_mono (secret_extend _ (fun _ => rfl) _ _ (by rw [b, deref_val]; simp; omega)) fun r e => ⟨?_, by simp at m2; simp [lu, m2, q2]⟩)
  rw [e, b, deref_val]; exact List.rel_append (List.rel_append e2 m1) q1
omit X A S D in
theorem listed {v : List I192} {n f} (h : Tags.Bigs v n f) : Bigs v (listOf n f) :=
  List.ext_getElem (by simp [listOf, h.1]) fun i h1 h2 => by simpa [listOf] using h.2 i (by simpa using h1)
omit X A S D in
theorem unlisted {v : List I192} {n} {f : ℕ → ℤ} (h : Bigs v ((List.range n).map f)) : Tags.Bigs v n f :=
  ⟨by simpa using congrArg List.length h, fun i hi => by
    have := List.getElem_of_eq h (i := i) (by simpa using hi)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this⟩
omit X A S D in
theorem table_lt (V n p x i) : 0 ≤ Inner.table V n p x i ∧ Inner.table V n p x i < Q2 := ⟨Int.emod_nonneg _ q2_pos.1.ne', Int.emod_lt_of_pos _ q2_pos.1⟩
omit A S D in
theorem secret_loop (g : alloc.vec.Vec I192) {y : List ℤ} (hg : g.val.map big = y) (n : Usize) (lg : y.length = n.val) (small : ∀ x ∈ g.val, |big x| ≤ 155)
    (v : alloc.vec.Vec I32) (lv : v.val.length = n.val) :
    setup.keys.Own.new_loop0 ⟨0#usize, n⟩ g v ⦃ r => All (show alloc.vec.Vec I32 from r).val n.val fun i z => z.val = y[i]! ⦄ := by
  have b := chained hg
  have := b.1
  unfold setup.keys.Own.new_loop0
  refine fill_loop _ n v _ lv ?_ fun it it' v e => by simp only [setup.keys.Own.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  intro i it it' v hi e lv
  simp only [setup.keys.Own.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, sec_mut, sec_deref]
  step as ⟨x, hx⟩
  have s := abs_le.1 (small x (hx ▸ List.getElem_mem _))
  refine spec_bind (MoulinUnaided.Ring.low_i64_spec x) fun z hz => spec_bind (put_at' v i (by omega)) fun ⟨_, back⟩ q => (spec_ok _).2 ⟨_, _, rfl, q _, ?_⟩
  rw [Int.bmod_eq_of_le (by omega) (by omega)] at hz
  rw [IScalar.cast_val_eq, hz, show y[i.val]! = big x from (hx ▸ b.2 i.val (by omega)).symm]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
variable [W : Wide.Laws] [P : Packed.Laws] [L : Leaves.Laws] [I : Inner.Laws]
omit A S D W P I in
theorem masks_loop (z : zeroize.Zeroizing (Std.Array U8 192#usize)) {f} (hz : bytes z.val.val = Mldsa.read f 0 192) (v : alloc.vec.Vec I192) (lv : v.val.length = 4) :
    setup.keys.Own.new_loop1 ⟨0#usize, 4#usize⟩ v z ⦃ r => All (show alloc.vec.Vec I192 from r).val 4 fun m x => big x = (number (Mldsa.read f (48 * m) 48) : ℤ) % Q2 ⦄ := by
  have b : setup.leaves.BEHIND.val = 48 := by simp [setup.leaves.BEHIND]
  have := room
  unfold setup.keys.Own.new_loop1
  refine fill_loop _ 4#usize v _ lv ?_ fun it it' v e => by simp only [setup.keys.Own.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  intro m it it' v hm e lv
  have hm : m.val < 4 := hm
  simp only [setup.keys.Own.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, sec_mut, zd]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  rw [b] at hi h2
  step as ⟨s, s1, s2⟩
  refine spec_bind (L.residue s (by omega)) fun x hx => spec_bind (put_at' v m (by simpa [lv] using hm)) fun ⟨_, back⟩ q => (spec_ok _).2 ⟨_, _, rfl, q _, hx.trans ?_⟩
  rw [s1, List.slice, bytes_take, bytes_drop, to_slice_val, hz, show i2.val - i.val = 48 by omega, List.take_take, min_self, hi,
    read_part f (by omega)]
theorem own_runs {s a d key v} (sid) (j : Usize) (x : alloc.vec.Vec zq.Zq) (hs : ShapeIs s a) (hd : DrawsIs d key) (hx : AreZ x.val v) (lv : v.length = 8207) :
    Runs (setup.keys.Own.new s sid j d x) (own (bytes sid.val) j.val key v) fun r y => OwnIs r.1 y.1 ∧ text r.2 = y.2 ∧ y.2.length = 151830 := by
  have := room; have M := W.onQ
  have ch : IsChain params.OWN 1 0 := by unfold params.OWN; exact ⟨rfl, MoulinUnaided.Ring.big_zero, by omega, by positivity⟩
  have lx : x.len.val = 8207 := hx.length.trans lv
  obtain ⟨n, en, hn⟩ := spec_imp_exists Shape.Own.long_spec
  unfold setup.keys.Own.new own
  simp only [hs.1, en, lanes_eq, sec_new, sec_deref, bind_tc_ok, uncurry_apply_pair, lift, zn, zm, ct.open_slice, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, Array.to_slice_mut]
  refine next (D.chain 0#usize n hd (said "os" (by simp)) ch (by omega)) fun g ⟨g1, g2⟩ => next (alloc.vec.from_elem_spec _ _ _ rfl) fun v0 ⟨_, l0⟩ =>
    next (alloc.vec.from_elem_spec _ _ _ rfl) fun v1 ⟨_, l1⟩ => ?_
  have g2 : ∀ x ∈ g.val, |big x| ≤ 155 := fun x m => (g2 x m).trans (by decide)
  refine next (secret_loop g g1 n (chain_length ..) g2 v0 l0) fun os ho => next (S.bytes 0#usize _ hd (said "mask" (by simp))) fun b ⟨b1, b2⟩ => ?_
  have l192 : (Array.repeat 192#usize 0#u8).to_slice.length = 192 := by rw [Slice.length, to_slice_val, Array.repeat_val, List.length_replicate]; rfl
  rw [l192] at b1 b2
  refine next (masks_loop ⟨_⟩ ((congrArg bytes (Glaze.back_val (Array.repeat 192#usize 0#u8) b b1)).trans b2) v1 l1) fun ms hm => ?_
  rw [hn, show (0#usize).val = 0 from rfl] at ho g1
  generalize hy : chain key "os" 0 1 0 9984 = y at ho g1 ⊢
  have small (i : ℕ) (hi : i < 9984) : |(y[i]! : ℤ)| ≤ 155 := by
    have c := chained g1
    have : i < g.val.length := by rw [c.1, ← hy, chain_length]; exact hi
    rw [show y[i]! = big g.val[i] from (c.2 i this).symm]; exact g2 _ (List.getElem_mem this)
  refine Glaze.Runs.map (vectors_runs hs sid j) fun u V _ hV => spec_bind Params.Own.numbers.2.2.2.2.2.2.2.2.2.1 fun c ⟨c1, c2⟩ => ?_
  refine spec_bind (D.chain 0#usize _ hd (said "er" (by simp)) (n := 6) (last := 70400) ⟨c1, c2, by omega, by norm_num⟩ (by omega)) fun e ⟨e1, e2⟩ =>
    spec_bind (all_spec hV) fun p hp => spec_bind (hV.2 _ _ 1 (y[·]!) (hp ▸ within) ⟨by rw [deref_val]; exact ho, by omega, fun i hi => (small i hi).trans (by norm_num)⟩)
    fun t ht => ?_
  rw [hp, places_all, one_mul] at ht
  rw [lx, show (0#usize).val = 0 from rfl] at e1
  generalize he : chain key "er" 0 6 70400 8207 = er at e1 ⊢
  have le : er.length = 8207 := he ▸ chain_length ..
  refine spec_bind (P.commit modQ onQ IsZ _ _ _ (listOf 8207 (Inner.table V 39 all (y[·]!))) er v (by rw [deref_val]; exact listed ht) (by rw [deref_val]; exact e1) (by rw [deref_val]; exact hx)
    (by simp [listOf, lv]) (le.trans lv.symm) fun z m => ?_) fun sent ⟨s1, s2⟩ => ?_
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
      have := table_lt V 39 all (y[·]!) i; have := q2_pos
      rw [abs_lt]; constructor <;> linarith [show (2 : ℤ) ^ 176 < 2 ^ 188 by norm_num]
    · obtain ⟨w, m', rfl⟩ := List.mem_map.1 (e1 ▸ m)
      exact (e2 w m').trans_lt (by decide +kernel)
  have same : ∀ i ∈ List.range 8207, Packed.committed onQ (listOf 8207 (Inner.table V 39 all (y[·]!)))[i]! v[i]! er[i]! =
      Packed.committed onQ (Inner.table V 39 all (y[·]!) i) v[i]! er[i]! := fun i m => by
    rw [getElem!_pos (listOf _ _) i (by simpa [listOf] using m)]; simp only [listOf, List.getElem_map, List.getElem_range]
  rw [show List.length (α := ZMod onQ.p) v = 8207 from lv, List.map_congr_left same, List.map_map] at s1 s2
  have fit (i : ℕ) := Packed.claim.2.2 onQ (.inr rfl) (Inner.table V 39 all (y[·]!) i) v[i]! er[i]!
  generalize hc : (fun i : ℕ => Packed.committed onQ (Inner.table V 39 all (y[·]!) i) v[i]! er[i]!) = C at s1 s2
  simp only [fun i => congrFun hc i] at fit ⊢
  refine spec_bind (P.size modQ onQ IsZ _ (by omega)) fun _ _ => spec_mono (spec_bind (P.pack modQ onQ IsZ _ _ (listOf 8207 fun i => (C i).1.toNat) ?_ ?_ ?_
    (by simp [with_capacity_val])) fun r hr => (spec_ok _).2 ⟨⟨⟨⟨ho, fun i hi => (small i hi).trans (by norm_num)⟩, fun i hi => ?_⟩, ⟨hm, fun _ _ =>
      ⟨Int.emod_nonneg _ q2_pos.1.ne', Int.emod_lt_of_pos _ q2_pos.1⟩⟩, ⟨lx, fun i hi => ?_⟩, ⟨unlisted s2, fun i _ => ?_⟩, hV⟩, ?_, ?_⟩) fun _ h => h
  · rw [deref_val, Packed.Hold, listOf, List.map_map, show Bigs _ _ = (_ = _) from rfl, s1]
    exact List.map_congr_left fun i _ => (Int.toNat_of_nonneg (fit i).1).symm
  · intro z m
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    have := fit i
    exact (Int.toNat_lt this.1).2 (by exact_mod_cast this.2.1)
  · have := congrArg List.length s1
    simp only [List.length_map, List.length_range] at this
    simp only [Slice.length, deref_val]; omega
  · have := abs_le.1 (small i hi); dsimp only; omega
  · show IsZ x.val[i] v[i]!
    rw [getElem!_pos v i (hx.length ▸ hi)]; exact (List.forall₂_iff_get.1 hx).2 i hi _
  · have := fit i
    rw [show onQ.cut - 1 = 27 from rfl] at this
    rw [abs_lt]; constructor <;> linarith [this.2.2.1, this.2.2.2, show (2 : ℤ) ^ 27 < 2 ^ 150 by norm_num]
  · rw [text, hr, with_capacity_val, show onQ.bits = 148 from rfl]; exact List.nil_append _
  · rw [samples_length, listOf, List.length_map, List.length_range]

end Refine.GlazeSamples.Keys.Own

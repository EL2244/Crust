import Refine.GlazeSamples.Statement.SetupKeys
import Refine.GlazeSamples.Proof.Tags.Base
import Refine.GlazeSamples.Proof.Leaves
import Refine.GlazeSamples.Proof.Shape.Counts
import Refine.GlazeSamples.Proof.Tie.Weights
import Refine.GlazeLasting.Proof.Setup.Transfers.Chunks
/-! # The small calls of step 6 -/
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

/-- A loop that writes each place of a list once. -/
theorem fill_loop {α : Type} (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (n : Usize) (v₀ : alloc.vec.Vec α)
    (P : ℕ → α → Prop) (h0 : v₀.val.length = n.val)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec α), i.val < n.val → nextOf it = ok (some i, it') → v.val.length = n.val →
      body (it, v) ⦃ r => ∃ v' a, r = cont (it', v') ∧ v'.val = v.val.set i.val a ∧ P i.val a ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (done v)) : loop body (⟨0#usize, n⟩, v₀) ⦃ r => All r.val n.val P ⦄ := by
  refine index_loop body (fun k v => All v.val n.val fun i a => i < k → P i a) _ _ _ _ (by simp) ⟨h0, by simp⟩ ?_ ?_
  · intro i it it' v hi e h
    refine spec_mono (hs i it it' v hi e h.1) ?_
    rintro _ ⟨v', a, rfl, e', p⟩
    exact ⟨_, rfl, e' ▸ h.set (fun _ => p) fun j _ ne y q lt => q (by omega)⟩
  · intro it it' v e h
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, h.mono fun i hi y q => q hi⟩
theorem put_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => ∀ x, (y.2 x).val = v.val.set i.val x ⦄ := by
  step as ⟨x, e, hb⟩
  simp [hb]
theorem put_at' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ y => ∀ x, (y.2 x).val = v.val.set i.val x ⦄ := by simpa using put_at v i hi
theorem lanes_eq : params.OWN_LANES = 4#usize := by unfold params.OWN_LANES; rfl
theorem q2_pos : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 176 := Tie.Weighing.q2_lt
theorem depth_le (t) : 5 ≤ depth t ∧ depth t ≤ 6 := by unfold depth; split <;> omega
theorem least_le (t) : -32 ≤ least t ∧ least t ≤ 0 := by unfold least; split <;> omega

theorem depths_spec : params.Form.impl.depths params.Form.SAMPLES ⦃ a => ∀ t : Usize, t.val < 2 → Array.index_usize a t ⦃ b => b.val = depth t.val ⦄ ⦄ := by
  refine spec_mono Params.Own.formed.2.2.2.1 fun a h t ht => ?_
  step as ⟨b, hb⟩
  have := congrArg (·[t.val]!) h
  have l : t.val < a.val.length := by simpa using ht
  simp only [nats, getElem!_pos (a.val.map _) t.val (by simpa using ht), List.getElem_map] at this
  rw [hb, this]
  obtain e | e : t.val = 0 ∨ t.val = 1 := by omega
  all_goals rw [e]; rfl
theorem uses_spec (t : Usize) (ht : t.val < 2) : Array.index_usize setup.keys.USES t ⦃ u => u.val = use t.val ⦄ := by
  step as ⟨u, hu⟩
  obtain e | e : t.val = 0 ∨ t.val = 1 := by omega
  all_goals simp [hu, setup.keys.USES, e, use, Array.make]
theorem name_spec (c b : Usize) (y : U64) (hc : c.val < 256) (hb : b.val < 256) (hy : y.val < 2 ^ 40) :
    setup.keys.name c b y ⦃ r => r.val = title c.val b.val y.val ⦄ := by
  unfold setup.keys.name title
  simp only [lift, bind_tc_ok]
  step as ⟨i2, h2⟩; step as ⟨i4, h4⟩
  have e1 : (UScalar.cast .U64 c).val = c.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have e2 : (UScalar.cast .U64 b).val = b.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have f2 : i2.val = b.val * 2 ^ 8 := by rw [h2, e2, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  have f4 : i4.val = y.val * 2 ^ 16 := by rw [h4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  rw [UScalar.val_or, UScalar.val_or, e1, f2, f4, Nat.or_comm c.val, MoulinUnaided.Ring.or_add (by omega), Nat.or_comm, MoulinUnaided.Ring.or_add (by omega)]
  omega
theorem one_shl (i : ℕ) (h : i < 31) : ∀ (x : I32), x.val = Int.bmod ((1#i32).val <<< i) I32.size → x.val = 2 ^ i := fun x e => by
  have : (2 : ℤ) ^ i ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p : (0 : ℤ) < 2 ^ i := by positivity
  rw [e, show (1#i32).val = 1 from rfl, Int.shiftLeft_eq, one_mul]
  exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits]; omega) (by simp [I32.size, I32.numBits]; omega)
variable {s : setup.shape.Shape} {a : Ask}
theorem offset_spec (hs : s.form = params.Form.SAMPLES) (t : Usize) : setup.keys.offset s t ⦃ r => r.val = -least t.val ⦄ := by
  unfold setup.keys.offset least
  split
  · rw [hs, if_pos (by scalar_tac)]
    refine spec_bind depths_spec fun d hd => spec_bind (hd 0#usize (by simp)) fun b hb => ?_
    have : b.val = 6 := hb
    step as ⟨i, hi⟩; step as ⟨r, hr⟩
    rw [one_shl i.val (by omega) r hr, show i.val = 5 by omega]; rfl
  · rw [if_neg (by scalar_tac)]; simp
theorem outside_spec (x : I32) (bits : U32) (hb : 1 ≤ bits.val ∧ bits.val ≤ 24) (hx : |x.val| ≤ 2 ^ 30) :
    setup.keys.outside x bits ⦃ r => r.val = 0 ↔ -2 ^ (bits.val - 1) ≤ x.val ∧ x.val < 2 ^ (bits.val - 1) ⦄ := by
  unfold setup.keys.outside
  step as ⟨i, hi⟩; step as ⟨h, hh⟩
  have e := one_shl i.val (by omega) h hh
  rw [hi] at e
  have le : (2 : ℤ) ^ (bits.val - 1) ≤ 2 ^ 23 := pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : (0 : ℤ) < 2 ^ (bits.val - 1) := by positivity
  have two : (2 : ℤ) ^ bits.val = 2 * 2 ^ (bits.val - 1) := by rw [← pow_succ']; congr 1; omega
  rw [abs_le] at hx
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  have c : ((IScalar.hcast .U32 (core.num.I32.wrapping_add x h)).val : ℤ) = (x.val + h.val) % 2 ^ 32 := by
    rw [← add32 x h (by rw [abs_lt]; omega), IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  rw [hr, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), ← Nat.cast_lt (α := ℤ), c, Nat.cast_pow, Nat.cast_ofNat, two, e]
  omega
theorem passing_spec (x : Slice I32) (bits : U32) {n f} (hb : 1 ≤ bits.val ∧ bits.val ≤ 24) (h : Holds (·.val = ·) x.val n f) (hx : ∀ i < n, |f i| ≤ 2 ^ 30) :
    setup.keys.passing x bits ⦃ r => r.val = 0 ↔ Fit bits.val n f ⦄ := by
  unfold setup.keys.passing setup.keys.passing_loop
  have l : x.len.val = n := h.1
  refine spec_bind (index_loop _ (fun k (o : U32) => o.val = 0 ↔ Fit bits.val k f) (fun o => o.val = 0 ↔ Fit bits.val n f) _ _ _ (by simp) (by simp [Fit]) ?_ ?_)
    fun o q => by simpa [core.hint.black_box] using q
  · intro i it it' o hi e q
    simp only [setup.keys.passing_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    have ey : y.val = f i.val := hy ▸ h.2 _ _
    refine spec_bind (outside_spec y bits hb (ey ▸ hx _ (by omega))) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, q, hz, ey, Fit, Fit, Nat.forall_lt_succ_right]
  · intro it it' o e q
    simp only [setup.keys.passing_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l ▸ q⟩
theorem by_column_spec (hs : s.form = params.Form.SAMPLES) (x : Slice I32) {n f} (h : Holds (·.val = ·) x.val (40 * n) f) (hx : ∀ i < 40 * n, |f i| ≤ 2 ^ 24) :
    setup.keys.by_column s x ⦃ r => Holds (·.val = ·) (show alloc.vec.Vec I32 from r).val (20 * n) (byColumn n f) ⦄ := by
  unfold setup.keys.by_column setup.keys.by_column_loop
  have l : x.val.length = 40 * n := h.1
  have := x.property
  step as ⟨m, hm⟩
  have hm : m.val = 20 * n := by rw [hm]; simp [l]; omega
  rw [hs]
  refine spec_bind depths_spec fun d hd => spec_bind (hd 1#usize (by simp)) fun b hb => ?_
  have : b.val = 5 := hb
  step as ⟨c, hc⟩
  have ec : c.val = 32 := by rw [one_shl b.val (by omega) c hc, this]; rfl
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  rw [← hm]
  refine fill_loop _ m v (fun i y => y.val = byColumn n f i) lv ?_ fun it it' v e => by simp only [setup.keys.by_column_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  intro i it it' v hi e lv
  simp only [setup.keys.by_column_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, sec_mut]
  step as ⟨y, hy⟩; step as ⟨j, hj⟩; step as ⟨z, hz⟩
  have ey : y.val = f i.val := hy ▸ h.2 _ _
  have ez : z.val = f (20 * n + i.val) := by rw [← hm, ← hj, hz]; exact h.2 _ _
  have b1 := abs_le.1 (hx i.val (by omega)); have b2 := abs_le.1 (hx (20 * n + i.val) (by omega))
  have e1 := mul32 y c (by rw [ey, ec, abs_lt]; omega)
  refine spec_bind (put_at' v i (by omega)) fun ⟨_, back⟩ q => (spec_ok _).2 ⟨_, _, rfl, q _, ?_⟩
  rw [add32 _ _ (by rw [e1, ey, ec, ez, abs_lt]; omega), e1, ey, ec, ez, byColumn, mul_comm]
theorem nodes_spec (b : Slice U8) (n : Usize) (h : 32 * n.val ≤ b.val.length) : setup.keys.nodes b n ⦃ r => strs r.val.val = cut 32 n.val (bytes b.val) ⦄ := by
  unfold setup.keys.nodes setup.keys.nodes_loop
  step with filled _ _ (clone32 _) as ⟨v, hv⟩
  have := b.property
  simp only [zn, bind_tc_ok]
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) =>
    All z.val.val n.val fun i a => i < k → bytes a.val = ((bytes b.val).drop (32 * i)).take 32) _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · intro i it it' z hi e q
    have := q.1
    simp only [setup.keys.nodes_loop.body, e, bind_tc_ok, zm, lift, Array.to_slice_mut, uncurry_apply_pair]
    step with vec_mut z.val i (by omega) as ⟨a, back, _, hb⟩
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
    step with slice_range b i1 i3 (by omega) as ⟨s, hs⟩
    have ls : s.val.length = 32 := by simp [hs]; omega
    step with copied _ copy_ok a.to_slice s (by simp [ls]) as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    show All (back _).val _ _
    rw [hb]
    exact q.set (fun _ => by rw [back_val _ _ (by simp [ht, ls]), ht, hs, bytes_take, bytes_drop, h1]; congr 1; omega) fun j _ ne y p lt => p (by omega)
  · intro it it' z e q
    simp only [setup.keys.nodes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [strs, cut, q.1]) fun i h1 h2 => ?_⟩
    have hi : i < n.val := by simpa [cut] using h2
    simpa [strs, cut] using q.2 i (q.1 ▸ hi) hi
theorem vectors_runs [I : Inner.Laws] (hs : ShapeIs s a) (sid) (j : Usize) :
    Runs (setup.keys.vectors s sid j) (vectors (bytes sid.val) j.val) fun v V => Inner.IsPublic v 39 all V := by
  unfold setup.keys.vectors
  refine Glaze.Runs.step (spec_mono (hs.1 ▸ Params.Own.formed.2.1) fun i hi => Glaze.Runs.step (spec_mono (Shape.Own.places_spec hs) fun n hn => ?_))
  have := I.new ⟨sid, j, sid, .Setup⟩ i 0#usize n (by omega) (by omega) (by simp [Inner.Small, Inner.places, hn])
  rw [hi, hn] at this
  exact this
theorem within : Inner.Within all all := by
  refine ⟨by simp [Inner.Small, Inner.places, all], fun v m => ⟨(0, 8207), by simp [all], ?_⟩⟩
  simp [Inner.places, all] at m; omega
theorem places_all : (Inner.places all).length = 8207 := by simp [Inner.places, all]
/-- The part that all gives is the one run of places. -/
theorem all_spec [I : Inner.Laws] {v V} (h : Inner.IsPublic v 39 all V) :
    inner.Vectors.impl.all v ⦃ p => Inner.spans (Array.make 1#usize [p]).to_slice.val = all ⦄ :=
  spec_mono (I.all h) fun p e => by rw [to_slice_val, Array.make_val, Inner.spans, List.map_singleton, e]; rfl
theorem entry_le (f i) : |Leaves.entry f i| ≤ 1705 := Leaves.Own.pair_le _ i
/-- A sum over the leaves of a tree under weights of size B at most. -/
theorem vector_le (τ f i) {w : ℕ → ℤ} {B : ℤ} (h : ∀ y < 2 ^ depth (τ / 20), |w y| ≤ B) : |vector τ f w i| ≤ 64 * (B * 1705) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h 0 (by positivity))
  have : 2 ^ depth (τ / 20) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (depth_le _).2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 1705) fun y m => ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul (h y (mem_range.1 m)) (entry_le _ _) (abs_nonneg _) B0
  · rw [card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
theorem residue_lt (τ f w m) : 0 ≤ residue τ f w m ∧ residue τ f w m < Q2 := ⟨Int.emod_nonneg _ q2_pos.1.ne', Int.emod_lt_of_pos _ q2_pos.1⟩
/-- The sums hold a vector of 9,984 entries and four residues. -/
def Summed (x : setup.leaves.Sums) (v r : ℕ → ℤ) : Prop :=
  Holds (·.val = ·) (show alloc.vec.Vec I32 from x.long).val 9984 v ∧ Tags.Bigs (show alloc.vec.Vec I192 from x.masks).val 4 r
theorem summed_of {x} {v r : ℕ → ℤ} (h : Leaves.SumsAre x ((List.range 9984).map v) ((List.range 4).map r)) : Summed x v r := by
  have a {α} {l : List α} {g : α → ℤ} {n} {f : ℕ → ℤ} (e : l.map g = (List.range n).map f) : Holds (g · = ·) l n f :=
    ⟨by simpa using congrArg List.length e, fun i hi => by
      have := List.getElem_of_eq e (i := i) (by simpa using hi)
      rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this⟩
  exact ⟨a h.1, a h.2⟩
theorem differences_spec (x y : Slice I32) {n f g} (hx : Holds (·.val = ·) x.val n f) (hy : Holds (·.val = ·) y.val n g) (h : ∀ i < n, |f i - g i| < 2 ^ 31) :
    setup.keys.differences x y ⦃ r => Holds (·.val = ·) (show alloc.vec.Vec I32 from r).val n fun i => f i - g i ⦄ := by
  unfold setup.keys.differences setup.keys.differences_loop
  have l : x.len.val = n := hx.1
  have := hx.1; have := hy.1
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  rw [← l]
  refine fill_loop _ _ v (fun i z => z.val = f i - g i) lv ?_ fun it it' v e => by simp only [setup.keys.differences_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  intro i it it' v hi e lv
  simp only [setup.keys.differences_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, sec_mut]
  step as ⟨p, hp⟩; step as ⟨q, hq⟩
  have ep : p.val = f i.val := hp ▸ hx.2 _ _
  have eq : q.val = g i.val := hq ▸ hy.2 _ _
  refine spec_bind (put_at' v i (by omega)) fun ⟨_, back⟩ b => (spec_ok _).2 ⟨_, _, rfl, b _, ?_⟩
  rw [sub32 _ _ (by rw [ep, eq]; exact h _ (by omega)), ep, eq]
theorem less_spec [W : Wide.Laws] (x y : Slice I192) {f g} (hx : Residues x.val 4 f) (hy : Residues y.val 4 g) :
    setup.keys.less x y ⦃ r => Tags.Bigs (show alloc.vec.Vec I192 from r).val 4 fun m => (f m - g m) % Q2 ⦄ := by
  unfold setup.keys.less setup.keys.less_loop
  have := hx.1.1; have := hy.1.1; have := q2_pos
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
  simp only [sec_new, bind_tc_ok, lanes_eq] at lv ⊢
  refine fill_loop _ 4#usize v (fun i z => big z = (f i - g i) % Q2) lv ?_ fun it it' v e => by simp only [setup.keys.less_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  intro i it it' v hi e lv
  have hi : i.val < 4 := hi
  simp only [setup.keys.less_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_mut]
  step as ⟨p, hp⟩; step as ⟨q, hq⟩
  have ep : big p = f i.val := hp ▸ hx.1.2 _ _
  have eq : big q = g i.val := hq ▸ hy.1.2 _ _
  have b1 := hx.2 _ hi; have b2 := hy.2 _ hi
  refine spec_bind (big_sub p q) fun d hd => ?_
  rw [ep, eq, wrap_eq (by rw [abs_lt]; constructor <;> linarith [show (2 : ℤ) ^ 176 < 2 ^ 191 by norm_num])] at hd
  have small : |big d| < 2 ^ 190 := by rw [hd, abs_lt]; constructor <;> linarith [show (2 : ℤ) ^ 176 < 2 ^ 190 by norm_num]
  refine spec_bind (W.reduce d small) fun z hz => spec_bind (put_at' v i (by simpa [lv] using hi)) fun ⟨_, back⟩ b =>
    (spec_ok _).2 ⟨_, _, rfl, b _, hz.trans (congrArg (· % (Q2 : ℤ)) hd)⟩

end Refine.GlazeSamples.Keys.Own

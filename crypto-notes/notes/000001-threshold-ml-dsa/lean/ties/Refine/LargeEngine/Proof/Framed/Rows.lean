import Refine.LargeEngine.Proof.Framed.Logs
import Refine.LargeEngine.Proof.Weighs.Unknowns
import Refine.LargeEngine.Proof.Weighs.Weights
/-! # The rows of the columns of one holder, modulo 2 -/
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


variable {x : supply.Logs} {N : List (Pt .Bit)} {y : Pt .Bit} {m : ℕ}

/-- The logarithms of the products under the weights of the first m nodes. -/
def Under (N : List (Pt .Bit)) (m : ℕ) (below : List Usize) : Prop :=
  List.Forall₂ (fun (b : Usize) z => b.val < 255 ∧ gen3 ^ b.val = z) below ((List.range m).map fun s => apart N (N.getD s 0))
/-- The first m nodes are the slots, all nodes differ from them, and y differs from all nodes. -/
structure Spread (N : List (Pt .Bit)) (m : ℕ) (y : Pt .Bit) : Prop where
  le : m ≤ N.length ∧ N.length ≤ 256
  slot : ∀ s < m, N.getD s 0 = byt s
  nodes : ∀ s < m, ∀ i < N.length, i ≠ s → IsUnit (N.getD s 0 - N.getD i 0)
  other : ∀ i < N.length, IsUnit (y - N.getD i 0)
theorem cast_byte (s : Usize) (h : s.val < 256) : (UScalar.cast .U8 s).val = s.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem map_sum_range {α R : Type} [AddCommMonoid R] (l : List α) (f : α → R) (z : α) : (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i z) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; rfl

theorem value_spec (h : IsLogs x) (sp : Spread N m y) {below : Slice Usize} (hb : Under N m below.val) {u : Slice (Usize × Element)}
    {U : Unknown .Bit} (hu : List.Forall₂ (IsEntry .Bit) u.val U) (lt : ∀ e ∈ U, e.1 < m) {a : U8} (ha : IsByte a y) {above : Usize}
    (hl : above.val < 255) (hab : gen3 ^ above.val = apart N y) :
    supply.Logs.value x below u a above ⦃ r => IsByte r (U.map fun e => weightAt N y e.1 * e.2).sum ⦄ := by
  have l := hu.length_eq
  have lb : below.val.length = m := by simpa using hb.length_eq
  have := sp.le
  unfold supply.Logs.value supply.Logs.value_loop
  rw [map_sum_range U _ (0, 0), ← l, ← zero_add (Finset.sum ..)]
  refine add_loop IsByte _ _ u.len _ _ (digits_zero _) (fun k it it' o g hk nx ho => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.Logs.value_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  swap; · exact (spec_ok _).2 rfl
  have hk : k.val < U.length := by simpa [l] using hk
  obtain ⟨e1, e2⟩ := forall₂_at hu hk (0, 0)
  have hs : (U.getD k.val (0, 0)).1 < m := lt _ (List.getD_eq_getElem _ _ hk ▸ List.getElem_mem hk)
  obtain ⟨b1, b2⟩ := forall₂_at hb (i := (U.getD k.val (0, 0)).1) (by simpa using hs) 0
  obtain ⟨g, eg, g1, g2⟩ := log_at h (a ^^^ UScalar.cast .U8 u.val[k.val]!.1)
  rw [getD_map_range _ hs] at b2
  rw [← e1] at hs b1 b2 ⊢
  rw [byt_xor, ha, cast_byte _ (by omega), ← sp.slot _ hs, if_neg (sp.other _ (by omega)).ne_zero] at g2
  simp only [sget u k (by omega), unc, bind_tc_ok, lift, eg, sget below u.val[k.val]!.1 (by omega)]
  step as ⟨i, ei⟩
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  refine spec_bind (exp_at h i7) fun i8 ⟨w, ew, hw⟩ => ?_
  rw [weight_log (by omega) sp.other (sp.nodes _ hs) hab g2 b2 (by omega)] at hw
  simp only [ew, bind_tc_ok]
  exact spec_bind (byte_spec e2) fun b hb => spec_bind (logs_mul h hw hb) fun p hp =>
    (spec_ok _).2 ⟨_, rfl, by rw [IsByte, byt_xor, ho, hp, CharTwo.sub_eq_add]⟩

/-- Eight rows of W words, whose bits are f. -/
def Eight (W : ℕ) (rows : List (alloc.vec.Vec U64)) (f : ℕ → ℕ → Bool) : Prop :=
  rows.length = 8 ∧ ∀ c < 8, rows[c]!.val.length = W ∧ ∀ u, see .Bit rows[c]!.val u = OnBit.val (f c u)
theorem val_inj {a b : Bool} (h : OnBit.val a = OnBit.val b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h one_ne | exact absurd h.symm one_ne
theorem column_spec {W : ℕ} {out : alloc.vec.Vec (alloc.vec.Vec U64)} {f} (h : Eight W out.val f) (u : Usize) (hu : u.val < 64 * W) (v : U8) :
    supply.Logs.rows_loop0_loop0 ⟨0#usize, 8#usize⟩ out u v ⦃ r => Eight W r.val fun c k => f c k || (decide (k = u.val) && v.val.testBit c) ⦄ := by
  unfold supply.Logs.rows_loop0_loop0
  refine spec_mono (Roots.rewrite_loop _ (fun c (r : alloc.vec.Vec U64) => r.val.length = W ∧
    ∀ k, see .Bit r.val k = OnBit.val (f c k || (decide (k = u.val) && v.val.testBit c))) 8#usize out h.1 ?_ ?_) fun r h => h
  · intro c it it' o hc nx l e
    have hc : c.val < 8 := hc
    obtain ⟨h1, h2⟩ := h.2 _ hc
    simp only [supply.Logs.rows_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, vmut o c (by rw [l]; exact hc), e]
    step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    simp only [vmut' out.val[c.val]! i5 (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, by simpa using h1, fun k => ?_, rfl⟩
    have old := (see_bit _ k).symm.trans (h2 k)
    rw [see_bit, alloc.vec.Vec.set_val_eq, bang_set _ (by omega), ← val_inj old]
    congr 1
    split
    · rename_i c'
      rw [UScalar.val_or, Nat.testBit_or, Copy.shl_bit e4 _ (Nat.mod_lt _ (by omega)), OnBit.low, show 2 = 2 ^ 1 from rfl,
        Nat.testBit_mod_two_pow, e1, U8.cast_U64_val_eq, Nat.testBit_shiftRight, c']
      by_cases z : k = u.val
      · simp [z, e3]
      · rw [decide_eq_false z, show (decide (i3.val ≤ k % 64) && (decide (k % 64 - i3.val < 1) && _)) = false by
          rcases Nat.lt_or_ge (k % 64) i3.val with t | t <;> simp <;> omega]; simp
    · rw [decide_eq_false (show ¬ k = u.val by omega)]; simp
  · intro it it' x nx
    simp only [supply.Logs.rows_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
/-- The rows of the eight columns at y, whose entry for the unknown u is a coordinate of Y u. -/
theorem rows_spec (h : IsLogs x) (sp : Spread N m y) {nodes : Slice U8} (hN : List.Forall₂ IsByte nodes.val N) {below : Slice Usize}
    (hb : Under N m below.val) {us : Slice (alloc.vec.Vec (Usize × Element))} {U : List (Unknown .Bit)} (hu : AreUnknowns .Bit us.val U)
    (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < m) {a : U8} (ha : IsByte a y) (cover : Bool) (hc : cover → U.length ≤ 8) (count : Usize)
    (le : count.val ≤ U.length) : supply.Logs.rows x (nodes, below) us (a, cover) count ⦃ r => r.val.length = 8 ∧ ∀ c < 8,
      Row count.val ((U.length + 63) / 64) r.val[c]!.val ∧ ∀ u < count.val, see .Bit r.val[c]!.val u = coord .Bit
        (if cover then zed .Bit ^ u else ((U.getD u []).map fun e => weightAt N y e.1 * e.2).sum) c ⦄ := by
  have l := hu.length_eq
  have := sp.le
  unfold supply.Logs.rows supply.Logs.rows_loop0
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (logs_product h hN (by omega) ha) fun above ⟨a1, a2⟩ => ?_
  step as ⟨i1, e1⟩
  step as ⟨v, ev, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ v 8#usize (Calls.vec_clone _ (fun _ => rfl) v)) fun out ⟨eo, _⟩ => ?_
  have e1 : i1.val = (U.length + 63) / 64 := by simpa [l] using e1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U64)) => ∃ f, Eight i1.val o.val f ∧ ∀ c < 8, ∀ u,
    (k ≤ u → f c u = false) ∧ (u < k → OnBit.val (f c u) = coord .Bit
      (if cover then zed .Bit ^ u else ((U.getD u []).map fun e => weightAt N y e.1 * e.2).sum) c)) _ _ _ _ (by simp)
    ⟨fun _ _ => false, ⟨by simp [eo], fun c hc => ?_⟩, by simp⟩ ?_ ?_
  · rw [eo, Gauss.bang_replicate _ (by exact hc), ev]
    exact ⟨by simp, fun u => see_zeros rfl _ _⟩
  · rintro u it it' o hk nx ⟨f, p1, p2⟩
    simp only [supply.Logs.rows_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget us u (by omega)]
    refine spec_bind (value_spec h sp hb (by simpa using forall₂_at hu (i := u.val) (by omega) [])
      (lt _ (List.getD_eq_getElem U [] (show u.val < _ by omega) ▸ List.getElem_mem _)) ha a1 a2) fun w hw => ?_
    refine spec_bind (Pₘ := fun r => IsByte r (if cover then zed .Bit ^ u.val else ((U.getD u.val []).map fun e => weightAt N y e.1 * e.2).sum))
      ?_ fun w hw => spec_bind (column_spec p1 u (by omega) w) fun o ho => (spec_ok _).2 ⟨_, rfl, _, ho, fun c hc k => ⟨fun t => ?_, fun t => ?_⟩⟩
    · cases cover
      · exact (spec_ok _).2 hw
      · have := hc rfl
        rw [if_pos rfl]
        step as ⟨b, eb⟩
        rw [IsByte, eb, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits], Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by simpa using Nat.pow_lt_pow_right (a := 2) (by omega) (show u.val < 8 by omega)), byt, digits_shift]
        simp
    · simp [(p2 c hc k).1 (by omega), show k ≠ u.val by omega]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 t with t | rfl
      · simpa [t.ne] using (p2 c hc k).2 t
      · rw [(p2 c hc _).1 le_rfl, ← show _ = _ from hw, coord_digits bit_ne (lt_byte w) hc]
        simp [OnBit.val]
  · rintro it it' o nx ⟨f, p1, p2⟩
    simp only [supply.Logs.rows_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p1.1, fun c hc => ⟨⟨e1 ▸ (p1.2 c hc).1, fun u t => by rw [(p1.2 c hc).2, (p2 c hc u).1 t]; rfl⟩,
      fun u t => by rw [(p1.2 c hc).2, (p2 c hc u).2 t]⟩⟩

end Refine.LargeEngine.Proof.Frames

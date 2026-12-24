import Refine.GraupelKeygen.Proof.DrawsSizes
import Refine.GraupelKeygen.Proof.DrawsTable
import Refine.MoulinUnaided.Proof.ToolsCoins
/-! # src/draws.rs: single draws -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Draw
open Finset
open _root_.Graupel (chainWeight tableScan)
open Refine.Graupel.Sampler (bmod64 bmod128 cast128 cast64 hcast_small)

/-- The stream after t draws of 16 bytes. -/
def past (f : Stream) (t : ℕ) : Stream := fun i => f (16 * t + i)
omit X in
theorem past_zero (f) : past f 0 = f := funext fun i => by simp [past]
omit X in
theorem past_past (f a b) : past (past f a) b = past f (a + b) := funext fun i => by simp only [past]; congr 1; ring
omit X in
theorem scan_past (f a b) : scan (past f a) b = scan f (a + b) := by
  unfold scan past; congr 1; funext i; congr 1; ring
/-- 16 bytes of the stream. -/
theorem sixteen {s f} (h : Yields s f) {β : Type} {k : moulin_core.hash.Stream → Array U8 16#usize → Result β} {Q : β → Prop}
    (hk : ∀ s' (a : Array U8 16#usize), Yields s' (past f 1) → Rust.fixed 16 a.val = (fun b : Fin 16 => f b) → k s' a ⦃ Q ⦄) :
    (do let (x, back) ← Std.lift (Array.to_slice_mut (Array.repeat 16#usize 0#u8))
        let (s', y) ← moulin_core.hash.Stream.fill s x
        k s' (back y)) ⦃ Q ⦄ := by
  step as ⟨x, back, hx, hback⟩
  have lx : x.val.length = 16 := by rw [hx]; simp
  refine spec_bind (stream_fill h x) ?_
  rintro ⟨s', y⟩ ⟨hs, hy⟩
  rw [lx] at hs hy
  have ly : y.val.length = 16 := by simpa [first_length] using congrArg List.length hy
  refine hk s' _ hs ?_
  rw [hback, Array.from_slice_val _ _ (by simpa using ly), Rust.fixed, hy, Stream.first, fix_ofFn]
theorem gauss_from_spec {s f} (h : Yields s f) : draws.gauss_from s ⦃ r => r.1.val = scan f 0 ∧ Yields r.2 (past f 1) ⦄ := by
  unfold draws.gauss_from
  refine sixteen h (k := fun s' a => do
    let i ← graupel.sampler.gauss a
    let i1 ← Std.lift (IScalar.cast .I128 i)
    ok (i1, s')) fun s' a hs ha => ?_
  step with Refine.Graupel.gauss_spec as ⟨g, hg⟩
  step as ⟨g', hg'⟩
  refine ⟨?_, hs⟩
  rw [hg', cast128, hg, ha, scan]
  simp

omit X in
theorem weights_val : ∀ k < 26, graupel.sampler.WEIGHTS.val[k]!.val = (chainWeight (k + 1) : ℕ) := by
  unfold graupel.sampler.WEIGHTS
  decide +kernel
omit X in
/-- One more term of a sum of weighted draws. -/
theorem add_term {w : List ℕ} (hw : w.sum ≤ 2 ^ 100) {g : ℕ → ℤ} (hg : ∀ k, |g k| ≤ 155) {k : ℕ} (hk : k < w.length) {s a b : I128}
    (hs : s.val = ∑ j ∈ range k, (w.getD j 0 : ℤ) * g j) (ha : a.val = (w.getD k 0 : ℕ)) (hb : b.val = g k) :
    (core.num.I128.wrapping_add s (core.num.I128.wrapping_mul a b)).val = ∑ j ∈ range (k + 1), (w.getD j 0 : ℤ) * g j := by
  have h0 := abs_le.1 (partial_le w g hg hk.le)
  have h1 := abs_le.1 (partial_le w g hg (Nat.succ_le_of_lt hk))
  have hw' : ((w.sum : ℕ) : ℤ) ≤ 2 ^ 100 := by exact_mod_cast hw
  rw [sum_range_succ] at h1 ⊢
  rw [core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, hs, ha, hb, bmod128 (_ * _), bmod128] <;> omega

theorem chain_spec {s f} (h : Yields s f) (first : Usize) (named : Slice I128) (ns : List ℕ) (hf : first.val ≤ 26)
    (hn : ints named.val = ns.map (↑)) (hw : (weightsOf first.val ns).sum ≤ 2 ^ 100) :
    draws.chain s first named ⦃ r => r.1.val = chain first.val ns f 0 ∧ Yields r.2 (past f (first.val + ns.length)) ⦄ := by
  have ln : named.val.length = ns.length := by simpa using congrArg List.length hn
  have lw : (weightsOf first.val ns).length = first.val + ns.length := by simp [weightsOf]
  unfold draws.chain draws.chain_loop0 draws.chain_loop1
  refine spec_bind (index_loop _ (fun k (x : moulin_core.hash.Stream × I128) => Yields x.1 (past f k) ∧
    x.2.val = ∑ j ∈ range k, ((weightsOf first.val ns).getD j 0 : ℤ) * scan f j)
    (fun x => Yields x.1 (past f first.val) ∧ x.2.val = ∑ j ∈ range first.val, ((weightsOf first.val ns).getD j 0 : ℤ) * scan f j)
    _ _ _ (by simp) ⟨by simpa [past_zero] using h, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨t, sum⟩ hk en ⟨ht, hs⟩
    unfold draws.chain_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    step with gauss_from_spec ht as ⟨g, t', hg, ht'⟩
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, past_past f _ 1 ▸ ht', add_term hw (scan_le f) (by omega) hs ?_ (by rw [hg, scan_past]; rfl)⟩
    have := weights_val k.val (by omega)
    rw [getElem!_pos _ _ (by scalar_tac)] at this
    rw [ha, this, weightsOf, List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
    simp [Nat.add_comm]
  · rintro it it' ⟨t, sum⟩ en hx
    unfold draws.chain_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rintro ⟨t, sum⟩ hx
  refine index_loop _ (fun k (x : moulin_core.hash.Stream × I128) => Yields x.1 (past f (first.val + k)) ∧
    x.2.val = ∑ j ∈ range (first.val + k), ((weightsOf first.val ns).getD j 0 : ℤ) * scan f j) _ _ _ _ (by simp) hx ?_ ?_
  · rintro k it it' ⟨t, sum⟩ hk en ⟨ht, hs⟩
    have hk' : k.val < ns.length := by scalar_tac
    unfold draws.chain_loop1.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    step with gauss_from_spec ht as ⟨g, t', hg, ht'⟩
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, past_past f _ 1 ▸ ht', add_term hw (scan_le f) (k := first.val + k.val) (by omega) hs ?_ (by rw [hg, scan_past]; rfl)⟩
    have := congrArg (·[k.val]?) hn
    rw [ha, weightsOf, List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hk')]
    simpa [ints, hk', ln] using this
  · rintro it it' ⟨t, sum⟩ en ⟨ht, hs⟩
    unfold draws.chain_loop1.body
    simp only [en, bind_tc_ok]
    have e : (Slice.len named).val = ns.length := by simpa using ln
    rw [e] at ht hs
    refine (spec_ok _).2 ⟨_, rfl, ?_, ht⟩
    rw [chain_eq, lw, hs]
    simp
omit X in
theorem chain_past (i ns f n) : chain i ns (past f ((i + ns.length) * n)) 0 = chain i ns f n := by
  have lw : (weightsOf i ns).length = i + ns.length := by simp [weightsOf]
  simp only [chain_eq, lw, scan_past, Nat.mul_zero, Nat.zero_add]

omit X in
theorem error_table_val : nats draws.ERROR_TABLE.val = ErrorTable.table := by
  unfold draws.ERROR_TABLE
  decide +kernel
omit X in
theorem row_error_loop_spec (half : U128) (hh : half.val < 2 ^ 127) (n : Usize) (hn : n.val = 60) :
    draws.row_error_loop ⟨0#usize, n⟩ half 0#i64 ⦃ r => r.val = #{i ∈ range 60 | half.val < ErrorTable.table.getD i 0} ⦄ := by
  unfold draws.row_error_loop
  refine index_loop _ (fun k (s : I64) => s.val = #{i ∈ range k | half.val < ErrorTable.table.getD i 0}) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' s hk en hs
    unfold draws.row_error_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = ErrorTable.table.getD k.val 0 := by
      rw [← error_table_val, nats, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ha]
    have la := ErrorTable.table_lt k.val (by omega)
    step as ⟨d, hd⟩
    step as ⟨b, hb, _⟩
    have eb : b.val = if half.val < a.val then 1 else 0 := by
      rw [hb, hd]; exact Scalar.top_of_sub (k := 127) rfl hh (by omega)
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hc : #{i ∈ range k.val | half.val < ErrorTable.table.getD i 0} ≤ k.val := (card_filter_le _ _).trans (card_range _).le
    rw [core.num.I64.wrapping_add_val_eq, hcast_small _ (by rw [eb]; split <;> omega), hs, eb, range_add_one, filter_insert, ea]
    split
    · rw [card_insert_of_notMem (by simp), bmod64] <;> omega
    · rw [bmod64] <;> omega
  · rintro it it' s en hs
    unfold draws.row_error_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hs⟩
theorem row_error_spec {s f} (h : Yields s f) : draws.row_error s ⦃ r => r.1.val = rowDraw f 0 ∧ Yields r.2 (past f 1) ⦄ := by
  unfold draws.row_error
  refine sixteen h (k := fun s' a => do
    let x ← Std.lift (core.num.U128.from_le_bytes a)
    let half ← x >>> 1#i32
    let i ← Std.lift (x &&& 1#u128)
    let i1 ← Std.lift (UScalar.hcast .I64 i)
    let i2 ← Std.lift (core.num.I64.wrapping_sub 0#i64 i1)
    let sign ← core.hint.black_box i2
    let s2 ← Std.lift (Array.to_slice draws.ERROR_TABLE)
    let i3 := Slice.len s2
    let size ← draws.row_error_loop { start := 0#usize, «end» := i3 } half 0#i64
    let i4 ← Std.lift (size ^^^ sign)
    let i5 ← Std.lift (core.num.I64.wrapping_sub i4 sign)
    ok (i5, s')) fun s' a hs ha => ?_
  simp only [Std.lift, bind_tc_ok]
  have hx := u128_from_le a
  generalize core.num.U128.from_le_bytes a = y at hx
  have hy : y.val < 2 ^ 128 := by scalar_tac
  step as ⟨half, hh, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hh
  have e3 : (y &&& 1#u128).val = y.val % 2 := by simp [Nat.and_one_is_mod]
  have e4 : (UScalar.hcast .I64 (y &&& 1#u128)).val = (y.val % 2 : ℕ) := by rw [hcast_small _ (by omega), e3]
  step as ⟨sign, hsign⟩
  have es : sign.val = if y.val % 2 = 1 then -1 else 0 := by
    have z : (0#i64).val = 0 := rfl
    rw [hsign, core.num.I64.wrapping_sub_val_eq, e4, z, bmod64] <;> [split; skip; skip] <;> omega
  step with row_error_loop_spec half (by omega) (Slice.len draws.ERROR_TABLE.to_slice) (by simp) as ⟨size, hsize⟩
  have hc : #{i ∈ range 60 | half.val < ErrorTable.table.getD i 0} ≤ 60 := (card_filter_le _ _).trans (card_range _).le
  refine ⟨?_, hs⟩
  have ex : ∑ b : Fin 16, (f (16 * 0 + b)).val * 256 ^ b.val = y.val := by
    rw [hx, ← Refine.Graupel.Sampler.number_fixed, ha]; simp
  rw [core.num.I64.wrapping_sub_val_eq, Scalar.sign_xor es, es, rowDraw, ex, ErrorTable.size_eq, show y.val / 2 = half.val by omega,
    ← hsize]
  split <;> rw [bmod64] <;> omega
omit X in
theorem rowDraw_past (f n) : rowDraw (past f n) 0 = rowDraw f n := by simp only [rowDraw, past, Nat.mul_zero, Nat.zero_add]
end Draw
end Refine.GraupelKeygen

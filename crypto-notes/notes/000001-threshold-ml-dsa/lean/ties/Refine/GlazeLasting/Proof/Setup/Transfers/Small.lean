import Refine.GlazeLasting.Proof.Setup.Transfers.Base
import Refine.GlazeLasting.Proof.Setup.Transfers.Word
/-! # Masks, sums of twenty bytes and their weights -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)

theorem s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem s8 : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
theorem bit_low8 (x : U64) {e : ℕ} (he : e < 8) : bit (UScalar.cast .U8 x).val e = bit x.val e := by
  rw [show (UScalar.cast .U8 x).val = x.val % 2 ^ 8 by simp, bit_mod, if_pos he]
theorem mask_spec (x : U64) (i : Usize) (hi : i.val < 64) : setup.transfers.bit_mask x i ⦃ m => ∀ e < 64, bit m.val e = bit x.val i.val ⦄ := by
  unfold setup.transfers.bit_mask
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  refine spec_mono (core.hint.black_box_spec m) fun r hr e he => ?_
  have : (a &&& 1#u64).val = (bit x.val i.val).val := by rw [UScalar.val_and, ha, ← low_bit]; rfl
  rw [hr, hm, this]
  rcases two_cases (bit x.val i.val) with h | h <;> rw [h]
  · simp
  · exact (bit_ones 64 e).trans (if_pos he)
theorem add_spec {x y c} (a b : Slice U8) (m : U8) (ha : Has a.val x) (hb : Has b.val y) (hl : a.val.length ≤ b.val.length) (hm : ∀ e < 8, bit m.val e = c) :
    setup.transfers.add a b m ⦃ r => r.val.length = a.val.length ∧ Has r.val (x + c • y) ⦄ := by
  unfold setup.transfers.add setup.transfers.add_loop
  refine each_loop (·.val) _ (fun j v => ∀ e < 8, bit v.val e = (x + c • y) (8 * j + e)) _ _ _ (by simp) ?_ ?_
  · intro i it it' s hi e l eq
    have hi : i.val < a.val.length := by simpa using hi
    simp only [setup.transfers.add_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs⟩
    refine ⟨_, v ^^^ u &&& m, rfl, by simp [hs], fun e he => ?_⟩
    have h1 := ha _ hi e he; have h2 := hb i.val (by omega) e he
    rw [UScalar.val_xor, UScalar.val_and, bit_xor, bit_and, hm e he, hv, hu, ← getElem!_pos s.val, eq, h1, ← getElem!_pos b.val, h2, mul_comm (y _)]; rfl
  · intro it it' s e l h _
    simp only [setup.transfers.add_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, fun j hj => h j (by simpa [l] using hj)⟩

def upTo (x : Bits) (n : ℕ) : Bits := fun j => if j < n then x j else 0
theorem read_spec (b : Slice U8) (h : 20 ≤ b.val.length) : setup.transfers.read_sums b ⦃ r => Has r.val (bitsOf ((bytes b.val).take 20)) ⦄ := by
  unfold setup.transfers.read_sums setup.transfers.read_sums_loop
  have sv := sums_val
  have hb := has_bits b.val
  refine index_loop _ (fun k (o : Std.Array U64 3#usize) => Has o.val (upTo (bitsOf (bytes b.val)) (8 * k))) _ _ _ _ (by simp)
    (by simpa using (has_zero 3 (z := 0#u64) rfl).congr (y := upTo _ 0) fun j _ => by simp [upTo]) ?_ ?_
  · intro i it it' o hi e ho
    simp only [setup.transfers.read_sums_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5, _⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun w hw k hk => ?_⟩
    have hw : w < 3 := by simpa using hw
    have hk : k < 64 := hk
    have old := ho w (by simpa using hw) k hk
    have n64 : UScalarTy.U64.numBits = 64 := rfl
    rw [n64] at old ⊢
    rw [ha, Array.set_val_eq]
    by_cases c : w = i6.val
    · subst c
      have one : bit i5.val k = if 8 * (i.val % 8) ≤ k ∧ k < 8 * (i.val % 8) + 8 then bitsOf (bytes b.val) (64 * i6.val + k) else 0 := by
        rw [h5, s64, bit_mod, if_pos hk, bit_shl, h4, h3, show (UScalar.cast .U64 u).val = u.val by simp]
        split_ifs with p q q
        · rw [hu, ← getElem!_pos b.val, hb i.val (by omega) _ (show _ < 8 by omega)]; congr 1; show 8 * _ + _ = _; omega
        · exact bit_high (k := 8) (by scalar_tac) (by omega)
        · omega
        · rfl
      rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hw, rfl⟩, UScalar.val_or, h7, ← getElem!_pos o.val, bit_or, old, one]
      · simp only [upTo]; split_ifs <;> first | omega | simp
      · rw [old, one]; simp only [upTo]; split_ifs <;> first | omega | simp
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), old]; simp only [upTo]; split_ifs <;> first | omega | rfl
  · intro it it' o e ho
    simp only [setup.transfers.read_sums_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ho.congr fun j _ => ?_⟩
    simp only [upTo, sv]
    split_ifs with c
    · simp only [bitsOf, flowBits, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show j / 8 < 20 by omega)]
    · exact (bitsOf_high _ (by simp; omega)).symm
theorem byte_of_bits {v : U8} {x : Bits} {k : ℕ} (h : ∀ e < 8, bit v.val e = x (8 * k + e)) : bytesOf (k + 1) x = bytesOf k x ++ [byte v] := by
  have : Has [v] fun j => x (8 * k + j) := fun i hi e he => by
    obtain rfl : i = 0 := by simpa using hi
    simpa using h e he
  have := this.bytes
  simp only [bytesOf, List.range_succ, List.map_append, List.length_singleton, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    bytes_cons, bytes_nil, mul_zero, zero_add] at this ⊢
  rw [this]
theorem write_spec {s} (x : Std.Array U64 3#usize) (out : alloc.vec.Vec U8) (hx : Has x.val s) (ho : out.val.length < 2 ^ 20) :
    setup.transfers.write_sums x out ⦃ r => bytes r.val = bytes out.val ++ bytesOf 20 s ⦄ := by
  unfold setup.transfers.write_sums setup.transfers.write_sums_loop
  have sv := sums_val
  have := usize_big
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ bytesOf k s) _ _ _ _ (by simp) (by simp [bytesOf]) ?_ ?_
  · intro i it it' o hi e h
    have l : o.val.length = out.val.length + i.val := by simpa using congrArg List.length h
    simp only [setup.transfers.write_sums_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5, _⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', bytes_append, h, List.append_assoc, byte_of_bits (v := UScalar.cast .U8 i5) fun k hk => ?_]; rfl
    rw [bit_low8 _ hk, h5, bit_shr, h2, ← getElem!_pos x.val, hx i1.val (by simp; omega) _ (show _ < 64 by omega)]
    congr 1; show 64 * _ + _ = _; omega
  · intro it it' o e h
    simp only [setup.transfers.write_sums_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, sv ▸ h⟩

/-- The list w holds the n weights chi. -/
def Weights (w : List (Std.Array U64 3#usize)) (n : ℕ) (chi : ℕ → Bits) : Prop := w.length = n ∧ ∀ ν < n, Has w[ν]!.val (chi ν)
theorem weigh_spec {u n chi} (c : Slice U8) (w : Slice (Std.Array U64 3#usize)) (hc : Has c.val u) (hw : Weights w.val n chi) (hn : n ≤ 8 * c.val.length) :
    setup.transfers.weigh c w ⦃ r => Has r.val (∑ ν ∈ range n, u ν • chi ν) ⦄ := by
  unfold setup.transfers.weigh setup.transfers.weigh_loop0
  obtain ⟨rfl, hw⟩ := hw
  refine index_loop _ (fun k (o : Std.Array U64 3#usize) => Has o.val (∑ ν ∈ range k, u ν • chi ν)) _ _ _ _ (by simp) (has_zero 3 (z := 0#u64) rfl) ?_ ?_
  · intro j it it' o hj e ho
    have hj : j.val < w.val.length := by simpa using hj
    simp only [setup.transfers.weigh_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨i3, h3⟩
    step with mask_spec as ⟨m, hm⟩
    have eu : bit (UScalar.cast .U64 b).val i3.val = u j.val := by
      rw [show (UScalar.cast .U64 b).val = b.val by simp, hb, ← getElem!_pos c.val, hc i.val (by omega) _ (show _ < 8 by omega)]
      congr 1; show 8 * _ + _ = _; omega
    refine spec_bind (Pₘ := fun (o : Std.Array U64 3#usize) => Has o.val (∑ ν ∈ range (j.val + 1), u ν • chi ν)) ?_ fun o' h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold setup.transfers.weigh_loop0_loop0
    refine each_loop (·.val) _ (fun i v => ∀ e < 64, bit v.val e = (∑ ν ∈ range (j.val + 1), u ν • chi ν) (64 * i + e)) _ _ _ (by simp) ?_ ?_
    · intro i it it' s hi e l eq
      have hi : i.val < 3 := hi
      simp only [setup.transfers.weigh_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨s', hs⟩
      refine ⟨_, y ^^^ x &&& m, rfl, by simp [hs], fun e he => ?_⟩
      have h1 := ho i.val (by simpa using hi) e he; have h2 := hw _ hj i.val (by simpa using hi) e he
      rw [UScalar.val_xor, UScalar.val_and, bit_xor, bit_and, hm e he, eu, hy, hx, ← getElem!_pos s.val, eq, h1, ← getElem!_pos a.val, ha,
        ← getElem!_pos w.val, h2, sum_range_succ, mul_comm (chi _ _)]; rfl
    · intro it it' s e l h _
      simp only [setup.transfers.weigh_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj => h j (by simpa using hj)⟩
  · intro it it' o e h
    simp only [setup.transfers.weigh_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩

/-- The bytes x hold the columns of n bytes, bit by bit. -/
def Cols (x : List U8) (k n : ℕ) (col : ℕ → Bits) : Prop := x.length = k * n ∧ ∀ c < k, Has ((x.drop (c * n)).take n) (col c)
theorem weigh_bytes_spec {n col chi m} (r : setup.transfers.Run) (c : Slice U8) (b : Usize) (w : Slice (Std.Array U64 3#usize)) (d : U16) (more : Std.Array U64 3#usize)
    (hr : r.size.val = n) (small : n ≤ 96) (hc : Cols c.val 216 n col) (hb : b.val < 27) (hw : Weights w.val (8 * n) chi) (hm : Has more.val m) :
    setup.transfers.weigh_bytes r c b w d more ⦃ o =>
      Has o.val (∑ ν ∈ range (8 * n), times (fun e => col (8 * b.val + e) ν) (chi ν) + times (bit d.val) m) ⦄ := by
  subst hr
  unfold setup.transfers.weigh_bytes setup.transfers.weigh_bytes_loop0
  have dv := depth_val
  have := usize_big
  rw [← weighed_eq _ (fun e => col (8 * b.val + e))]
  set f : ℕ → Bits := fun e => ∑ ν ∈ range (8 * r.size.val), col (8 * b.val + e) ν • chi ν + bit d.val e • m
  refine index_loop _ (fun k (o : Std.Array U64 3#usize) => Has o.val (horner f k)) _ _ _ _ (by simp) (by simpa [horner] using has_zero 3 (z := 0#u64) rfl) ?_ ?_
  · intro k it it' o hk e ho
    simp only [setup.transfers.weigh_bytes_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [dv] at h2
    step as ⟨i3, h3⟩
    have up : i3.val * r.size.val + r.size.val ≤ 216 * r.size.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have lc := hc.1
    step as ⟨a, ha⟩
    step with mask_spec as ⟨k', hk'⟩
    step as ⟨z, hz⟩
    step with slice_range c a z (by omega) as ⟨s, hs⟩
    have col' := hc.2 i3.val (by omega)
    rw [hz, ha, Nat.add_sub_cancel_left] at hs
    step with weigh_spec s w (hs ▸ col') hw (by rw [hs, List.length_take, List.length_drop]; omega) as ⟨bits, hbits⟩
    refine spec_bind (Pₘ := fun (o : Std.Array U64 3#usize) => Has o.val (horner f (k.val + 1))) ?_ fun o' h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold setup.transfers.weigh_bytes_loop0_loop0
    refine each_loop (·.val) _ (fun i v => ∀ e < 64, bit v.val e = horner f (k.val + 1) (64 * i + e)) _ _ _ (by simp) ?_ ?_
    · intro j it it' x hj e l eq
      have hj : j.val < 3 := hj
      have low : setup.transfers.weigh_bytes.LOW.val = 72340172838076673 := by simp [setup.transfers.weigh_bytes.LOW]
      simp only [setup.transfers.weigh_bytes_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨t3, e3, _⟩
      step as ⟨u', hu'⟩
      step as ⟨t5, e5, _⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨x', hx⟩
      refine ⟨_, _, rfl, by rw [hx, Array.set_val_eq], fun e he => ?_⟩
      have old : ∀ e < 64, bit u.val e = horner f k.val (64 * j.val + e) := fun e he => by
        rw [hu, ← getElem!_pos x.val, eq]; exact ho j.val (by simpa using hj) e he
      have := times_word old he
      rw [UScalar.val_xor, UScalar.val_xor, UScalar.val_xor, UScalar.val_and, core.num.U64.wrapping_mul_val_eq, UScalar.val_and, e3, UScalar.val_and, hv, e5, low,
        show u' = u by rw [hu, hu'], s64, Scalar.size_eq, bit_xor, bit_xor]
      erw [this]
      rw [bit_and, hk' e he, hp, hq, ← getElem!_pos bits.val, ← getElem!_pos more.val, hbits j.val (by simpa using hj) e he, hm j.val (by simpa using hj) e he,
        show (UScalar.cast .U64 d).val = d.val by simp, horner, show 7 - k.val = i1.val by omega, show i3.val = 8 * b.val + i1.val by omega, mul_comm (m _), add_assoc]
      rfl
    · intro it it' s e l h _
      simp only [setup.transfers.weigh_bytes_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj => h j (by simpa using hj)⟩
  · intro it it' o e h
    simp only [setup.transfers.weigh_bytes_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, dv ▸ h⟩
end Refine.GlazeLasting.Setup.Turns

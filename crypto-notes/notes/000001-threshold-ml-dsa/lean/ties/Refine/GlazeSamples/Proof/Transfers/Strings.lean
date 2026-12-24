import Refine.GlazeSamples.Proof.Transfers.Chunks
/-! # The names of a run, and the strings -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Words64 cshake stream strs)
open GlazeJoined (cut zeros)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

theorem bytesOf_pad {n k : ℕ} {x y : Bits} (lo : ∀ j < 8 * n, x j = y j) (hi : ∀ j, 8 * n ≤ j → x j = 0) : bytesOf (n + k) x = bytesOf n y ++ zeros k := by
  refine List.ext_getElem (by simp [zeros]) fun i h1 h2 => ?_
  simp only [bytesOf, zeros, List.getElem_map, List.getElem_range, List.getElem_append, List.length_map, List.length_range, List.getElem_replicate]
  split
  · congr 1; exact sum_congr rfl fun e he => by rw [lo _ (by have := mem_range.1 he; omega)]
  · rw [sum_eq_zero fun e _ => by rw [hi _ (by omega)]; rfl]; rfl
variable [X : Ext] [L : Sponges.Laws]
theorem run_spec [T : Trees.Laws] (nm : Std.Array U8 64#usize) (a b k count : Usize) (hk : k.val = 1 ∨ k.val = 2) (hc : count.val = 220) :
    setup.transfers.Run.new nm a b k count ⦃ r => RunIs r ⟨bytes nm.val, a.val, b.val, k.val⟩ ⦄ := by
  unfold setup.transfers.Run.new
  simp only [lift, bind_tc_ok]
  have way : bytes (Array.make 3#usize [UScalar.cast .U8 a, UScalar.cast .U8 b, UScalar.cast .U8 k]).to_slice.val = le 1 a.val ++ le 1 b.val ++ le 1 k.val := by
    rw [← le_cast, ← le_cast, ← le_cast]; rfl
  have pre (l : String) (hl : Spells (Rust.toStr l) l) : lanes.Prefix.new (Rust.toStr l) (Array.make 2#usize
      [nm.to_slice, (Array.make 3#usize [UScalar.cast .U8 a, UScalar.cast .U8 b, UScalar.cast .U8 k]).to_slice]).to_slice ⦃ p =>
      IsPrefix p (Run.label ⟨bytes nm.val, a.val, b.val, k.val⟩ l) ⦄ :=
    spec_mono (L.new _ hl (by simp [Parts, Array.make])) fun p hp => by
      rw [Run.label, Run.way, ← way]; simpa [parts, Array.make] using hp
  refine spec_bind (T.names ..) fun n hn => ?_
  refine spec_bind (pre _ (spells _ (by simp))) fun p1 h1 => spec_bind (pre _ (spells _ (by simp))) fun p2 h2 => spec_bind (pre _ (spells _ (by simp))) fun p3 h3 => ?_
  step as ⟨v, hv⟩
  have := usize_big
  refine spec_bind (extend_spec _ _ (by simp [hv]; omega)) fun f hf => ?_
  step with column_spec k count hc as ⟨z, hz⟩
  have ek : (UScalar.cast .U8 k).val = k.val := by simp; omega
  exact ⟨ek ▸ hn, h1, h2, h3, ⟨by rw [hf, bytes_append, way, hv, to_slice_val]; rfl, by simp [hf, hv]⟩, hz⟩
omit X in
/-- The string of row j, where d holds the bits of the shift. -/
theorem string_spec {r ρ col} (h : RunIs r ρ) (c : Slice U8) (hc : Cols c.val 216 ρ.size col) (j : Usize) (hj : j.val < 8 * ρ.size) (shift : Slice U16)
    (few : shift.val.length ≤ 27) (d : Bits) (hd : ∀ i < 216, d i = if i / 8 < shift.val.length then bit shift.val[i / 8]!.val (i % 8) else 0)
    (out : Slice U8) (ho : out.val.length = 32) :
    setup.transfers.Run.string r c j shift out ⦃ o => o.val.length = 32 ∧ bytes o.val = ρ.out j.val fun i => col i j.val + d i ⦄ := by
  have := size_le ρ; have := usize_big; have sz := h.size; have dv := depth_val
  unfold setup.transfers.Run.string
  simp only [zn, bind_tc_ok]
  step as ⟨t, ht⟩
  have : t.val * setup.transfers.DEPTH.val = 216 := by rw [ht, dv]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun x : setup.transfers.Run × zeroize.Zeroizing (Std.Array U8 32#usize) => x.1 = r ∧ Has x.2.val.val (upTo (col · j.val) 216)) ?_ ?_
  · unfold setup.transfers.Run.string_loop0
    refine index_loop _ (fun k (z : zeroize.Zeroizing (Std.Array U8 32#usize)) => Has z.val.val (upTo (col · j.val) k)) _ _ _ _ (by simp)
      (by simpa using (has_zero 32 (z := 0#u8) rfl).congr (y := upTo _ 0) fun j _ => by simp [upTo]) ?_ ?_
    · intro i it it' z hi e inv
      have room := hc.room (c := i.val) (by omega); have lc := hc.1
      simp only [setup.transfers.Run.string_loop0.body, e, bind_tc_ok, zm, lift]
      rw [← sz] at room
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨p, hp⟩
      step as ⟨u, hu⟩
      step as ⟨q, hq⟩
      step as ⟨v, hv, _⟩
      step as ⟨m, hm⟩
      step as ⟨s, hs, _⟩
      step as ⟨k, hk⟩
      rw [dv] at hm hk
      step as ⟨old, hold⟩
      step as ⟨z', hz⟩
      have one : (v &&& 1#u8).val = (col i.val j.val).val := by
        rw [UScalar.val_and, hv, show (1#u8).val = 1 from rfl, low_bit, hu, ← getElem!_pos c.val, hp, ha, sz, hc.at (by omega) (by omega) (by omega)]
        congr 2; omega
      refine ⟨_, rfl, fun w hw e he => ?_⟩
      have he : e < 8 := he
      have was := inv w (by simpa using hw) e he
      have n8 : UScalarTy.U8.numBits = 8 := rfl
      rw [n8] at was ⊢
      simp only [hz, Array.set_val_eq]
      by_cases g : w = k.val
      · subst g
        have new : bit s.val e = if e = m.val then col i.val j.val else 0 := by
          rw [hs, s8, bit_mod, if_pos he, bit_shl, one, bit_of_val]; split_ifs <;> first | rfl | omega
        rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hw, rfl⟩, UScalar.val_or, hold, ← getElem!_pos z.val.val, bit_or, was, new]
        · simp only [upTo]
          split_ifs with p1 p2 p3 p4 p5 <;> first | omega | simp | skip
          rw [show 8 * k.val + e = i.val by omega]
        · rw [was, new]; simp only [upTo]; split_ifs <;> first | omega | simp
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), was]; simp only [upTo]; split_ifs <;> first | omega | rfl
    · intro it it' z e inv
      simp only [setup.transfers.Run.string_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, by rwa [show n.val = 216 by omega] at inv⟩
  rintro ⟨r', z⟩ ⟨same, hz⟩
  dsimp only at same hz
  subst r'
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (Std.Array U8 32#usize) => Has z.val.val (upTo (fun i => col i j.val + d i) 216)) ?_ fun z' hz' => ?_
  · unfold setup.transfers.Run.string_loop1
    refine each_loop (fun z : zeroize.Zeroizing (Std.Array U8 32#usize) => z.val.val) _ (fun b v => ∀ e < 8, bit v.val e = col (8 * b + e) j.val + d (8 * b + e))
      _ _ _ (by simp; omega) ?_ ?_
    · intro b it it' y hb e _ eq
      have hb : b.val < shift.val.length := by simpa using hb
      simp only [setup.transfers.Run.string_loop1.body, e, bind_tc_ok, zm, lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨y', hy⟩
      refine ⟨_, v ^^^ UScalar.cast .U8 u, rfl, by simp [hy], fun e he => ?_⟩
      have was := hz b.val (by simp; omega) e he
      rw [UScalar.val_xor, bit_xor, hv, ← getElem!_pos y.val.val, eq, was, show (UScalar.cast .U8 u).val = u.val % 2 ^ 8 by simp, bit_mod, if_pos he,
        hd _ (by omega), show (8 * b.val + e) / 8 = b.val by omega, show (8 * b.val + e) % 8 = e by omega, if_pos hb, hu, getElem!_pos shift.val _ hb]
      exact congrArg (· + _) (if_pos (show 8 * b.val + e < 216 by omega))
    · intro it it' y e _ done rest
      simp only [setup.transfers.Run.string_loop1.body, e, bind_tc_ok]
      refine ⟨_, rfl, fun b hb e he => ?_⟩
      have he : e < 8 := he
      show _ = upTo _ _ (8 * b + e)
      by_cases g : b < shift.val.length
      · rw [done b (by simpa using g) e he, upTo, if_pos (by omega)]
      · rw [rest b (by simpa using g), hz b (by simpa using hb) e he]
        show upTo _ _ (8 * b + e) = _
        simp only [upTo]
        split_ifs with q
        · rw [hd _ q, if_neg (by omega), add_zero]
        · rfl
  simp only [lift, zd, bind_tc_ok]
  refine spec_mono (L.squeeze _ _ out h.out) fun o ⟨l, e⟩ => ⟨by simpa [ho] using l, ?_⟩
  rw [e, usize_cast_u64, hz'.bytes, Run.out, show out.length = 32 from ho, show z'.val.val.length = 27 + 5 by simp,
    bytesOf_pad (n := 27) (k := 5) (x := upTo (fun i => col i j.val + d i) 216) (y := fun i => col i j.val + d i) (fun i hi => if_pos hi) fun i hi => if_neg (by omega)]
omit X in
theorem base_spec {p pre} (hp : IsPrefix p pre) (t : Usize) (v : Slice U64) {x : ℕ → F} (five : 5 ≤ v.val.length) (hv : ∀ i < 5, Word v.val[i]! (x i))
    (out : Slice U8) (ho : out.val.length = 32) : setup.transfers.base_string p t v out ⦃ o => o.val.length = 32 ∧
      bytes o.val = read (turbo pre t.val (((List.range 5).flatMap fun i => le 6 (x i).val) ++ zeros 2)) 0 32 ⦄ := by
  have wv := wide_val; have := usize_big
  unfold setup.transfers.base_string
  simp only [zn, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (Std.Array U8 32#usize) => bytes z.val.val = ((List.range 5).flatMap fun i => le 6 (x i).val) ++ zeros 2) ?_ fun z hz => ?_
  · unfold setup.transfers.base_string_loop
    refine each_loop (fun z : zeroize.Zeroizing (Std.Array U8 32#usize) => z.val.val) _ (fun i b => byte b = .ofNat 256 ((x (i / 6)).val / 256 ^ (i % 6)))
      _ _ _ (by simp; omega) ?_ ?_
    · intro i it it' y hi e _ _
      simp only [setup.transfers.base_string_loop.body, e, bind_tc_ok, zm, lift, MoulinUnaided.fp_value]
      step as ⟨a, ha⟩
      step as ⟨f, hf⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨u, hu, _⟩
      step as ⟨y', hy⟩
      refine ⟨_, UScalar.cast .U8 u, rfl, by simp [hy], Fin.ext ?_⟩
      have := hv a.val (by omega)
      rw [getElem!_pos v.val _ (by omega), ← hf, ha] at this
      rw [byte_val, show (UScalar.cast .U8 u).val = u.val % 256 by simp, hu, Nat.shiftRight_eq_div_pow, hc, hb, pow_mul, this]; rfl
    · intro it it' y e _ done rest
      simp only [setup.transfers.base_string_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, List.ext_getElem (by simp [zeros]) fun i h1 h2 => ?_⟩
      have hi : i < 32 := by simpa using h1
      have at' : (bytes y.val.val)[i] = byte y.val.val[i]! := by rw [getElem!_pos _ _ (by simpa using hi)]; simp [bytes]
      rw [at']
      by_cases g : i < 30
      · rw [done i (by omega)]; interval_cases i <;> rfl
      · rw [rest i (by omega)]; interval_cases i <;> rfl
  simp only [lift, zd, bind_tc_ok]
  refine spec_mono (L.squeeze _ _ out hp) fun o ⟨l, e⟩ => ⟨by simpa [ho] using l, ?_⟩
  rw [e, usize_cast_u64, hz, show out.length = 32 from ho]
end Refine.GlazeSamples.Transfers.Turns

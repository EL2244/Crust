import Refine.Stateless.Statement.Steps
import Refine.Stateless.Proof.Code
import Refine.Nunatak.Proof.Pack
import Refine.Nunatak.Proof.Fill
/-! # Readers on bytes and a place, and packed values -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

/-- The bytes of x from place a on. -/
abbrev rest (x : Slice U8) (a : Usize) : Bytes := (bytes x.val).drop a.val
/-- The call on x from place a gave what the reader rd gives on the bytes from there, and moved to the place a'. -/
def Got {α β : Type} (x : Slice U8) (a : Usize) (rd : Reader β) (rel : α → β → Prop) (r : core.result.Result α Abort)
    (a' : Usize) : Prop :=
  (∃ v w, r = .Ok v ∧ rd.run (rest x a) = some (w, rest x a') ∧ rel v w ∧ a.val ≤ a'.val ∧ a'.val ≤ x.val.length) ∨
  (r = .Err .Malformed ∧ rd.run (rest x a) = none)

theorem try_err {E U : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U (core.convert.FromSame E)
      (.Err e : core.result.Result core.convert.Infallible E) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem branch_ok {T E : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
    ok (.Continue v) := rfl
theorem branch_err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
    ok (.Break (.Err e)) := rfl

@[step] theorem read_spec (x : Slice U8) (a n : Usize) : link.read x a n ⦃ r a' =>
    if a.val + n.val ≤ x.val.length then ∃ s, r = .Ok s ∧ s.val = (x.val.drop a.val).take n.val ∧ a'.val = a.val + n.val
    else r = .Err .Malformed ∧ a' = a ⦄ := by
  unfold link.read
  have hx := x.property
  dsimp only
  split
  · simp only [spec_ok, uncurry']; rw [if_neg (by scalar_tac)]; trivial
  · step as ⟨i, hi⟩
    split
    · simp only [spec_ok, uncurry']; rw [if_neg (by scalar_tac)]; trivial
    · step as ⟨j, hj⟩
      step as ⟨s, hs⟩
      step as ⟨k, hk⟩
      rw [if_pos (by scalar_tac)]
      refine ⟨s, rfl, ?_, hk⟩
      rw [hs, hj]; simp [List.slice]
@[step] theorem read_byte_spec (x : Slice U8) (a : Usize) : link.read_byte x a ⦃ r a' =>
    if h : a.val < x.val.length then r = .Ok x.val[a.val] ∧ a'.val = a.val + 1 else r = .Err .Malformed ∧ a' = a ⦄ := by
  unfold link.read_byte
  step as ⟨r, a', h⟩
  split at h
  · obtain ⟨s, rfl, hs, ha⟩ := h
    have hl : a.val < x.val.length := by scalar_tac
    simp only [branch_ok, bind_tc_ok]
    have : s.val.length = 1 := by rw [hs]; simp; omega
    step as ⟨i, hi⟩
    rw [dif_pos hl]
    refine ⟨?_, by simpa using ha⟩
    rw [hi]; simp [hs]
  · obtain ⟨rfl, rfl⟩ := h
    simp only [branch_err, bind_tc_ok, try_err, spec_ok, uncurry']
    rw [dif_neg (by scalar_tac)]; trivial
theorem four_list {α : Type} (l : List α) (h : l.length = 4) : l = [l[0], l[1], l[2], l[3]] := by
  match l, h with | [_, _, _, _], _ => rfl
@[step] theorem read_u32_spec (x : Slice U8) (a : Usize) : link.read_u32 x a ⦃ r a' =>
    if a.val + 4 ≤ x.val.length then ∃ v, r = .Ok v ∧ v.val = number ((rest x a).take 4) ∧ a'.val = a.val + 4
    else r = .Err .Malformed ∧ a' = a ⦄ := by
  unfold link.read_u32
  step as ⟨r, a', h⟩
  split at h
  · obtain ⟨s, rfl, hs, ha⟩ := h
    have hl : a.val + 4 ≤ x.val.length := by scalar_tac
    simp only [branch_ok, bind_tc_ok]
    have l4 : s.val.length = 4 := by rw [hs]; simp; omega
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    simp only [lift, bind_tc_ok, spec_ok, uncurry']
    rw [if_pos hl]
    refine ⟨_, rfl, ?_, by simpa using ha⟩
    rw [u32_from_le, rest, ← bytes_drop, ← bytes_take]
    congr 2
    have : s.val = List.take 4 (List.drop a.val x.val) := by simpa using hs
    rw [← this, four_list s.val l4, h0, h1, h2, h3]; rfl
  · obtain ⟨rfl, rfl⟩ := h
    simp only [branch_err, bind_tc_ok, try_err, spec_ok, uncurry']
    rw [if_neg (by scalar_tac)]; trivial

theorem unpacked_inner (x : Slice U8) (bits : U32) (N s : ℕ) (hN : N = number (bytes x.val))
    (p : Usize) (held : U64) (h : U32) (hs : s + h.val = 8 * p.val)
    (hh : held.val = N % 2 ^ (8 * p.val) / 2 ^ s) (h32 : bits.val ≤ 32) (hb : h.val < bits.val + 8)
    (hl : s + bits.val ≤ 8 * x.val.length) :
    link.unpacked_loop0_loop0 x bits held h p ⦃ y g p' => s + g.val = 8 * p'.val ∧
      y.val = N % 2 ^ (8 * p'.val) / 2 ^ s ∧ bits.val ≤ g.val ∧ g.val < bits.val + 8 ⦄ := by
  unfold link.unpacked_loop0_loop0
  refine loop.spec_decr_nat (fun t => bits.val + 8 - t.2.1.val)
    (fun t => s + t.2.1.val = 8 * t.2.2.val ∧ t.1.val = N % 2 ^ (8 * t.2.2.val) / 2 ^ s ∧
      t.2.1.val < bits.val + 8) _ _ _ ?_ ⟨hs, hh, hb⟩
  rintro ⟨y, g, p⟩ ⟨hs, hh, hb⟩
  dsimp only at hs hh hb
  simp only [link.unpacked_loop0_loop0.body]
  split
  · rename_i hlt
    have hlt : g.val < bits.val := by scalar_tac
    have hpl : p.val < x.val.length := by omega
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨p', hp'⟩
    step as ⟨g', hg'⟩
    have hcl : c.val < 2 ^ 8 := c.hBounds
    have hw' : w.val = c.val := by rw [hw]; simp
    have hu' : u.val = c.val <<< g.val := by
      rw [hu, hw']
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.shiftLeft_eq]
      calc c.val * 2 ^ g.val < 2 ^ 8 * 2 ^ 32 := Nat.mul_lt_mul'' hcl (Nat.pow_lt_pow_right (by norm_num) (by omega))
        _ ≤ _ := by simp [U64.size, U64.numBits]
    have hcN : c.val = N / 2 ^ (s + g.val) % 2 ^ 8 := by
      have := Nunatak.number_digit (bytes x.val) p.val (by simpa using hpl)
      rw [hs, pow_mul, hN]
      refine Eq.trans ?_ this.symm
      simp [bytes, hc]
    have key : z.val = N % 2 ^ (8 * p'.val) / 2 ^ s := by
      rw [hz, UScalar.val_or, hu', hh, hcN, ← hs, Nunatak.join_bits, hs, hp']; rfl
    exact ⟨by omega, key, by omega, by omega⟩
  · rename_i hlt
    have hlt : bits.val ≤ g.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hs, hh, hlt, hb⟩
theorem unpacked_spec (x : Slice U8) (count : Usize) (bits : U32) (h32 : bits.val ≤ 32)
    (hl : count.val * bits.val ≤ 8 * x.val.length) : link.unpacked x count bits ⦃ r =>
      nats r.val = List.ofFn fun i : Fin count.val => bitsAt bits.val (bytes x.val) 0 i ⦄ := by
  set N := number (bytes x.val) with hN
  unfold link.unpacked
  step with Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) 0#u32 count as ⟨out0, h0⟩
  step as ⟨o, ho⟩
  have ho' : o.val = 2 ^ bits.val := by
    rw [ho, Nat.shiftLeft_eq]
    refine (Nat.mod_eq_of_lt ?_).trans (by simp)
    calc _ = 2 ^ bits.val := by simp
      _ < 2 ^ 33 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ _ := by simp [U64.size, U64.numBits]
  have : 0 < 2 ^ bits.val := by positivity
  step as ⟨mask, hmask⟩
  unfold link.unpacked_loop0
  refine index_loop _ (fun i s => s.1.val.length = count.val ∧
    (∀ j < i, (s.1.val[j]!).val = bitsAt bits.val (bytes x.val) 0 j) ∧
    bits.val * i + s.2.2.1.val = 8 * s.2.2.2.val ∧
      s.2.1.val = N % 2 ^ (8 * s.2.2.2.val) / 2 ^ (bits.val * i) ∧ s.2.2.1.val < 8) _ _ _ _ (by simp)
      ⟨by simp [h0], by simp, by simp, by simp [Nat.mod_one], by simp⟩ ?_ ?_
  · rintro i it it' ⟨out, y, g, p⟩ hi e ⟨hlen, hout, hs, hy, hg⟩
    dsimp only at hlen hout hs hy hg
    simp only [link.unpacked_loop0.body, e, bind_tc_ok]
    have hle : (i.val + 1) * bits.val ≤ count.val * bits.val := Nat.mul_le_mul_right _ hi
    step with unpacked_inner x bits N (bits.val * i.val) hN p y g hs hy h32 (by omega)
      (by rw [Nat.add_mul, Nat.mul_comm i.val] at hle; omega) as ⟨y', g', p', hs', hy', hb1, hb2⟩
    step as ⟨z, hz⟩
    step with Nunatak.vec_write out i (by omega) as ⟨_, back, _, hback⟩
    step as ⟨w, hw⟩
    step as ⟨y'', hy''⟩
    step as ⟨g'', hg''⟩
    have hz' : z.val = bitsAt bits.val (bytes x.val) 0 i.val := by
      rw [hz, UScalar.val_and, hmask, ho', Nat.and_two_pow_sub_one_eq_mod, hy', Nunatak.window_mod _ _ _ _ (by omega)]; rfl
    have hw' : w.val = z.val := by
      rw [hw, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (hz' ▸ lt_of_lt_of_le (Nunatak.bitsAt_lt ..) (Nat.pow_le_pow_right (by norm_num) h32))
    refine ⟨_, rfl, by simp [hback, hlen], fun j hj => ?_, by dsimp only; rw [Nat.mul_succ]; omega, ?_, by dsimp only; omega⟩
    · dsimp only
      rw [hback, Nunatak.set_at _ _ _ _ (by omega)]
      split_ifs with c
      · rw [hw', hz', c]
      · exact hout j (by omega)
    · dsimp only; rw [hy'', hy', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; rfl
  · rintro it it' ⟨out, y, g, p⟩ e ⟨hlen, hout, _⟩
    simp only [link.unpacked_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, Nunatak.nats_iff.2 ⟨hlen, fun i => hout i i.isLt⟩⟩
/-- A window of bits that lies within the first n bytes does not see the rest. -/
theorem bitsAt_take (b : ℕ) (x : Bytes) (a n i : ℕ) (h : b * i + b ≤ 8 * n) :
    bitsAt b ((x.drop a).take n) 0 i = bitsAt b x a i := by
  unfold bitsAt
  by_cases hn : n ≤ (x.drop a).length
  · conv_rhs => rw [← List.take_append_drop n (x.drop a), Nunatak.number_append, List.length_take, min_eq_left hn,
      show (256 : ℕ) ^ n = 2 ^ (8 * n) by rw [pow_mul]; rfl, Nunatak.window_add _ _ _ _ _ h]
    rfl
  · rw [List.take_of_length_le (by omega)]; rfl
@[step] theorem unpack_spec (x : Slice U8) (a count : Usize) (bits : U32) (h32 : bits.val ≤ 32)
    (h8 : 8 ∣ count.val * bits.val) (hc : count.val < 2 ^ 26) : link.unpack x a count bits ⦃ r a' =>
    if a.val + count.val * bits.val / 8 ≤ x.val.length then ∃ v, r = .Ok v ∧
      nats v.val = List.ofFn (fun i : Fin count.val => bitsAt bits.val (bytes x.val) a.val i) ∧
      a'.val = a.val + count.val * bits.val / 8
    else r = .Err .Malformed ∧ a' = a ⦄ := by
  unfold link.unpack link.packed_len
  have := usize_big
  have hm : count.val * bits.val < 2 ^ 26 * 32 + 1 := by nlinarith
  step as ⟨b, hb⟩
  have hb' : b.val = bits.val := by rw [hb]; simp
  step as ⟨m, hm'⟩
  step as ⟨n, hn⟩
  have hn' : n.val = count.val * bits.val / 8 := by
    obtain ⟨k, hk⟩ := h8
    rw [hn, hm', hb', hk]; simp; omega
  step as ⟨r, a', h⟩
  rw [hn'] at h
  split at h
  · obtain ⟨s, rfl, hs, ha⟩ := h
    simp only [branch_ok, bind_tc_ok]
    have ls : s.val.length = count.val * bits.val / 8 := by rw [hs]; simp; omega
    step with unpacked_spec s count bits h32 (by rw [ls]; omega) as ⟨v, hv⟩
    rw [if_pos ‹_›]
    refine ⟨v, rfl, hv.trans (congrArg _ (funext fun i => ?_)), ha⟩
    rw [hs, bytes_take, bytes_drop, bitsAt_take]
    have := Nat.mul_le_mul_right bits.val (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul, Nat.mul_comm] at this
    omega
  · obtain ⟨rfl, rfl⟩ := h
    simp only [branch_err, bind_tc_ok, try_err, spec_ok, uncurry']
    rw [if_neg ‹_›]; trivial

theorem pack_eq : link.pack = nunatak.online.pack := by
  funext values bits out
  unfold link.pack nunatak.online.pack link.pack_loop0 nunatak.online.pack_loop0 link.pack_loop0.body
    nunatak.online.pack_loop0.body link.pack_loop0_loop0 nunatak.online.pack_loop0_loop0
  rfl
theorem pack_spec' (values : Slice U32) (bits : U32) (out : alloc.vec.Vec U8) (b : ℕ) (hb : bits.val = b) (h32 : b ≤ 32)
    (hv : ∀ x ∈ values.val, x.val < 2 ^ b) (h8 : 8 ∣ values.val.length * b)
    (hm : out.val.length + values.val.length * b / 8 ≤ Usize.max) :
    link.pack values bits out ⦃ r => bytes r.val =
      bytes out.val ++ le (values.val.length * b / 8) (Nat.ofDigits (2 ^ b) (nats values.val)) ⦄ :=
  pack_eq ▸ Nunatak.pack_spec' values bits out b hb h32 hv h8 hm
@[step] theorem pack_spec {n : ℕ} (values : Slice U32) (bits : U32) (out : alloc.vec.Vec U8) (v : Fin n → ℕ)
    (hn : nats values.val = List.ofFn v) (h32 : bits.val ≤ 32) (hv : ∀ i, v i < 2 ^ bits.val) (h8 : 8 ∣ n * bits.val)
    (hm : out.val.length + n * bits.val / 8 ≤ Usize.max) :
    link.pack values bits out ⦃ r => bytes r.val = bytes out.val ++ bitPack bits.val v ⦄ :=
  pack_eq ▸ Nunatak.pack_spec values bits out v hn h32 hv h8 hm

end Refine.Stateless

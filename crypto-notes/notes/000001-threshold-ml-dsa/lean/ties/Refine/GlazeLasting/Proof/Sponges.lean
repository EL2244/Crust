import Refine.GlazeLasting.Proof.Sponges.Soak
import Refine.Mldsa.Proof.Wipe
/-! # The calls of lanes.rs -/
noncomputable section
namespace Refine.GlazeLasting.Sponges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open Glaze (Flow Words64 label)
open GlazeJoined (zeros)
open GlazeJoined.Tree (W get_W put_W)

theorem append_spec (x : Slice (Slice U8)) (hx : ∀ p ∈ x.val, p.length < 2 ^ 28) (n : ℕ) : ∀ (out : alloc.vec.Vec U8) (i : Usize), i.val + n = x.val.length →
    out.length + n * 2 ^ 28 < 2 ^ 32 → lanes.append out x i ⦃ r => bytes r.val = bytes out.val ++ ((parts x.val).drop i.val).flatten ∧
      r.length ≤ out.length + n * 2 ^ 28 ⦄ := by
  have := usize_big
  induction n with
  | zero =>
    intro out i hi _
    rw [lanes.append, if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simp
  | succ n ih =>
    intro out i hi h
    have hlt : i.val < x.val.length := by omega
    rw [lanes.append, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    have := hx s (hs ▸ List.getElem_mem hlt)
    step
    step as ⟨o, ho⟩
    step as ⟨j, hj⟩
    have lo : o.length = out.length + s.length := by simp [ho]
    refine spec_mono (ih o j (by omega) (by omega)) fun z hz => ⟨?_, by omega⟩
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt), hz.1]
    simp [parts, hs, hj, ho]
theorem resize_bytes (x : List U8) (n : ℕ) : bytes (x.resize n 0#u8) = (bytes x ++ zeros n).take n := by
  simp only [List.resize, zeros]
  split
  · rw [bytes_append, bytes_take, List.take_append]; simp [bytes]; exact .inr rfl
  · omega
theorem bytes_run {s l} (x : Slice (Slice U8)) (h : Spells s l) (hx : Parts 28 x) :
    lanes.prefix_bytes s x ⦃ r => bytes r.val = prefixOf l (parts x.val) ⦄ := by
  unfold lanes.prefix_bytes
  have := usize_big
  have e : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 h.1
  step with e as ⟨t, ht⟩
  step as ⟨o, ho⟩
  step as ⟨o1, h1⟩
  have b1 : bytes o1.val = (label l ++ zeros 32).take 32 := by rw [h1, resize_bytes, ho, ht]
  have l1 : o1.val.length = 32 := by rw [← bytes_length, b1]; simp [zeros]
  have := hx.1
  refine spec_bind (append_spec x hx.2 x.val.length o1 0#usize (by simp) (by simp only [Slice.length, alloc.vec.Vec.length] at *; omega)) fun o2 ⟨h2, l2⟩ => ?_
  have l3 : o2.val.length ≤ 32 + 8 * 2 ^ 28 := by simp only [Slice.length, alloc.vec.Vec.length] at *; omega
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun i1 hi1 => ?_
  simp only [rate_val, vec_len_val] at hi1
  refine spec_bind (Usize.mul_spec (by rw [rate_val]; omega)) fun i2 hi2 => ?_
  simp only [rate_val] at hi2
  step as ⟨r, hr⟩
  rw [hr, resize_bytes, prefixOf, ← b1, ← List.drop_zero (l := parts x.val), ← show _ = bytes o1.val ++ ((parts x.val).drop 0).flatten from h2,
    List.take_append, List.take_of_length_le (by simp; omega)]
  simp only [zeros, List.take_replicate, bytes_length]
  congr 2; omega
theorem after_spec (b : Slice U8) (h : 136 ∣ b.length) : lanes.Prefix.after b ⦃ r => IsPrefix r (bytes b.val) ⦄ := by
  unfold lanes.Prefix.after lanes.Prefix.after_loop
  refine spec_bind (Usize.div_spec _ (by simp)) fun n hn => ?_
  simp only [rate_val, Slice.len_val] at hn
  refine spec_bind (Pₘ := fun r => st r = absorbP 136 12 (bytes b.val)) ?_ fun r hr => (spec_ok _).2 ⟨by simpa using h, hr⟩
  refine index_loop _ (fun k r => st r = blocks 136 (keccakP 12) (bytes b.val) k) _ _ _ _ (by simp) st_zero ?_ ?_
  · intro k it it' r hk e hr
    simp only [lanes.Prefix.after_loop.body, e, bind_tc_ok]
    refine spec_bind (soak_spec r b k (by omega)) fun r1 h1 => spec_bind (Mldsa.keccak_p_spec r1 12#usize (by simp)) fun r2 h2 => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [blocks_succ, ← hr, ← h1, h2]; rfl⟩
  · intro it it' r e hr
    simp only [lanes.Prefix.after_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [hr, absorbP_eq, bytes_length, hn]⟩
theorem prefix_whole (l x) : 136 ∣ (prefixOf l x).length := by simp only [prefixOf, zeros, List.length_append, List.length_replicate]; omega
theorem new_run {s l} (x : Slice (Slice U8)) (h : Spells s l) (hx : Parts 28 x) :
    lanes.Prefix.new s x ⦃ r => IsPrefix r (prefixOf l (parts x.val)) ⦄ := by
  unfold lanes.Prefix.new
  refine spec_bind (bytes_run x h hx) fun v hv => spec_mono (after_spec _ ?_) fun r hr => by simpa [hv] using hr
  have := prefix_whole l (parts x.val)
  rw [← hv, bytes_length] at this
  simpa using this

/-- The state before the first permutation, word by word. -/
def opened (A : State) (h : Lane) (s : ℕ → Lane) (w : ℕ) : Lane :=
  lane A w ^^^ (if w = 0 then h else if w < 5 then s (w - 1) else if w = 5 then 31#64 else if w = 16 then 128#64 <<< 56 else 0#64)
theorem turbo_at {pre A Z} (hp : 136 ∣ pre.length) (hA : A = absorbP 136 12 pre) (h : U64) (s : ℕ → U64)
    (hZ : ∀ w < 25, lane Z w = opened A h.bv (fun i => (s i).bv) w) (j : ℕ) :
    turbo pre h.val ((List.range 4).flatMap fun w => le 8 (s w).val) j = readByte ((keccakP 12)^[j / 136] (keccakP 12 Z)) (j % 136) := by
  have num (u : U64) : u.val = number (le 8 u.val) := by rw [number_le, Nat.mod_eq_of_lt (by scalar_tac)]
  have l : (pre ++ le 8 h.val ++ (List.range 4).flatMap fun w => le 8 (s w).val).length % 136 = 40 := by simp [List.range_succ]; omega
  rw [turbo, turboShake256, spongeP, absorbP_pad (by omega) _ _ (by decide), l, List.append_assoc,
    taken_run (by omega) _ _ _ (by simp [List.range_succ]; omega), taken_whole _ _ (by omega), ← hA, show pre.length % 136 = 8 * 0 by omega]
  refine congrArg (fun Y => readByte ((keccakP 12)^[j / 136] (keccakP 12 Y)) (j % 136)) (Eq.symm ?_)
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, xorAt_append,
    le_length, List.length_append]
  rw [xorAt_number _ 0 _ (by simp) h (num h), xorAt_number _ 1 _ (by simp) _ (num (s 0)), xorAt_number _ 2 _ (by simp) _ (num (s 1)),
    xorAt_number _ 3 _ (by simp) _ (num (s 2)), xorAt_number _ 4 _ (by simp) _ (num (s 3))]
  refine lane_ext fun w hw => ?_
  have k4 : BitVec.ofNat 64 (0x1F : Fin 256) <<< (8 * (40 % 8)) = 31#64 := by decide
  have k8 : BitVec.ofNat 64 (0x80 : Fin 256) <<< (8 * ((136 - 1) % 8)) = 128#64 <<< 56 := by decide
  rw [hZ w hw, opened]
  simp only [xorByte, k4, k8, lane_set]
  interval_cases w <;> simp

theorem squeeze_run {p pre} (head : U64) (seed : Array U8 32#usize) (out : Slice U8) (h : IsPrefix p pre) : lanes.Prefix.squeeze p head seed out ⦃ r =>
    r.length = out.length ∧ bytes r.val = read (turbo pre head.val (bytes seed.val)) 0 out.length ⦄ := by
  let s (w : ℕ) : U64 := ⟨BitVec.ofNat 64 (number (((bytes seed.val).drop (8 * w)).take 8))⟩
  have sv (w : ℕ) : (s w).val = number (((bytes seed.val).drop (8 * w)).take 8) := Nat.mod_eq_of_lt
    ((number_lt _).trans_le (by rw [show 2 ^ 64 = 256 ^ 8 by norm_num]; exact Nat.pow_le_pow_right (by omega) (by simp)))
  have all : bytes seed.val = (List.range 4).flatMap fun w => le 8 (s w).val := by
    have one (w : ℕ) (hw : w < 4) : le 8 (s w).val = ((bytes seed.val).drop (8 * w)).take 8 := by
      rw [sv]; convert le_number _; simp; omega
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    rw [one 0 (by omega), one 1 (by omega), one 2 (by omega), one 3 (by omega), List.drop_zero, ← List.take_add, ← List.take_add, ← List.take_add,
      List.take_of_length_le (by simp)]
  unfold lanes.Prefix.squeeze
  simp only [lift, bind_tc_ok]
  step with get_W p 0#usize (by simp) as ⟨u, hu⟩
  step with put_W p 0#usize (u ^^^ head) (by simp) as ⟨a, ha⟩
  have first : lanes.Prefix.squeeze_loop0 ⟨0#usize, 4#usize⟩ seed a ⦃ r => ∀ w, W r w = if 1 ≤ w ∧ w < 5 then W a w ^^^ (s (w - 1)).bv else W a w ⦄ := by
    unfold lanes.Prefix.squeeze_loop0
    refine index_loop _ (fun k r => ∀ w, W r w = if 1 ≤ w ∧ w < k + 1 then W a w ^^^ (s (w - 1)).bv else W a w) _ _ _ _ (by simp)
      (fun w => by rw [if_neg (by simp; omega)]) ?_ ?_
    · intro k it it' r hk e hr
      have hk : k.val < 4 := hk
      simp only [lanes.Prefix.squeeze_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (word_run _ k (by simp; omega)) fun v hv => ?_
      step as ⟨i, hi⟩
      step with get_W r i (by simp; omega) as ⟨y, hy⟩
      step with put_W r i (y ^^^ v) (by simp; omega) as ⟨r', hr'⟩
      refine ⟨_, rfl, fun w => ?_⟩
      rw [hr', hr]
      by_cases c : w = i.val
      · rw [if_pos c, if_pos (by omega), show v = s (w - 1) from UScalar.eq_of_val_eq (by rw [hv, sv, show w - 1 = k.val by omega]; simp)]
        exact congrArg (· ^^^ _) (hy.trans (by rw [hr, if_neg (by omega), c]))
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · intro it it' r e hr
      simp only [lanes.Prefix.squeeze_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, hr⟩
  refine spec_bind first fun a1 h1 => ?_
  step with get_W a1 5#usize (by simp) as ⟨v, hv⟩
  step with put_W a1 5#usize (v ^^^ UScalar.cast .U64 lanes.DOMAIN) (by simp) as ⟨a2, h2⟩
  step as ⟨t, _, ht⟩
  refine spec_bind words_spec fun n hn => ?_
  step as ⟨i7, h7⟩
  step with get_W a2 i7 (by simp; omega) as ⟨y, hy⟩
  step with put_W a2 i7 (y ^^^ t) (by simp; omega) as ⟨a3, h3⟩
  have hZ : ∀ w < 25, lane (st a3) w = opened (st p) head.bv (fun i => (s i).bv) w := by
    intro w hw
    have d : (UScalar.cast .U64 lanes.DOMAIN).bv = 31#64 := by unfold lanes.DOMAIN; rfl
    have e1 : U64.bv (y ^^^ t) = y.bv ^^^ 128#64 <<< 56 := congrArg (y.bv ^^^ ·) ht
    have e2 : U64.bv (v ^^^ UScalar.cast .U64 lanes.DOMAIN) = v.bv ^^^ 31#64 := congrArg (v.bv ^^^ ·) d
    have e3 : U64.bv (u ^^^ head) = u.bv ^^^ head.bv := rfl
    rw [lane_st _ _ hw, opened, lane_st _ _ hw]
    show W a3 w = W p w ^^^ _
    rw [show i7.val = 16 by omega] at h3 hy
    simp only [h3, e1, hy, h2, e2, hv, h1, ha, e3, hu]
    interval_cases w <;> simp
  have f := turbo_at h.1 h.2 head s hZ
  rw [← all] at f
  generalize turbo pre head.val (bytes seed.val) = F at *
  have second : lanes.Prefix.squeeze_loop1 ⟨0#usize, out.len⟩ out a3 ⦃ r _ => r.length = out.length ∧ bytes r.val = read F 0 out.length ⦄ := by
    unfold lanes.Prefix.squeeze_loop1
    refine index_loop _ (fun k (q : Slice U8 × Array U64 25#usize) => q.1.length = out.length ∧ (∀ j < k, byte q.1.val[j]! = F j) ∧
      st q.2 = (keccakP 12)^[(k + 135) / 136] (st a3)) _ _ _ _ (by simp) ⟨rfl, fun _ h => by simp at h, rfl⟩ ?_ ?_
    · rintro i it it' ⟨o, z⟩ hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hi : i.val < out.length := by simpa using hi
      have one : lanes.byte z i ⦃ b z' => byte b = F i.val ∧ st z' = (keccakP 12)^[(i.val + 1 + 135) / 136] (st a3) ⦄ := by
        unfold lanes.byte
        refine spec_bind (Usize.rem_spec _ (by simp)) fun m hm => ?_
        have turn : (if m = 0#usize then mldsa.keccak.keccak_p z 12#usize else ok z) ⦃ z' => st z' = (keccakP 12)^[i.val / 136 + 1] (st a3) ⦄ := by
          simp only [rate_val] at hm
          split
          · next c =>
            have : m.val = 0 := by rw [c]; rfl
            refine spec_mono (Mldsa.keccak_p_spec z 12#usize (by simp)) fun z' hz => ?_
            rw [hz, g3, Function.iterate_succ_apply', show (i.val + 135) / 136 = i.val / 136 by omega]; rfl
          · next c =>
            have : m.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
            exact (spec_ok _).2 (by rw [g3, show (i.val + 135) / 136 = i.val / 136 + 1 by omega])
        refine spec_bind turn fun z' hz => ?_
        refine spec_bind (Usize.rem_spec _ (by simp)) fun i2 e2 => ?_
        simp only [rate_val] at e2
        step as ⟨i3, e3⟩
        step with get_W z' i3 (by simp; omega) as ⟨x, hx⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨x', _, hx'⟩
        step as ⟨b, hb⟩
        refine ⟨?_, by rw [hz, show (i.val + 1 + 135) / 136 = i.val / 136 + 1 by omega]⟩
        rw [f, ← Function.iterate_succ_apply, ← hz]
        refine readByte_cast _ _ x' b ?_ (by rw [hb]; simp [UScalar.cast_val_eq])
        rw [show U64.bv x' = _ from hx', hx, lane_st _ _ (by omega), e6, e5, e3, e2, show i.val % 136 % 8 = i.val % 8 by omega]; rfl
      simp only [lanes.Prefix.squeeze_loop1.body, e, bind_tc_ok]
      step with one as ⟨b, z', o1, o2⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, by simp [ho, g1], fun j hj => ?_, o2⟩
      by_cases c : j = i.val
      · rw [c, ← o1, ho]; simp_lists
      · rw [← g2 j (by omega), ho]; simp_lists
    · rintro it it' ⟨o, z⟩ e ⟨g1, g2, g3⟩
      simp only [lanes.Prefix.squeeze_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, g1, List.ext_getElem (by simpa [Mldsa.read] using g1) fun j h1 h2 => ?_⟩
      have := g2 j (by simpa [Mldsa.read] using h2)
      rw [getElem!_pos _ j (by simpa using h1)] at this
      simpa [Mldsa.read, bytes] using this
  step with second as ⟨o, z, g1, g2⟩
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) z
  simp only [hb, bind_tc_ok]
  exact (spec_ok _).2 ⟨g1, g2⟩

variable {L N : Usize}
/-- One word takes the xor with x. -/
theorem xor_V {β : Type} (a : Array (Array U64 L) N) (w l : Usize) (hw : w.val < N.val) (hl : l.val < L.val) (x : U64)
    (k : (Array U64 L → Array (Array U64 L) N) → Array U64 L → Result β) (post : β → Prop)
    (hk : ∀ back y, (∀ m j, V (back y) m j = if m = w.val ∧ j = l.val then V a m j ^^^ x.bv else V a m j) → k back y ⦃ post ⦄) :
    (do let a1 ← Array.index_usize a w
        let i ← Array.index_usize a1 l
        let (a2, back) ← Array.index_mut_usize a w
        let y ← Array.update a2 l (i ^^^ x)
        k back y) ⦃ post ⦄ :=
  get_V a w l hw hl _ _ fun u hu => put_V a w l hw hl _ _ _ fun back y h => hk back y fun m j => by
    rw [h]; split
    · next c => rw [c.1, c.2, ← hu]; rfl
    · rfl
theorem start_run {p pre} (four : lanes.Sponges L) (heads : Array U64 L) (seeds : Array (Array U64 L) 4#usize) (h : IsPrefix p pre) :
    four.start p heads seeds ⦃ r => ∀ l < L.val,
      AtBlock r l (turbo pre heads.val[l]!.val ((List.range 4).flatMap fun w => le 8 (seeds.val[w]!.val[l]!).val)) 0 ⦄ := by
  have load : lanes.Sponges.start_loop0 ⟨0#usize, 25#usize⟩ four p ⦃ r => ∀ w < 25, ∀ l < L.val, V r.state w l = W p w ⦄ := by
    unfold lanes.Sponges.start_loop0
    refine index_loop _ (fun k (q : lanes.Sponges L × lanes.Prefix) => q.2 = p ∧ ∀ w < k, ∀ l < L.val, V q.1.state w l = W p w) _ _ _ _ (by simp)
      ⟨rfl, fun _ h => by simp at h⟩ ?_ ?_
    · rintro w it it' ⟨q, p'⟩ hw e ⟨rfl, g⟩
      have hw : w.val < 25 := hw
      simp only [lanes.Sponges.start_loop0.body, e, bind_tc_ok]
      step with get_W p' w (by simpa using hw) as ⟨u, hu⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, rfl, fun m hm l hl => ?_⟩
      show V a m l = _
      rw [ha, V, Array.set_val_eq]
      by_cases c : m = w.val
      · rw [c, getElem!_pos (List.set _ _ _) _ (by simpa using hw), List.getElem_set_self, ← hu, W, Array.repeat_val, getElem!_pos _ _ (by simpa using hl)]
        simp
      · rw [← g m (by omega) l hl, V]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
    · rintro it it' ⟨q, p'⟩ e ⟨-, g⟩
      simp only [lanes.Sponges.start_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  have seed (a : States L) (l : Usize) (hl : l.val < L.val) : lanes.Sponges.start_loop1_loop0 ⟨0#usize, 4#usize⟩ a seeds l ⦃ r =>
      ∀ w j, V r w j = if (1 ≤ w ∧ w < 5) ∧ j = l.val then V a w j ^^^ V seeds (w - 1) j else V a w j ⦄ := by
    unfold lanes.Sponges.start_loop1_loop0
    refine index_loop _ (fun k r => ∀ w j, V r w j = if (1 ≤ w ∧ w < k + 1) ∧ j = l.val then V a w j ^^^ V seeds (w - 1) j else V a w j) _ _ _ _ (by simp)
      (fun w j => by rw [if_neg (by simp; omega)]) ?_ ?_
    · intro k it it' r hk e hr
      have hk : k.val < 4 := hk
      simp only [lanes.Sponges.start_loop1_loop0.body, e, bind_tc_ok, lift]
      refine get_V seeds k l hk hl _ _ fun v hv => ?_
      step as ⟨i, hi⟩
      refine xor_V r i l (by simp; omega) hl v _ _ fun back y g => (spec_ok _).2 ⟨_, rfl, fun w j => ?_⟩
      rw [g, hr]
      by_cases c : w = i.val ∧ j = l.val
      · rw [if_pos c, if_neg (by omega), if_pos (by omega), hv, show w - 1 = k.val by omega, c.2]
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · intro it it' r e hr
      simp only [lanes.Sponges.start_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, hr⟩
  unfold lanes.Sponges.start lanes.Sponges.start_loop1
  refine spec_bind load fun s1 h1 => spec_bind (Pₘ := fun (r : lanes.Sponges L) => ∀ w < 25, ∀ l < L.val,
    V r.state w l = opened (st p) (W heads l) (fun i => V seeds i l) w) ?_ fun s2 h2 => spec_mono (next_run s2) fun r hr l hl => ?_
  · refine index_loop _ (fun k (r : lanes.Sponges L) => ∀ w < 25, ∀ l < L.val,
      V r.state w l = if l < k then opened (st p) (W heads l) (fun i => V seeds i l) w else W p w) _ _ _ _ (by simp)
      (fun w hw l hl => by rw [if_neg (by simp)]; exact h1 w hw l hl) ?_ ?_
    · intro l it it' r hl e hr
      simp only [lanes.Sponges.start_loop1.body, e, bind_tc_ok, lift]
      step with get_W heads l hl as ⟨u, hu⟩
      refine xor_V r.state 0#usize l (by simp) hl u _ _ fun b1 y1 g1 => spec_bind (seed _ l hl) fun a4 g2 => ?_
      refine xor_V a4 5#usize l (by simp) hl _ _ _ fun b3 y3 g3 => ?_
      step as ⟨t, _, ht⟩
      refine spec_bind words_spec fun n hn => ?_
      step as ⟨i8, h8⟩
      refine xor_V _ i8 l (by simp; omega) hl t _ _ fun b4 y4 g4 => (spec_ok _).2 ⟨_, rfl, fun w hw j hj => ?_⟩
      have d : U64.bv (UScalar.cast .U64 lanes.DOMAIN) = 31#64 := by unfold lanes.DOMAIN; rfl
      show V (b4 y4) w j = _
      rw [g4, g3, g2, g1, hr w hw j hj, d, hu, show U64.bv t = 128#64 <<< 56 from ht, show i8.val = 16 by omega]
      by_cases c : j = l.val
      · subst c
        rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), opened, lane_st _ _ hw]
        show _ = W p w ^^^ _
        interval_cases w <;> simp
      · simp only [c, and_false, if_false]
        exact if_congr (by omega) rfl rfl
    · intro it it' r e hr
      simp only [lanes.Sponges.start_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, fun w hw l hl => by rw [hr w hw l hl, if_pos hl]⟩
  · exact ⟨_, turbo_at h.1 h.2 heads.val[l]! (fun w => seeds.val[w]!.val[l]!) fun w hw => by rw [lane_at _ _ _ hw, h2 w hw l hl]; rfl, hr l hl⟩
theorem words_at {four : lanes.Sponges L} {l f k w} (h : AtBlock four l f k) (hw : w < 17) :
    (four.state.val[w]!.val[l]!).val = number (read f (136 * k + 8 * w) 8) := by
  obtain ⟨Z, hf, hs⟩ := h
  have e : read f (136 * k + 8 * w) 8 = read (readByte (stateAt four.state l)) (8 * w) 8 := by
    refine congrArg List.ofFn (funext fun j => ?_)
    have := j.isLt
    rw [hf, hs, show (136 * k + 8 * w + j.val) / 136 = k by omega, show (136 * k + 8 * w + j.val) % 136 = 8 * w + j.val by omega]
  rw [e, ← read_word, lane_at _ _ _ (by omega)]; rfl

theorem claim : Sponges.Claim := fun _ =>
  ⟨bytes_run, new_run, word_run, squeeze_run, fun L => by simp [lanes.Sponges.empty], start_run,
    fun four => spec_mono (next_run four) fun r hr l hl f k ⟨Z, hf, hs⟩ => ⟨Z, hf, by rw [hr l hl, hs, Function.iterate_succ_apply']⟩, words_at⟩

end Refine.GlazeLasting.Sponges

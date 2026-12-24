import Refine.SeedEngine.Proof.Lanes
import Refine.SeedEngine.Proof.Hash
import Refine.Mldsa.Proof.Scalar
/-! # Spare strings -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

theorem find_none (f : ℕ → ℕ) (p : ℕ → Bool) (n : ℕ) (h : ∀ i < n, p (f i) = false) : ((List.range n).map f).find? p = none := by
  simpa using h
theorem find_some (f : ℕ → ℕ) (p : ℕ → Bool) (n k : ℕ) (h : ∀ i < k, p (f i) = false) (hk : k < n) (e : p (f k) = true) :
    ((List.range n).map f).find? p = some (f k) := by
  rw [List.find?_map, (List.find?_range_eq_some (p := p ∘ f)).2 ⟨e, List.mem_range.2 hk, fun j hj => by simpa using h j hj⟩]; rfl
/-- String number i of four bytes, cut to its low bits. -/
def cutAt (short : Bool) (b : Bytes) (i : ℕ) : ℕ := number ((b.drop (4 * i)).take 4) % 2 ^ (if short then 10 else 23)
theorem firstGood_eq (short : Bool) (b : Bytes) :
    firstGood short b = ((List.range (b.length / 4)).map (cutAt short b)).find? (· < if short then 1021 else q) := rfl
theorem firstGood_append {short : Bool} {b : Bytes} {x : ℕ} (c : Bytes) (h : b.length % 4 = 0) (e : firstGood short b = some x) :
    firstGood short (b ++ c) = some x := by
  rw [firstGood_eq] at *
  rw [List.length_append, show (b.length + c.length) / 4 = b.length / 4 + c.length / 4 by omega, List.range_add, List.map_append,
    List.find?_append, List.map_congr_left (g := cutAt short b), e]
  · rfl
  · intro i hi
    have := List.mem_range.1 hi
    rw [cutAt, cutAt, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem four_bytes {l : List U8} {i j1 j2 j3 : ℕ} {y0 y1 y2 y3 : U8} {p0 p1 p2 p3} (f1 : j1 = i + 1) (f2 : j2 = i + 2) (f3 : j3 = i + 3)
    (e0 : y0 = l[i]'p0) (e1 : y1 = l[j1]'p1) (e2 : y2 = l[j2]'p2) (e3 : y3 = l[j3]'p3) :
    ((bytes l).drop i).take 4 = bytes [y0, y1, y2, y3] := by
  subst f1 f2 f3 e0 e1 e2 e3
  rw [← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rfl
theorem good_loop (b : Slice U8) (short : Bool) (bits stop : U32) (h : b.val.length % 4 = 0)
    (h1 : bits.val = 2 ^ (if short then 10 else 23) - 1) (h2 : stop.val = if short then 1021 else q) :
    long.first_good_loop b none 0#usize bits stop ⦃ o => o.map (·.val) = firstGood short (bytes b.val) ⦄ := by
  unfold long.first_good_loop
  refine loop.spec_decr_nat (fun x => b.val.length - x.2.val) (fun x => x.2.val % 4 = 0 ∧ x.2.val ≤ b.val.length ∧
    ((x.1 = none ∧ ∀ i < x.2.val / 4, ¬ cutAt short (bytes b.val) i < stop.val) ∨
      x.2.val = b.val.length ∧ x.1.map (·.val) = firstGood short (bytes b.val))) _ _ _ ?_ (by simp)
  rintro ⟨o, a⟩ ⟨i1, i2, i3⟩
  dsimp only at i1 i2 i3
  unfold long.first_good_loop.body
  dsimp only
  split
  · rename_i hlt
    have hl : a.val + 4 ≤ b.val.length := by scalar_tac
    obtain ⟨rfl, i3⟩ | ⟨_, -⟩ := i3
    swap
    · omega
    step as ⟨y0, e0⟩
    step as ⟨j1, f1⟩
    step as ⟨y1, e1⟩
    step as ⟨j2, f2⟩
    step as ⟨y2, e2⟩
    step as ⟨j3, f3⟩
    step as ⟨y3, e3⟩
    step as ⟨w, ew⟩
    step as ⟨x, ex, _⟩
    step as ⟨a', ea⟩
    step as ⟨c, ec⟩
    have hx : x.val = cutAt short (bytes b.val) (a.val / 4) := by
      rw [ex, UScalar.val_and, h1, Nat.and_two_pow_sub_one_eq_mod, cutAt, show 4 * (a.val / 4) = a.val by omega, 
        four_bytes f1 f2 f3 e0 e1 e2 e3, ← fromLE_toNat]
      exact congrArg (· % _) (congrArg BitVec.toNat ew)
    split
    · refine (spec_ok _).2 ⟨by simpa using h, by simp, .inr ⟨by simp, ?_⟩, by simp; omega⟩
      rw [firstGood_eq, find_some _ _ _ (a.val / 4) (fun i hi => by simpa [← h2] using i3 i hi) (by simp; omega)
        (by simp only [← hx, ← h2]; scalar_tac), ← hx]; rfl
    · refine (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, .inl ⟨rfl, fun i hi => ?_⟩, by dsimp only; omega⟩
      dsimp only at hi
      by_cases k : i = a.val / 4
      · rw [k, ← hx]; scalar_tac
      · exact i3 i (by omega)
  · refine (spec_ok _).2 ?_
    rcases i3 with ⟨rfl, i3⟩ | ⟨-, i3⟩
    · rw [firstGood_eq, find_none _ _ _ fun i hi => by simpa [← h2] using i3 i (by simp at hi; scalar_tac)]; rfl
    · exact i3
theorem first_good_spec (b : Slice U8) (short : Bool) (h : b.val.length % 4 = 0) :
    long.first_good b short ⦃ o => o.map (·.val) = firstGood short (bytes b.val) ⦄ := by
  unfold long.first_good
  cases short
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    exact good_loop b false _ _ h (by rw [ey, ex]; simp [U32.size, U32.numBits]) (by unfold mldsa.ring.Q; rfl)
  · simp only [if_true, bind_tc_ok]
    exact good_loop b true _ _ h rfl (by unfold fp.MOD; rfl)
/-- The 16 bytes of a number with a high word h and a low word s. -/
theorem counter_bytes {v : List U8} {x a b : U128} {h : ℕ} {s : Usize} (hv : v = x.bv.toLEBytes.map (@UScalar.mk .U8)) (hx : x.val = (a ||| b).val)
    (ha : a.val = h <<< 64 % U128.size) (hb : b = UScalar.cast .U128 s) (hh : h < 2 ^ 32) : bytes v = le 16 (2 ^ 64 * h + s.val) := by
  have hs : s.val < 2 ^ 64 := by have := usize_small; scalar_tac
  have e : b.val = s.val := by rw [hb]; scalar_tac
  rw [hv, toLE_bytes 16 x.bv, show x.bv.toNat = x.val from rfl, hx, UScalar.val_or, ha, e, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega), Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hs]
theorem counter_block (aes : Cipher) (key : Bytes) (i : ℕ) : read (counter aes key) (16 * i) 16 = List.ofFn (aes key (le 16 i)) := by
  refine congrArg List.ofFn (funext fun j => ?_)
  have := j.isLt
  simp only [counter]
  rw [show (16 * i + j.val) / 16 = i by omega]
  exact congrArg _ (Fin.ext (by simp))
theorem counters_spec (s : Usize) (short : Bool) (c : Array (Array U8 16#usize) 8#usize) :
    long.spares_loop ⟨0#usize, 8#usize⟩ s short c ⦃ r =>
      ∀ a < 8, bytes (r.val[a]!).val = le 16 (2 ^ 64 * (a + 1 + 8 * short.toNat) + s.val) ⦄ := by
  unfold long.spares_loop
  refine spec_mono (fill_loop _ (fun a (v : Array U8 16#usize) => bytes v.val = le 16 (2 ^ 64 * (a + 1 + 8 * short.toNat) + s.val)) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h a ha => h.1 a (by simp) (by simpa)
  · intro n it it' x _ hi e _ _
    simp only [long.spares_loop.body, e, bind_tc_ok]
    have hi' : n.val < 8 := by simpa using hi
    have := Bool.toNat_le short
    step*
    refine ⟨a1, ?_, by rw [a2_post]⟩
    rw [counter_bytes a1_post i7_post i5_post i6_post (by scalar_tac), show i4.val = n.val + 1 + 8 * short.toNat by scalar_tac]
  · intro it it' x e
    simp [long.spares_loop.body, e]
theorem flat_length (l : List (Array U8 16#usize)) : (l.flatMap (·.val)).length = 16 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, a.property]; simp; omega
theorem flat_spec (s : Slice (Array U8 16#usize)) (h : s.val.length = 8) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by rw [flat_length, h]; scalar_tac)]
  simp
theorem flat_mut (s : Slice (Array U8 16#usize)) (h : s.val.length = 8) : core.slice.SliceArray.as_flattened_mut s ⦃ r back =>
    r.val.length = 128 ∧ ∀ y, y.val.length = 128 → (back y).val.length = 8 ∧ (back y).val.flatMap (·.val) = y.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  step with flat_spec s h as ⟨f, hf⟩
  refine ⟨by rw [hf, flat_length, h], fun y hy => ⟨by simp [h], ?_⟩⟩
  have e : ∀ n ≤ 8, ((List.range n).map fun i => (y.val.drop (16 * i)).take 16).flatten = y.val.take (16 * n) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega), Nat.mul_succ, List.take_add]; simp
  refine Eq.trans ?_ ((e 8 le_rfl).trans (List.take_of_length_le hy.le))
  rw [List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp [h]) fun i hi _ => ?_)
  have hi' : i < 8 := by simpa [h] using hi
  simp only [Slice.from_val, List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  rw [dif_pos (by simp; omega)]
  simp
theorem spares_spec [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) (s : Usize) (short : Bool)
    (held : Array (Array U8 16#usize) 8#usize) :
    long.spares form key s short held ⦃ r => bytes (r.val.flatMap (·.val)) = spares aes form (bytes key.val) short s.val ⦄ := by
  unfold long.spares
  cases form
  · dsimp only
    step with counters_spec as ⟨c, hc⟩
    step as ⟨k, hk, hk'⟩
    rw [A.new k (by simpa using hk'), bind_tc_ok]
    step as ⟨s1, h1⟩
    step as ⟨s2, back, h2, h3⟩
    step with A.encrypt ⟨k.val⟩ s1 s2 (by simp [h1, h2]) as ⟨s3, h4⟩
    have hl : s3.val.length = 8 := by simpa [h1] using congrArg List.length h4
    rw [h3, Array.from_slice_val _ _ (by simpa using hl), bytes, List.map_flatMap, List.flatMap_def, spares, List.flatMap_def]
    refine congrArg List.flatten (h4.trans (List.ext_getElem (by simp [h1]) fun a ha _ => ?_))
    have ha' : a < 8 := by simpa [h1] using ha
    simp only [List.getElem_map, List.getElem_range, longTape, counter_block, ← hc a ha', h1, Array.val_to_slice, hk, List.slice,
      List.drop_zero, bytes_take]
    rw [getElem!_pos]
  · dsimp only
    have := Bool.toNat_le short
    have hl : Label "seed-engine/long" := ⟨by decide +kernel, by decide +kernel⟩
    generalize s = at'
    step*
    step with flat_mut s4 (by simp [s4_post]) as ⟨s5, back, h5, h6⟩
    step as ⟨_, s6, h7, h8, _⟩
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa using (h6 s6 (by omega)).1), (h6 s6 (by omega)).2, h8, h5, spares]
    have : joined s2 = bytes key.val ++ le 16 (2 ^ 64 * (1 + short.toNat) + at'.val) := by
      rw [← i_post, ← i1_post, ← counter_bytes number_post i4_post i2_post i3_post (by scalar_tac)]
      simp [joined, parts, s2_post, s_post, s1_post]
    refine read_congr fun k hk => ?_
    simp only [longTape]
    rw [this, (Refine.Mldsa.Sponge.mul_add_div' 1088 _ k (by omega)).1, (Refine.Mldsa.Sponge.mul_add_div' 1088 _ k (by omega)).2, Nat.zero_add]
theorem each_ends {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_blocks (a : Array (Array U8 16#usize) 8#usize) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ (fun _ => spec_bind (each_ends _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial) _)
    fun _ _ => (spec_ok _).2 trivial
theorem spare_spec [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) (s : Usize) (short : Bool) :
    long.spare form key s short ⦃ x => x.val = spare aes form (bytes key.val) short s.val ⦄ := by
  unfold long.spare
  step with spares_spec A as ⟨h, eh⟩
  step as ⟨t, et⟩
  step with flat_spec t (by simp [et]) as ⟨f, ef⟩
  step with first_good_spec f short (by rw [ef, flat_length]; omega) as ⟨o, eo⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (wipe_blocks h) fun _ _ => (spec_ok _).2 ?_
  rw [spare, ← eh, ← Array.val_to_slice h, ← et, ← ef, ← eo]
  cases o <;> rfl
theorem p_spec : prime.P ⦃ r => r.val = wideP ⦄ := by
  unfold prime.P
  step*
  simp [*, wideP, q, U64.size, U64.numBits]
theorem fitsWide_spec (x : U64) : prime.fits x ⦃ r => r = decide (x.val < wideRoom) ⦄ := by
  unfold prime.fits prime.ROOM
  simp only [bind_assoc]
  step with p_spec as ⟨p, ep⟩
  have hp : p.val = 362484545617921 := ep
  step as ⟨d, ed⟩
  step with p_spec as ⟨p', ep'⟩
  have hp' : p'.val = 362484545617921 := ep'
  have hd : d.val = (2 ^ 64 - 1) / wideP := by rw [ed, ep]; simp [U64.rMax]
  have hd' : d.val = 50889 := hd
  step as ⟨m, em⟩
  step as ⟨r, er⟩
  rw [er, wideRoom, ← hd, ← ep', ← em]
  simp
theorem first_wide_spec (b : Slice U8) (room : U64) : long.first_wide b room ⦃ x => x.val =
    (((List.range (b.val.length / 8)).map fun i => number (((bytes b.val).drop (8 * i)).take 8)).find? (· < room.val)).getD 0 ⦄ := by
  unfold long.first_wide long.first_wide_loop
  generalize hf : (fun i => number (((bytes b.val).drop (8 * i)).take 8)) = f
  refine loop.spec_decr_nat (fun x => b.val.length - x.2.val) (fun x =>
    (x.1.val = 0 ∧ x.2.val ≤ b.val.length / 8 ∧ ∀ i < x.2.val, ¬ f i < room.val) ∨
      x.2.val = b.val.length ∧ x.1.val = (((List.range (b.val.length / 8)).map f).find? (· < room.val)).getD 0) _ _ _ ?_ (by simp)
  rintro ⟨o, a⟩ h
  dsimp only at h
  unfold long.first_wide_loop.body
  dsimp only
  step as ⟨n, en⟩
  split
  · have hl : a.val < b.val.length / 8 := by scalar_tac
    obtain ⟨h0, -, h⟩ | ⟨_, -⟩ := h
    swap
    · omega
    step with word_bv b a (by omega) as ⟨x, ex⟩
    have hx : x.val = f a.val := by
      have := number_lt (((bytes b.val).drop (8 * a.val)).take 8)
      rw [List.length_take, Nat.min_eq_left (by simp; omega)] at this
      rw [← hf, show x.val = x.bv.toNat from rfl, ex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    step as ⟨a', ea⟩
    step as ⟨c, ec⟩
    have ec : c = decide (x.val < room.val) := ec
    split
    · refine (spec_ok _).2 ⟨.inr ⟨by simp, ?_⟩, by simp; omega⟩
      rw [find_some _ _ _ a.val (fun i hi => by simpa using h i hi) hl (by simp_all)]; exact hx
    · refine (spec_ok _).2 ⟨.inl ⟨h0, by dsimp only; omega, fun i hi => ?_⟩, by dsimp only; omega⟩
      dsimp only at hi
      by_cases k : i = a.val
      · simp_all
      · exact h i (by omega)
  · refine (spec_ok _).2 ?_
    rcases h with ⟨h0, _, h⟩ | ⟨-, h⟩
    · rw [find_none _ _ _ fun i hi => by simpa using h i (by scalar_tac)]; exact h0
    · exact h
theorem spare_under_spec [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) (s : Usize) (room : U64) :
    long.spare_under form key s room ⦃ x => x.val = (((List.range 16).map fun i =>
      number (((spares aes form (bytes key.val) false s.val).drop (8 * i)).take 8)).find? (· < room.val)).getD 0 ⦄ := by
  unfold long.spare_under
  step with spares_spec A as ⟨h, eh⟩
  step as ⟨t, et⟩
  step with flat_spec t (by simp [et]) as ⟨f, ef⟩
  step with first_wide_spec f room as ⟨o, eo⟩
  refine spec_bind (wipe_blocks h) fun _ _ => (spec_ok _).2 ?_
  rw [← eh, ← Array.val_to_slice h, ← et, ← ef, eo, show f.val.length / 8 = 16 by rw [ef, flat_length]; simp [et]]
theorem roomWide_spec : prime.ROOM ⦃ r => r.val = wideRoom ⦄ := by
  unfold prime.ROOM
  step with p_spec as ⟨p, ep⟩
  have hp : p.val = 362484545617921 := ep
  step as ⟨d, ed⟩
  step with p_spec as ⟨p', ep'⟩
  have hp' : p'.val = 362484545617921 := ep'
  have hd : d.val = (2 ^ 64 - 1) / wideP := by rw [ed, ep]; simp [U64.rMax]
  have hd' : d.val = 50889 := hd
  step as ⟨m, em⟩
  rw [wideRoom, ← hd, ← ep', ← em]
theorem spare_wide_spec [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) (s : Usize) :
    long.spare_wide form key s ⦃ x => x.val = spareWide aes form (bytes key.val) s.val ⦄ := by
  unfold long.spare_wide
  step with roomWide_spec as ⟨r, er⟩
  exact spec_mono (spare_under_spec A form key s r) fun x hx => by rw [hx, er, spareWide]

end Refine.SeedEngine.Proof

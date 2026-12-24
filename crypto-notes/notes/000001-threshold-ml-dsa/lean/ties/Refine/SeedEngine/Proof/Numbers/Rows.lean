import Refine.SeedEngine.Proof.Numbers.Base
/-! # Numbers from streams, runs of blocks, and planes from sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {ty : UScalarTy} {inst : draw.kernels.Number (UScalar ty)}

/-- Number i of size bytes in b. -/
def numIn (b : List U8) (size i : ℕ) : ℕ := number (((bytes b).drop (size * i)).take size)
theorem numIn_lt (b : List U8) (size i : ℕ) : numIn b size i < 2 ^ (8 * size) :=
  (number_lt _).trans_le (by rw [pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..))
theorem two_bytes {l : List U8} {i j : ℕ} {y0 y1 : U8} {p0 p1} (f : j = i + 1) (e0 : y0 = l[i]'p0) (e1 : y1 = l[j]'p1) :
    ((bytes l).drop i).take 2 = bytes [y0, y1] := by
  subst f e0 e1
  rw [← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons p0, List.drop_eq_getElem_cons p1]; rfl
/-- A loop that writes each place of a slice once. -/
theorem write_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (s : Slice T)
    (p : ℕ → T → Prop)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.val.length → x.val.length = s.val.length → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ v, p i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ i < s.val.length, p i r.val[i]! ⦄ := by
  refine index_loop _ (fun j (r : Slice T) => r.val.length = s.val.length ∧ ∀ i < j, p i r.val[i]!) _ _ _ s (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, g⟩
    have hi : i.val < s.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi l e) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [l], fun w hw => ?_⟩
    rw [Slice.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst w; exact hv
    · exact g w (by omega)
  · rintro it it' x e ⟨l, g⟩
    exact spec_mono (hd it it' x e) fun r hr => ⟨_, hr, l, by simpa using g⟩
theorem cut_small (hi : SeedEngine.Numbers inst) (x : U64) {size n : ℕ} (hb : 8 * size ≤ ty.numBits) (e : x.val = n) (hn : n < 2 ^ (8 * size)) :
    inst.cut x ⦃ r => r.val = n ⦄ :=
  spec_mono (hi.cut x) fun r hr => by rw [hr, e, Nat.mod_eq_of_lt (hn.trans_le (Nat.pow_le_pow_right (by norm_num) hb))]

theorem unpack_spec (hi : SeedEngine.Numbers inst) (s : Slice (UScalar ty)) (b : Slice U8) (size : Usize)
    (hs : size.val = 2 ∨ size.val = 4 ∨ size.val = 8) (hb : 8 * size.val ≤ ty.numBits) (hl : size.val * s.val.length ≤ b.val.length) :
    draw.numbers.unpack inst s b size ⦃ r => r.val.length = s.val.length ∧ ∀ i < s.val.length, (r.val[i]!).val = numIn b.val size.val i ⦄ := by
  have big := b.property
  unfold draw.numbers.unpack
  split
  · rename_i e
    have e : size.val = 2 := by rw [e]; rfl
    rw [e] at hb hl ⊢
    unfold draw.numbers.twos draw.numbers.twos_loop
    refine write_loop _ s (fun i v => v.val = numIn b.val 2 i) ?_ ?_
    · intro i it it' x h l n
      simp only [draw.numbers.twos_loop.body, n, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨y0, f0⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨y1, f1⟩
      simp only [lift, bind_tc_ok]
      refine spec_bind (cut_small hi _ hb (n := numIn b.val 2 i.val) ?_ (numIn_lt ..)) fun v hv => ?_
      · rw [numIn, ← e1, two_bytes (by omega) f0 f1, U16.cast_U64_val_eq, u16_from_le]; rfl
      step as ⟨s', hs'⟩
      exact ⟨v, hv, by rw [hs']⟩
    · intro it it' x n
      simp only [draw.numbers.twos_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 rfl
  split
  · rename_i e
    have e : size.val = 4 := by rw [e]; rfl
    rw [e] at hb hl ⊢
    unfold draw.numbers.fours draw.numbers.fours_loop
    refine write_loop _ s (fun i v => v.val = numIn b.val 4 i) ?_ ?_
    · intro i it it' x h l n
      simp only [draw.numbers.fours_loop.body, n, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨c, g1, g2⟩
      have g2 : c.val.length = 4 := by have : c.val.length = _ := g2; omega
      step as ⟨y0, f0⟩
      step as ⟨y1, f1⟩
      step as ⟨y2, f2⟩
      step as ⟨y3, f3⟩
      simp only [lift, bind_tc_ok]
      refine spec_bind (cut_small hi _ hb (n := numIn b.val 4 i.val) ?_ (numIn_lt ..)) fun v hv => ?_
      · have := four_bytes (i := 0) rfl rfl rfl f0 f1 f2 f3
        rw [List.drop_zero, List.take_of_length_le (by simp [g2])] at this
        rw [U32.cast_U64_val_eq, u32_from_le]
        show number (bytes [y0, y1, y2, y3]) = _
        rw [← this, g1, numIn, ← e1, List.slice, bytes_take, bytes_drop, show i3.val - i1.val = 4 by omega]
      step as ⟨s', hs'⟩
      exact ⟨v, hv, by rw [hs']⟩
    · intro it it' x n
      simp only [draw.numbers.fours_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · rename_i e2 e4
    have e : size.val = 8 := by
      rcases hs with c | c | c
      · exact absurd (UScalar.eq_of_val_eq c) e2
      · exact absurd (UScalar.eq_of_val_eq c) e4
      · exact c
    rw [e] at hb hl ⊢
    unfold draw.numbers.eights draw.numbers.eights_loop
    refine write_loop _ s (fun i v => v.val = numIn b.val 8 i) ?_ ?_
    · intro i it it' x h l n
      simp only [draw.numbers.eights_loop.body, n, bind_tc_ok]
      refine spec_bind (word_bv b i (by omega)) fun w hw => ?_
      refine spec_bind (cut_small hi _ hb (n := numIn b.val 8 i.val) ?_ (numIn_lt ..)) fun v hv => ?_
      · have := congrArg BitVec.toNat hw
        rw [BitVec.toNat_ofNat] at this
        exact this.trans (Nat.mod_eq_of_lt (numIn_lt b.val 8 i.val))
      step as ⟨s', hs'⟩
      exact ⟨v, hv, by rw [hs']⟩
    · intro it it' x n
      simp only [draw.numbers.eights_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 rfl

/-- The row from place f on holds the numbers of j blocks, and all places outside the row are those of old. -/
def RowUp (t : Tape) (first count f size : ℕ) (old : List (UScalar ty)) (j : ℕ) (r : draw.numbers.Rows (UScalar ty)) : Prop :=
  r.first.val = f ∧ r.size.val = size ∧ r.all.val.length = old.length ∧
    (∀ i < 16 / size * j, (r.all.val[f + i]!).val = number (read t (16 * first + size * i) size)) ∧
    ∀ p, p < f ∨ f + 16 / size * count ≤ p → r.all.val[p]! = old[p]!
theorem rows_keeps (_ : Words64) (hi : SeedEngine.Numbers inst) (t : Tape) {first count f size : ℕ} {old : List (UScalar ty)}
    (hs : size = 2 ∨ size = 4 ∨ size = 8) (hb : 8 * size ≤ ty.numBits) (hl : f + 16 / size * count ≤ old.length) :
    Keeps (draw.numbers.Rows.Insts.Seed_engineExtSink inst) t first count (RowUp t first count f size old) := by
  rintro s place b m h1 h2 ⟨e1, e2, l, g, o⟩ hb'
  have big := s.all.property
  have lb : b.val.length = 16 * m := by rw [← bytes_length, hb', read_length]
  obtain ⟨each, he, hm⟩ : ∃ each, 16 / size = each ∧ size * each = 16 := by rcases hs with rfl | rfl | rfl <;> simp
  have pos : 0 < size := by omega
  rw [he] at hl g o
  have m1 : each * (place.val + m) ≤ each * count := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add] at m1
  show draw.numbers.Rows.Insts.Seed_engineExtSink.take inst s place b ⦃ _ ⦄
  unfold draw.numbers.Rows.Insts.Seed_engineExtSink.take
  step as ⟨i, hi'⟩
  have hi' : i.val = each := by rw [hi', e2, ← he]
  have : i.val * place.val ≤ Usize.max := by rw [hi']; omega
  step as ⟨i1, h3⟩
  rw [hi'] at h3
  step as ⟨a, h4⟩
  step as ⟨len, h5⟩
  have h5 : len.val = each * m := by
    rw [h5, e2]; simp only [Slice.len_val, Slice.length, lb]
    rw [← hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
  step as ⟨z, h6⟩
  step as ⟨x, back, x1, x2, x3⟩
  have lx : x.val.length = each * m := by have : x.val.length = _ := x2; omega
  step with unpack_spec hi x b s.size (e2 ▸ hs) (e2 ▸ hb) (by rw [e2, lx, lb, ← Nat.mul_assoc, hm]) as ⟨r, r1, r2⟩
  have e : (back r).val = s.all.val.setSlice! a.val r.val := by rw [x3]; exact Slice.setSlice!_val _ _ _
  refine ⟨e1, e2, by show (back r).val.length = _; rw [e, List.length_setSlice!, l], fun w hw => ?_, fun p hp => ?_⟩
  · show ((back r).val[f + w]!).val = _
    rw [he, Nat.mul_add] at hw
    rw [e]
    by_cases c : w < each * place.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), g w c]
    · obtain ⟨u, rfl⟩ : ∃ u, w = each * place.val + u := ⟨w - each * place.val, by omega⟩
      have hu : size * (u + 1) ≤ size * (each * m) := Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.mul_assoc, hm, Nat.mul_add] at hu
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show f + (each * place.val + u) - a.val = u by omega, r2 _ (by omega), numIn,
        hb', e2, read_slice _ _ _ _ _ (by omega), Nat.mul_add size, ← Nat.mul_assoc, hm]
      congr 2; omega
  · show (back r).val[p]! = _
    rw [he] at hp
    rw [e, ← o p hp]
    rcases hp with c | c
    · exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)

theorem narrow_chunk_spec {r form} (h : Reads r form) (slots : Usize) :
    draw.numbers.narrow_chunk r slots ⦃ n => 0 < n.val ∧ n.val ≤ 1088 ⦄ := by
  unfold draw.numbers.narrow_chunk
  step with chunk_spec h true as ⟨c, hc⟩
  have hc : 960 ≤ c.val ∧ c.val ≤ 1088 := by rw [hc]; cases form <;> simp [chunkOf]
  split <;> simp only [bind_tc_ok] <;> step as ⟨n, hn⟩ <;> omega
theorem wide_chunk_spec (W : Words64) {r form} (h : Reads r form) (size slots : Usize) (hs : size.val = 2 ∨ size.val = 4 ∨ size.val = 8) :
    draw.numbers.wide_chunk r size slots ⦃ n => 0 < n.val ∧ n.val ≤ 1088 ⦄ := by
  have um := umax W
  unfold draw.numbers.wide_chunk
  step with chunk_spec h true as ⟨c, hc⟩
  have hc : 960 ≤ c.val ∧ c.val ≤ 1088 := by rw [hc]; cases form <;> simp [chunkOf]
  have hm : 1920 ≤ c.val * size.val ∧ c.val * size.val ≤ 8704 := by rcases hs with e | e | e <;> rw [e] <;> omega
  step as ⟨i, hi⟩
  split <;> simp only [bind_tc_ok] <;> step as ⟨n, hn⟩ <;> omega

theorem blockAt_lt {M W room c i : ℕ} (h0 : 0 < W) (hW : W ∣ room) (hc : c < M) (hi : i < room) : blockAt M W c i < M * room := by
  obtain ⟨d, rfl⟩ := hW
  have h1 : i / W + 1 ≤ d := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul h0).2 (by rwa [Nat.mul_comm] at hi))
  have h2 := Nat.mod_lt i h0
  have h3 : W * (c + 1) ≤ W * M := Nat.mul_le_mul_left _ hc
  have h4 := Nat.mul_le_mul_left (M * W) h1
  unfold blockAt
  nlinarith
theorem plane_ne {room c c' i i' : ℕ} (hi : i < room) (hi' : i' < room) (e : c * room + i = c' * room + i') : c = c' ∧ i = i' := by
  have h1 := congrArg (· % room) e
  have h2 := congrArg (· / room) e
  simp only [Nat.mul_add_mod_of_lt hi, Nat.mul_add_mod_of_lt hi'] at h1
  subst h1
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < room) (by omega), rfl⟩
theorem gather_spec (W : Words64) (hi : SeedEngine.Numbers inst) (M Wd : Usize) (run : Slice U64) (sums : Slice (UScalar ty)) (room count : Usize)
    (hM : M.val ≤ 8) (h0 : 0 < Wd.val) (hW : Wd.val ∣ room.val) (h64 : Wd.val ≤ 64) (hc : count.val ≤ room.val)
    (hr : run.val.length = M.val * room.val) (hs : sums.val.length = M.val * room.val) :
    draw.numbers.gather M Wd inst run sums room count ⦃ r => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ i < count.val,
      (r.val[c * room.val + i]!).val = (sums.val[blockAt M.val Wd.val c i]!).val ⦄ := by
  have um := umax W
  have big := sums.property
  have mw : M.val * Wd.val ≤ 8 * 64 := Nat.mul_le_mul hM h64
  unfold draw.numbers.gather draw.numbers.gather_loop0
  refine index_loop _ (fun j (r : Slice U64) => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ i < j,
    (r.val[c * room.val + i]!).val = (sums.val[blockAt M.val Wd.val c i]!).val) _ _ _ run (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi' e ⟨l, g⟩
    have hi' : i.val < room.val := by omega
    simp only [draw.numbers.gather_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Slice U64 => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ j < i.val + 1,
      (r.val[c * room.val + j]!).val = (sums.val[blockAt M.val Wd.val c j]!).val) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold draw.numbers.gather_loop0_loop0
    refine index_loop _ (fun d (r : Slice U64) => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ j < i.val + 1, j < i.val ∨ c < d →
      (r.val[c * room.val + j]!).val = (sums.val[blockAt M.val Wd.val c j]!).val) _ _ _ x (by simp)
      ⟨l, fun c hc j _ h => g c hc j (by simpa using h)⟩ ?_ ?_
    · rintro c it it' y hc' e ⟨l, g⟩
      have lt := blockAt_lt h0 hW hc' hi'
      have pl := plane_le (n := room.val) hc'
      unfold blockAt at lt
      simp only [draw.numbers.gather_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i1.val * i2.val ≤ Usize.max := by rw [e1, e2]; omega
      step as ⟨i3, e3⟩
      have : Wd.val * c.val ≤ Usize.max := by omega
      step as ⟨i4, e4⟩
      rw [e1, e2] at e3
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      refine spec_bind (Residue.slice_at_spec sums i7 (by omega)) fun v hv => ?_
      refine spec_bind (hi.wide v) fun u hu => ?_
      have : c.val * room.val ≤ Usize.max := by omega
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hz, l], fun d hd j hj h => ?_⟩
      rw [hz, Slice.set_val_eq, table_set _ _ _ _ (by omega)]
      split
      · rename_i q
        obtain ⟨rfl, rfl⟩ := plane_ne (by omega) hi' (q.trans (by omega) : d * room.val + j = c.val * room.val + i.val)
        rw [hu, hv, blockAt]; congr 2; omega
      · rename_i q
        refine g d hd j hj ?_
        by_contra n
        have : j = i.val := by omega
        have : d = c.val := by omega
        subst j d
        omega
    · rintro it it' y e ⟨l, g⟩
      simp only [draw.numbers.gather_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, fun c hc j hj => g c hc j hj (.inr hc)⟩
  · rintro it it' x e h
    simp only [draw.numbers.gather_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.SeedEngine.Batch.Proof.Num

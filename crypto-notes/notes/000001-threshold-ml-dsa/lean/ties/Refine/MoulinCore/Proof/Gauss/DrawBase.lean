import Refine.MoulinCore.Proof.Gauss.DrawNarrow
import Refine.MoulinCore.Proof.Gauss.DrawWord
import Refine.MoulinCore.Proof.Stream.Hash
open Common Moulin.Sampler MoulinMajority
noncomputable section
namespace Refine.Moulin.Draw
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss Shared.Games Refine.Moulin.Scan
variable [X : moulin_core.Ext]

omit X in
theorem gaOf_eq {t : ℕ → Xof} {g : ℕ → MoulinMajority.Stream} (h : ∀ j < 4, (t j).Reads (g j) 0) {d : ℕ × ℕ} (hd : d.1 ≤ 20) {i : ℕ} (hi : i < 2 ^ 16) :
    gaOf t (weights d.1 d.2) i = drawGa g d i := by
  rw [Run.drawGa_eq, gaOf, drawGaWith]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have l : (weights d.1 d.2).length ≤ 21 := by unfold weights; split <;> simp <;> omega
  have k := (List.mem_zipIdx hx).2.1
  have m : i / 4 * (weights d.1 d.2).length ≤ i / 4 * 21 := Nat.mul_le_mul_left _ l
  have e : drawAt t (i % 4) (i / 4 * (weights d.1 d.2).length + x.2) =
      integer ((g (i % 4)).read (16 * (i / 4 * (weights d.1 d.2).length + x.2)) 16) := by
    rw [drawAt, ← integer_first, ((h _ (Nat.mod_lt _ (by decide))).past _).first (by omega), Nat.zero_add]
  rw [gaussOf, gaussWith, e, Scan.size]
omit X in
/-- Four streams that give the game's streams are unread streams of some outputs that read them. -/
theorem unread_of_opens {streams : Array hash.Stream 4#usize} {g : ℕ → MoulinMajority.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) :
    ∃ t, Unread streams t ∧ ∀ j < 4, (t j).Reads (g j) 0 := by
  have l : streams.val.length = 4 := streams.property
  refine ⟨fun j => (streams.val[j]?.map (·.sponge.out)).getD 0, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨t, e, -⟩ := h j hj
    beta_reduce; rw [List.getElem?_eq_getElem hj]; exact ⟨by rw [e]; rfl, rfl⟩
  · obtain ⟨t, e, r⟩ := h j (by omega)
    beta_reduce; rw [List.getElem?_eq_getElem (by omega), e]; exact r
/-- sample on the game's streams gives the game's draws of the Gaussian. -/
theorem sample_opens (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : ℕ → MoulinMajority.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) (hd : law.draws.val ≤ 20)
    (hs : (weightsOf law).sum * 155 < 2 ^ 62) (hc : count.val ≤ 2 ^ 16) : gauss.sample streams law count ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (drawGa g (chainOf law)) ⦄ := by
  obtain ⟨t, hu, hg⟩ := unread_of_opens h
  exact spec_mono (sample_spec streams law count hu hd hs) fun v hv => hv.trans (List.map_congr_left fun i hi =>
    gaOf_eq (d := chainOf law) hg hd (by have := List.mem_range.1 hi; omega))
/-- The same at the width of one party's dither. -/
theorem sample_thin (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : ℕ → MoulinMajority.Stream} {f : ℕ}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) (hf : 1 ≤ f ∧ f ≤ 63)
    (hl : chainOf law ∈ [(thin f).d1, (thin f).d2]) (hc : count.val ≤ 2 ^ 16) : gauss.sample streams law count ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (drawGa g (chainOf law)) ⦄ :=
  sample_opens streams law count h (thin_fits hf hl).1 (thin_fits hf hl).2 hc
/-- The 1,301 wide masks of key generation. -/
theorem sample_wideOf (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : Fin 4 → MoulinMajority.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (Moulin.Engine.nth g j)) (hl : chainOf law = (13, 0))
    (hc : count.val = 1301) : gauss.sample streams law count ⦃ v => (show alloc.vec.Vec I64 from v).val.length = 1301 ∧
      (∀ x ∈ (show alloc.vec.Vec I64 from v).val, |x.val| < 2 ^ 62) ∧
      ∀ n, wideOf g n = (((ints (show alloc.vec.Vec I64 from v).val).getD n 0 : ℤ) : Twin) ⦄ := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hl
  have fits : (weightsOf law).sum * 155 < 2 ^ 62 := by rw [weightsOf, h1, h2]; decide +kernel
  refine spec_mono (sample_opens streams law count h (by omega) fits (by omega)) fun v hv =>
    ⟨by simpa [hc] using congrArg List.length hv, fun x hx => ?_, fun n => ?_⟩
  · have : x.val ∈ ints (show alloc.vec.Vec I64 from v).val := List.mem_map_of_mem hx
    rw [hv] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.1 this
    rw [← e, ← gaOf_eq (fun j _ => reads_nth _) (show (chainOf law).1 ≤ 20 by rw [hl]; decide) (by have := List.mem_range.1 hi; omega)]
    exact (gaOf_le ..).trans_lt (by exact_mod_cast fits)
  · rw [hv, hc, hl, wideOf]
    split
    · rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
omit X in
theorem dither_lt {f : ℕ} (hf : 1 ≤ f ∧ f ≤ 63) (g : ℕ → MoulinMajority.Stream) {d} (hd : d ∈ [(thin f).d1, (thin f).d2]) {i : ℕ} (hi : i < 2 ^ 16) :
    |drawGa g d i| < 2 ^ 62 := by
  rw [← gaOf_eq (fun j _ => reads_nth (g j)) (thin_fits hf hd).1 hi]
  exact (gaOf_le ..).trans_lt (by exact_mod_cast (thin_fits hf hd).2)
omit X in
theorem fresh_spec {s : hash.Stream} {t : Xof} (h : StreamIs s t) :
    gauss.key.DrawKey.fresh s ⦃ key => Rust.bytes (show alloc.vec.Vec U8 from key).val = t.first 64 ⦄ := by
  unfold gauss.key.DrawKey.fresh
  step as ⟨v, hv, hl⟩
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  step with fill_spec h as ⟨s', o, e, _⟩
  rw [show v.slice.val.length = 64 from hl] at e
  exact e
theorem stream_spec (key : gauss.key.DrawKey) (word : Str) (number j : Usize) (hn : number.val < 2 ^ 14) (hj : j.val < 4) :
    gauss.stream key word number j ⦃ s => s.sponge.place = 136 ∧ s.sponge.out = X.g (text "moulin-core/draw")
      (encode [Rust.bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j.val)]) ⦄ := by
  unfold gauss.stream gauss.key.DrawKey.stream
  have sh : (1#usize <<< 14#i32 : Result Usize) ⦃ i => i.val = 2 ^ 14 ⦄ := by
    step as ⟨i, hi⟩
    · rcases System.Platform.numBits_eq with e | e <;> simp [e]
    · rw [hi]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  refine spec_bind sh fun i hi => ?_
  rw [massert, if_pos (by scalar_tac), bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = 4 * number.val + j.val := by rw [h3, UScalar.cast_val_eq]; show i2.val % 2 ^ 16 = _; omega
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, core.str.Str.as_bytes, bind_tc_ok, Std.lift, hash.g_under]
  erw [bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, ?_⟩
  have l : hash.labelled labels.DRAW = text "moulin-core/draw" := by unfold labels.DRAW; exact (spells_toStr "core/draw").labelled
  rw [← h3, ← u16_to_le, ← l]
  simp [hash.opened, parts, Array.make, Array.to_slice, hash.spelled, alloc.vec.Vec.deref]
  erw [List.map_cons, List.map_singleton, Slice.from_val]
  rfl
/-- wide gives the weighted sums of draws on four streams under a draw key. -/
@[step] theorem wide_spec (key : gauss.key.DrawKey) (word : Str) (number : Usize) (law : widths.Gaussian) (count : Usize) (hn : number.val < 2 ^ 14)
    (h : law.draws.val ≤ 20) (hs : (weightsOf law).sum * 155 < 2 ^ 62) :
    gauss.wide key word number law count ⦃ v => ints (show alloc.vec.Vec I128 from v).val = (List.range count.val).map (gaOf
      (fun j => X.g (text "moulin-core/draw")
        (encode [Rust.bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j)])) (weightsOf law)) ⦄ := by
  unfold gauss.wide
  step with stream_spec key word number 0#usize hn (by simp) as ⟨s0, p0, o0⟩
  step with stream_spec key word number 1#usize hn (by simp) as ⟨s1, p1, o1⟩
  step with stream_spec key word number 2#usize hn (by simp) as ⟨s2, p2, o2⟩
  step with stream_spec key word number 3#usize hn (by simp) as ⟨s3, p3, o3⟩
  have hu : Unread (Array.make 4#usize [s0, s1, s2, s3]) fun j => X.g (text "moulin-core/draw")
      (encode [Rust.bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j)]) := by
    intro j hj
    have : j < 4 := by simpa using hj
    interval_cases j
    exacts [⟨p0, o0⟩, ⟨p1, o1⟩, ⟨p2, o2⟩, ⟨p3, o3⟩]
  step with sample_spec _ law count hu h hs as ⟨v, hv⟩
  rw [← hv]
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  unfold wide_loop
  refine span_loop _ (fun p (r : alloc.vec.Vec I128) => ints r.val = (ints (show alloc.vec.Vec I64 from v).val).take p) _ _ _ _
    (by simp) (by simp [ints, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro p it it' r _ hp e I
    have hp : p.val < alloc.vec.Vec.length v := by simpa using hp
    have l : r.val.length = p.val := by have := congrArg List.length I; simp at this; scalar_tac
    simp only [wide_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.SecretVec.push, secret.SecretVec.room]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    have : y.val = x.val := by rw [ey]; scalar_tac
    rw [List.take_add_one, ← I, ew]
    simp [ints, this, ex, hp]
  · intro it it' r e I
    simp only [wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, List.take_of_length_le (by simp)]⟩
omit X in
theorem wide_law_spec : widths.WIDE_MASK ⦃ law => chainOf law = (13, 0) ⦄ := by
  unfold widths.WIDE_MASK Gaussian.levels
  exact (spec_ok _).2 rfl
omit X in
@[step] theorem empty_spec (key : gauss.key.DrawKey) (h : (show alloc.vec.Vec U8 from key).val.length = 64) :
    gauss.key.DrawKey.empty key ⦃ b => let x := Rust.bytes (show alloc.vec.Vec U8 from key).val
      (b = true ↔ x.take 32 = List.replicate 32 0 ∨ x.drop 32 = List.replicate 32 0) ⦄ := by
  unfold gauss.key.DrawKey.empty gauss.key.DrawKey.empty_loop
  have at' (k) (hk : k < 64) : ∃ h, (show alloc.vec.Vec U8 from key).val[k]! = (show alloc.vec.Vec U8 from key).val[k]'h :=
    ⟨by omega, getElem!_pos _ k (by omega)⟩
  have half (a) (ha : a ≤ 32) : ((Rust.bytes (show alloc.vec.Vec U8 from key).val).drop a).take 32 = List.replicate 32 0 ↔
      ∀ k < 32, ((show alloc.vec.Vec U8 from key).val[a + k]!).val = 0 := by
    rw [List.eq_replicate_iff, and_iff_right (by simp [h]; omega), List.forall_mem_iff_forall_getElem]
    have l : (((Rust.bytes (show alloc.vec.Vec U8 from key).val).drop a).take 32).length = 32 := by simp [h]; omega
    refine forall_congr' fun k => ⟨fun z hk => ?_, fun z hk => ?_⟩
    · have := congrArg Fin.val (z (by omega))
      rw [(at' _ (by omega)).2]; simpa [Rust.bytes] using this
    · have := z (by omega)
      rw [(at' _ (by omega)).2] at this; exact Fin.ext (by simpa [Rust.bytes] using this)
  have loop := span_loop (fun (iter1, self1, low1, high1) => gauss.key.DrawKey.empty_loop.body iter1 self1 low1 high1)
    (fun p (s : gauss.key.DrawKey × U8 × U8) => s.1 = key ∧ (s.2.1.val = 0 ↔ ∀ k < p, ((show alloc.vec.Vec U8 from key).val[k]!).val = 0) ∧
      (s.2.2.val = 0 ↔ ∀ k < p, ((show alloc.vec.Vec U8 from key).val[32 + k]!).val = 0))
    (fun r => (r.1.val = 0 ↔ ∀ k < 32, ((show alloc.vec.Vec U8 from key).val[k]!).val = 0) ∧
      (r.2.val = 0 ↔ ∀ k < 32, ((show alloc.vec.Vec U8 from key).val[32 + k]!).val = 0))
    0#usize 32#usize (key, 0#u8, 0#u8) (by simp) (by simp) ?_ ?_
  · step with loop as ⟨low, high, h1, h2⟩
    simp only [core.hint.black_box, spec_ok, Bool.or_eq_true, decide_eq_true_eq]
    refine or_congr ?_ ?_
    · rw [show low = 0#u8 ↔ low.val = 0 by scalar_tac, h1]
      simpa using (half 0 (by omega)).symm
    · rw [show high = 0#u8 ↔ high.val = 0 by scalar_tac, h2, ← half 32 (by omega), List.take_of_length_le (by simp [h])]
  · rintro p it it' ⟨_, low, high⟩ _ hp e ⟨rfl, I1, I2⟩
    have hp : p.val < 32 := by simpa using hp
    simp only [gauss.key.DrawKey.empty_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨x, ex⟩
    step as ⟨l, el⟩
    step as ⟨i, ei⟩
    step as ⟨y, ey⟩
    step as ⟨m, em⟩
    refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> dsimp only at I1 I2 ⊢
    · rw [el, UScalar.val_or, Nat.or_eq_zero_iff, I1, Nat.forall_lt_succ_right, ex, (at' _ (by omega)).2]
    · rw [em, UScalar.val_or, Nat.or_eq_zero_iff, I2, Nat.forall_lt_succ_right, ey, ← ei, (at' _ (by omega)).2]
  · rintro it it' ⟨_, low, high⟩ e ⟨-, I⟩
    simp only [gauss.key.DrawKey.empty_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
end Refine.Moulin.Draw

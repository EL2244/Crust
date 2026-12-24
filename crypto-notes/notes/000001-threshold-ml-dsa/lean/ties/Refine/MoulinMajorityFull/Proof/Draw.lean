import Refine.MoulinMajorityFull.Proof.DrawNarrow
import Refine.MoulinMajorityFull.Proof.DrawWord
import Refine.MoulinMajorityFull.Proof.StreamHash
open Common Moulin.Sampler MoulinMajority
open _root_.Rust moulin_majority_full.engine.gauss moulin_majority_full.engine.widths
noncomputable section
namespace Refine.MoulinMajorityFull.Draw
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Shared.Games Refine.MoulinMajorityFull.Scan
variable [X : MoulinMajority.Rust.Ext]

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
@[step] theorem dither_spec (streams : Array hash.Stream 4#usize) (no part : Usize) {t : ℕ → Xof} {g : ℕ → MoulinMajority.Stream}
    {f : ℕ} (hu : Unread streams t) (hg : ∀ j < 4, (t j).Reads (g j) 0) (hk : no.val = f) (hf : 1 ≤ f ∧ f ≤ 63)
    (hp : part.val = 1 ∨ part.val = 2) :
    dither streams no part ⦃ v => ints (show alloc.vec.Vec I64 from v).val =
      if part.val = 1 then (List.range 1280).map (drawGa g (thin f).d1) else (List.range 1536).map (drawGa g (thin f).d2) ⦄ := by
  unfold dither
  step with dither_dist_spec no part hk hf hp as ⟨law, hl⟩
  have len : (if part = 1#usize then fips.LEN_L else fips.LEN_K) ⦃ n => n.val = if part.val = 1 then 1280 else 1536 ⦄ := by
    unfold fips.LEN_L fips.LEN_K fips.L fips.K fips.N
    split
    · step as ⟨n, hn⟩; rw [if_pos (by scalar_tac), hn]
    · step as ⟨n, hn⟩; rw [if_neg (by scalar_tac), hn]
  step with len as ⟨n, hn⟩
  have m : chainOf law ∈ [(thin f).d1, (thin f).d2] := by rw [hl]; split <;> simp
  refine spec_mono (in_one_word_spec streams law n hu (thin_fits hf m).1 (thin_fits hf m).2) fun v hv => ?_
  have e (N) (hN : N ≤ 2 ^ 16) : (List.range N).map (gaOf t (weightsOf law)) = (List.range N).map (drawGa g (chainOf law)) :=
    List.map_congr_left fun i hi => gaOf_eq (d := chainOf law) hg (thin_fits hf m).1 (by have := List.mem_range.1 hi; omega)
  rw [hv, hn, e _ (by split <;> decide), hl]
  split <;> rfl
theorem dither_opens (streams : Array hash.Stream 4#usize) (no part : Usize) {g : ℕ → MoulinMajority.Stream} {f : ℕ}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) (hk : no.val = f) (hf : 1 ≤ f ∧ f ≤ 63)
    (hp : part.val = 1 ∨ part.val = 2) :
    dither streams no part ⦃ v => ints (show alloc.vec.Vec I64 from v).val =
      if part.val = 1 then (List.range 1280).map (drawGa g (thin f).d1) else (List.range 1536).map (drawGa g (thin f).d2) ⦄ := by
  have l : streams.val.length = 4 := streams.property
  refine dither_spec streams no part (t := fun j => (streams.val[j]?.map (·.sponge.out)).getD 0) (fun j hj => ?_)
    (fun j hj => ?_) hk hf hp
  · obtain ⟨t, e, -⟩ := h j hj
    beta_reduce; rw [List.getElem?_eq_getElem hj]; exact ⟨by rw [e]; rfl, rfl⟩
  · obtain ⟨t, e, r⟩ := h j (by omega)
    rw [List.getElem?_eq_getElem (by omega), e]; exact r
omit X in
theorem dither_lt {f : ℕ} (hf : 1 ≤ f ∧ f ≤ 63) (g : ℕ → MoulinMajority.Stream) {d} (hd : d ∈ [(thin f).d1, (thin f).d2]) {i : ℕ} (hi : i < 2 ^ 16) :
    |drawGa g d i| < 2 ^ 62 := by
  rw [← gaOf_eq (fun j _ => reads_nth (g j)) (thin_fits hf hd).1 hi]
  exact (gaOf_le ..).trans_lt (by exact_mod_cast (thin_fits hf hd).2)
theorem stream_spec (key : DrawKey) (word : Str) (number j : Usize) (hn : number.val < 2 ^ 14) (hj : j.val < 4) :
    stream key word number j ⦃ s => s.sponge.place = 136 ∧ s.sponge.out = X.gx (label "draw")
      (encode [bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j.val)]) ⦄ := by
  unfold stream DrawKey.stream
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
  have l : hash.labelled (Rust.toStr "draw") = label "draw" := (spells_toStr "draw" (by decide +kernel)).labelled
  rw [← h3, ← u16_to_le, ← l]
  simp [hash.opened, parts, Array.make, Array.to_slice, hash.spelled, alloc.vec.Vec.deref]
  erw [List.map_cons, List.map_singleton, Slice.from_val, X.calls.g_eq]
@[step] theorem wide_spec (key : DrawKey) (word : Str) (number : Usize) (law : Gaussian) (count : Usize) (hn : number.val < 2 ^ 14)
    (h : law.draws.val ≤ 20) (hs : (weightsOf law).sum * 155 < 2 ^ 62) (hc : count.val ≤ 2 ^ 16) :
    gauss.wide key word number law count ⦃ v => ints (show alloc.vec.Vec I128 from v).val = (List.range count.val).map (drawGa
      (fun j => X.gOf "draw" [bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j)]) (chainOf law)) ⦄ := by
  unfold gauss.wide
  step with stream_spec key word number 0#usize hn (by simp) as ⟨s0, p0, o0⟩
  step with stream_spec key word number 1#usize hn (by simp) as ⟨s1, p1, o1⟩
  step with stream_spec key word number 2#usize hn (by simp) as ⟨s2, p2, o2⟩
  step with stream_spec key word number 3#usize hn (by simp) as ⟨s3, p3, o3⟩
  have hu : Unread (Array.make 4#usize [s0, s1, s2, s3]) fun j => X.gx (label "draw")
      (encode [bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j)]) := by
    intro j hj
    have : j < 4 := by simpa using hj
    interval_cases j
    exacts [⟨p0, o0⟩, ⟨p1, o1⟩, ⟨p2, o2⟩, ⟨p3, o3⟩]
  step with in_one_word_spec _ law count hu h hs as ⟨v, hv⟩
  have e : ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (drawGa
      (fun j => X.gOf "draw" [bytes (show alloc.vec.Vec U8 from key).val, hash.spelled word, MoulinMajority.le 2 (4 * number.val + j)]) (chainOf law)) :=
    hv.trans (List.map_congr_left fun i hi => gaOf_eq (d := chainOf law) (fun j _ => reads_join _ _) h
      (by have := List.mem_range.1 hi; omega))
  rw [← e]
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
theorem wide_dist_spec : WIDE_MASK ⦃ law => chainOf law = (13, 0) ⦄ := by
  unfold WIDE_MASK Gaussian.levels
  exact (spec_ok _).2 rfl
theorem wide_wideOf (key : DrawKey) (word : Str) (hw : Spells word "wide") (law : Gaussian) (hl : chainOf law = (13, 0)) (count : Usize)
    (hc : count.val = 1301) : gauss.wide key word 0#usize law count ⦃ v => (show alloc.vec.Vec I128 from v).val.length = 1301 ∧
      ∀ n, wideOf (fun j : Fin 4 => X.gOf "draw" [bytes (show alloc.vec.Vec U8 from key).val, text "wide", MoulinMajority.le 2 j]) n =
        (((ints (show alloc.vec.Vec I128 from v).val).getD n 0 : ℤ) : Twin) ⦄ := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hl
  refine spec_mono (wide_spec key word 0#usize law count (by simp) (by omega) (by rw [weightsOf, h1, h2]; decide +kernel) (by omega))
    fun v hv => ⟨by simpa [hc] using congrArg List.length hv, fun n => ?_⟩
  rw [hv, hc, hl, hw, wideOf]
  split
  · rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    have : n % 4 < 4 := Nat.mod_lt _ (by decide)
    simp [drawGa, Moulin.Engine.nth, this]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
omit X in
@[step] theorem empty_spec (key : DrawKey) (h : (show alloc.vec.Vec U8 from key).val.length = 64) :
    DrawKey.empty key ⦃ b => let x := bytes (show alloc.vec.Vec U8 from key).val
      (b = true ↔ x.take 32 = List.replicate 32 0 ∨ x.drop 32 = List.replicate 32 0) ⦄ := by
  unfold DrawKey.empty DrawKey.empty_loop
  have at' (k) (hk : k < 64) : ∃ h, (show alloc.vec.Vec U8 from key).val[k]! = (show alloc.vec.Vec U8 from key).val[k]'h :=
    ⟨by omega, getElem!_pos _ k (by omega)⟩
  have half (a) (ha : a ≤ 32) : ((bytes (show alloc.vec.Vec U8 from key).val).drop a).take 32 = List.replicate 32 0 ↔
      ∀ k < 32, ((show alloc.vec.Vec U8 from key).val[a + k]!).val = 0 := by
    rw [List.eq_replicate_iff, and_iff_right (by simp [h]; omega), List.forall_mem_iff_forall_getElem]
    have l : (((bytes (show alloc.vec.Vec U8 from key).val).drop a).take 32).length = 32 := by simp [h]; omega
    refine forall_congr' fun k => ⟨fun z hk => ?_, fun z hk => ?_⟩
    · have := congrArg Fin.val (z (by omega))
      rw [(at' _ (by omega)).2]; simpa [bytes] using this
    · have := z (by omega)
      rw [(at' _ (by omega)).2] at this; exact Fin.ext (by simpa [bytes] using this)
  have loop := span_loop (fun (iter1, self1, low1, high1) => DrawKey.empty_loop.body iter1 self1 low1 high1)
    (fun p (s : DrawKey × U8 × U8) => s.1 = key ∧ (s.2.1.val = 0 ↔ ∀ k < p, ((show alloc.vec.Vec U8 from key).val[k]!).val = 0) ∧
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
    simp only [DrawKey.empty_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨x, ex⟩
    step as ⟨l, el⟩
    step as ⟨i, ei⟩
    step as ⟨y, ey⟩
    step as ⟨m, em⟩
    refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> dsimp only at I1 I2 ⊢
    · rw [el, UScalar.val_or, Nat.or_eq_zero_iff, I1, Nat.forall_lt_succ_right, ex, (at' _ (by omega)).2]
    · rw [em, UScalar.val_or, Nat.or_eq_zero_iff, I2, Nat.forall_lt_succ_right, ey, ← ei, (at' _ (by omega)).2]
  · rintro it it' ⟨_, low, high⟩ e ⟨-, I⟩
    simp only [DrawKey.empty_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
end Refine.MoulinMajorityFull.Draw

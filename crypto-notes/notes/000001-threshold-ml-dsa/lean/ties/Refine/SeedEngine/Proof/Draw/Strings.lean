import Refine.SeedEngine.Proof.Draw.Fold
import Refine.SeedEngine.Proof.Draw.Spread
/-! # Long regions of strings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The residues in the two planes of the run and the sums add up to T 0 and T 1. -/
def Both {OWN : Bool} (room cnt bound : ℕ) (s : draw.Sums OWN) (run : List U32) (T : ℕ → ℕ → Fq) : Prop :=
  SumsOk s room ∧ run.length = 4 * room ∧ Acc room cnt bound s.weighed (fun n => run[n]!) (T 0) ∧
    (OWN = true → Acc room cnt bound s.plain (fun n => run[2 * room + n]!) (T 1))
/-- The two calls of fold. -/
def foldBoth {OWN : Bool} {β : Type} (room a b : Usize) (sums : draw.Sums OWN) (run : alloc.vec.Vec U32)
    (k : draw.Sums OWN → alloc.vec.Vec U32 → β) : Result β := do
  let (s, back) ← lift (alloc.vec.Vec.deref_mut run)
  let i7 ← b - a
  let i8 ← 2#usize * i7
  let (s1, p) ← draw.fold s sums.weighed i8
  if OWN then
    let run2 := back s1
    let i9 ← 2#usize * room
    let (s2, back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U32) run2 { start := i9 }
    let i10 ← b - a
    let i11 ← 2#usize * i10
    let (s3, p1) ← draw.fold s2 sums.plain i11
    let run3 := back2 s3
    ok (k { sums with weighed := p, plain := p1 } run3)
  else
    let run2 := back s1
    ok (k { sums with weighed := p } run2)
theorem foldBoth_spec (W : Words64) {OWN : Bool} {β : Type} (room a b : Usize) (sums : draw.Sums OWN) (run : alloc.vec.Vec U32)
    (k : draw.Sums OWN → alloc.vec.Vec U32 → β) (hab : a.val ≤ b.val) (hr : 2 * (b.val - a.val) ≤ room.val) {bound T}
    (h : Both room.val (4 * (b.val - a.val)) bound sums run.val T) :
    foldBoth room a b sums run k ⦃ r => ∃ s' run', r = k s' run' ∧ Both room.val (4 * (b.val - a.val)) 0 s' run'.val T ⦄ := by
  obtain ⟨ok', len, w, o⟩ := h
  have big := run.property
  unfold foldBoth
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e8 : 4 * (b.val - a.val) = 2 * i8.val := by omega
  rw [e8] at w o ⊢
  step with fold_spec W run.slice sums.weighed i8 (by omega) (show _ ≤ run.val.length by omega) w as ⟨s1, p, f1, f2, f3⟩
  have f1 : s1.val.length = 4 * room.val := f1.trans len
  cases OWN with
  | false => exact (spec_ok _).2 ⟨_, _, rfl, ⟨f3.1, ok'.2⟩, f1, f3, fun c => absurd c (by simp)⟩
  | true =>
    simp only [if_true]
    step as ⟨i9, h9⟩
    step with alloc.vec.Vec.index_mut_RangeFrom_spec ⟨s1⟩ ⟨i9⟩ (show i9.val ≤ s1.val.length by omega) as ⟨s2, back, g1, g2, g3⟩
    have g1 : s2.val = s1.val.drop i9.val := g1
    have g3 : ∀ s' : Slice U32, (back s').val = s1.val.setSlice! i9.val s'.val := g3
    have l2 : s2.val.length = 2 * room.val := by rw [g1, List.length_drop]; omega
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    have e11 : i11 = i8 := UScalar.eq_of_val_eq (by omega)
    subst e11
    step with fold_spec W s2 sums.plain i11 (by omega) (by omega) ((o rfl).congr le_rfl (fun n hn => by
      rw [g1, List.getElem!_drop, h9]; exact f2 _ (by omega)) fun _ _ => rfl) as ⟨s3, p1, m1, m2, m3⟩
    refine ⟨_, _, rfl, ⟨f3.1, m3.1⟩, by rw [g3, List.length_setSlice!, f1], f3.congr le_rfl (fun n hn => ?_) fun _ _ => rfl,
      fun _ => m3.congr le_rfl (fun n hn => ?_) fun _ _ => rfl⟩
    · rw [g3, List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · rw [g3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), h9, Nat.add_sub_cancel_left]

theorem span_spec (W : Words64) : draw.SPAN ⦃ r => r.val = 2 ^ 17 ⦄ := by
  unfold draw.SPAN
  step as ⟨r, hr⟩
  · rw [show System.Platform.numBits = 64 from W]; decide
  · rw [hr, Usize.size, Usize.numBits, UScalarTy.numBits, W]; decide
/-- All streams on one run of blocks. -/
theorem strings_run (W : Words64) [X : Ext] {aes} (A : Aes X aes) {OWN : Bool} (reader : long.Reader) {form} (hr : Reads reader form)
    (streams : Slice (Array U8 64#usize)) (start : Usize) (held : Slice draw.Held) (room : Usize) (sums : draw.Sums OWN)
    (run : alloc.vec.Vec U32) (a b : Usize) {S U e y} (hl : Lists S U e y held.val) (hS : ∀ i ∈ S, i < streams.val.length)
    (hab : a.val ≤ b.val) (hc : start.val + b.val < 2 ^ 56) (hroom : 2 * (b.val - a.val) ≤ room.val) (h0 : Clear sums room.val)
    (hrun : run.val = List.replicate (4 * room.val) 0#u32) :
    draw.strings_loop0_loop0 ⟨0#usize, Slice.len held⟩ reader streams start held room sums run a b ⦃ reader' sums' run' =>
      Reads reader' form ∧ Both room.val (4 * (b.val - a.val)) 0 sums' run'.val fun c n =>
        ∑ i ∈ S, (if c = 0 then y i else 1) * residueAt aes form (keyAt streams.val i) (4 * (start.val + a.val) + n) ⦄ := by
  unfold draw.strings_loop0_loop0
  have z : ∀ n, run.val[n]! = 0#u32 := fun n => UScalar.eq_of_val_eq (by rw [hrun]; exact Residue.replicate_zero rfl _ _)
  have um := umax W
  refine index_loop _ (fun j (x : long.Reader × draw.Sums OWN × alloc.vec.Vec U32) => Reads x.1 form ∧
    Both room.val (4 * (b.val - a.val)) (if j = held.val.length then 0 else j % 2 ^ 17 * (q * q)) x.2.1 x.2.2.val fun c n =>
      ∑ i ∈ Finset.range j, (if c = 0 then y held.val[i]!.at.val else 1) *
        residueAt aes form (keyAt streams.val held.val[i]!.at.val) (4 * (start.val + a.val) + n)) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨hr, h0.1, by simp [hrun], (Acc.start h0.1.1 h0.2.1 fun n _ => z n).congr (Nat.zero_le _) (fun _ _ => rfl) (by simp),
      fun o => (Acc.start (by simpa [o] using h0.1.2) (h0.2.2 o) fun n _ => z _).congr (Nat.zero_le _) (fun _ _ => rfl) (by simp)⟩
  · rintro j it it' ⟨rd, s, v⟩ hj ee ⟨r1, ok', len, w, o⟩
    have hj : j.val < held.val.length := by simpa using hj
    dsimp only at r1 ok' len w o
    rw [if_neg hj.ne] at w o
    have big := held.property
    simp only [draw.strings_loop0_loop0.body, ee, bind_tc_ok, alloc.vec.Vec.clear]
    step with Residue.slice_at_spec held j hj as ⟨h, hh⟩
    step with Residue.slice_at_spec held j hj as ⟨h1, hh1⟩
    have mem : h ∈ held.val := by rw [hh, getElem!_pos held.val _ hj]; exact List.getElem_mem hj
    rw [← hh] at hh1
    subst hh1
    step with Residue.slice_at_spec streams h1.at (hS _ (hl.mem mem)) as ⟨key, hkey⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    obtain ⟨-, -, wq, we⟩ := hl.each _ mem
    step with pour_sums_spec W A rd r1 key i2 i3 (by omega) { s with weight := h1.residue, refused := alloc.vec.Vec.new Usize } ok'
      (by omega) rfl as ⟨rd', s', p1, p2, p3⟩
    have small : j.val % 2 ^ 17 * (q * q) + q * q < 2 ^ 64 := by
      rw [show q * q = 70231389093889 from rfl]; omega
    have ek : bytes key.val = keyAt streams.val h1.at.val := by rw [hkey]; rfl
    rw [ek, h2, h3] at p3
    have now : Both room.val (4 * (b.val - a.val)) (j.val % 2 ^ 17 * (q * q) + q * q) s' v.val fun c n =>
        ∑ i ∈ Finset.range (j.val + 1), (if c = 0 then y held.val[i]!.at.val else 1) *
          residueAt aes form (keyAt streams.val held.val[i]!.at.val) (4 * (start.val + a.val) + n) := by
      refine ⟨p2, len, (w.pour p2.1 (fun n => residueAt_lt aes form _ (4 * (start.val + a.val) + n)) wq small
        fun n hn => (p3 n hn).1).congr le_rfl (fun _ _ => rfl) fun n _ => ?_,
        fun c => ((o c).pour (w := 1) (by simpa [c] using p2.2) (fun n => residueAt_lt aes form _ (4 * (start.val + a.val) + n))
          (by decide) small fun n hn => by rw [Nat.cast_one, mul_one]; exact (p3 n hn).2 c).congr le_rfl (fun _ _ => rfl) fun n _ => ?_⟩
      · beta_reduce
        rw [Finset.sum_range_succ, ← hh, ← we]; rfl
      · beta_reduce
        rw [Finset.sum_range_succ, ← hh, Nat.cast_one]; rfl
    have folded : foldBoth room a b s' v (fun s r => ControlFlow.cont (β := long.Reader × draw.Sums OWN × alloc.vec.Vec U32) (it', rd', s, r))
        ⦃ r => ∃ x : long.Reader × draw.Sums OWN × alloc.vec.Vec U32, r = .cont (it', x) ∧ Reads x.1 form ∧
          Both room.val (4 * (b.val - a.val)) (if j.val + 1 = held.val.length then 0 else (j.val + 1) % 2 ^ 17 * (q * q)) x.2.1 x.2.2.val
            fun c n => ∑ i ∈ Finset.range (j.val + 1), (if c = 0 then y held.val[i]!.at.val else 1) *
              residueAt aes form (keyAt streams.val held.val[i]!.at.val) (4 * (start.val + a.val) + n) ⦄ := by
      refine spec_mono (foldBoth_spec W room a b s' v _ hab hroom now) ?_
      rintro _ ⟨s2, v2, rfl, b1, b2, b3, b4⟩
      exact ⟨(rd', s2, v2), rfl, p1, b1, b2, b3.congr (Nat.zero_le _) (fun _ _ => rfl) fun _ _ => rfl,
        fun c => (b4 c).congr (Nat.zero_le _) (fun _ _ => rfl) fun _ _ => rfl⟩
    step as ⟨i4, h4⟩
    step with span_spec W as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    split
    · exact folded
    · rename_i c
      have c : ¬ (j.val + 1) % 2 ^ 17 = 0 := fun d => c (UScalar.eq_of_val_eq (by rw [h6, h4, h5, d]; rfl))
      step as ⟨i7, h7⟩
      split
      · exact folded
      · rename_i d
        have d : ¬ j.val + 1 = held.val.length := fun u => d (UScalar.eq_of_val_eq (by rw [h7, u]; simp))
        have e : j.val % 2 ^ 17 * (q * q) + q * q = (j.val + 1) % 2 ^ 17 * (q * q) := by
          rw [show (j.val + 1) % 2 ^ 17 = j.val % 2 ^ 17 + 1 by omega, Nat.add_mul, one_mul]
        refine (spec_ok _).2 ⟨(rd', s', v), rfl, p1, ?_⟩
        rw [if_neg d, ← e]; exact now
  · rintro it it' ⟨rd, s, v⟩ ee ⟨r1, h⟩
    simp only [draw.strings_loop0_loop0.body, ee, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, ?_⟩
    rw [if_pos (by simp), show (Slice.len held).val = held.val.length by simp] at h
    convert h using 3
    exact hl.sum _

theorem fill_strings_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (OWN : Bool) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (G : Region) (held : Slice draw.Held) (parts : Slice (draw.Part U32))
    {S U e y l} (hl : Lists S U e y held.val) (hS : ∀ i ∈ S, i < streams.val.length) (hc : G.start.val < 2 ^ 50 ∧ G.len.val < cap)
    (h : Spread 1 OWN G.len.val (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l 0 0 parts.val) :
    draw.strings OWN reader streams G held parts ⦃ reader' parts' => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread 1 OWN G.len.val (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l upto next parts'.val ⦄ := by
  unfold draw.strings
  have um := umax W
  rw [cap_eq] at hc
  step as ⟨blocks, hb⟩
  have hb : blocks.val = (G.len.val + 3) / 4 := hb
  step with chunk_spec hr true as ⟨chunk, hk⟩
  have hk : 0 < chunk.val ∧ chunk.val ≤ 1088 := by rw [hk]; cases form <;> simp [chunkOf]
  have : (if blocks < chunk then 2#usize * blocks else 2#usize * chunk) ⦃ r => r.val = 2 * min blocks.val chunk.val ⦄ := by
    split
    · step as ⟨r, hr⟩; scalar_tac
    · step as ⟨r, hr⟩; scalar_tac
  step with this as ⟨room, hroom⟩
  step with sums_new_spec W A OWN room (by omega) as ⟨sums, h0⟩
  step as ⟨i, hi⟩
  step as ⟨run, hrun, _⟩
  have : draw.strings_loop0 reader streams G.stream G.family G.unit G.slot G.also G.name G.copy G.apart G.len G.start held parts blocks
      chunk room sums run 0#usize 0#usize ⦃ reader' parts' _ => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧ Spread 1 OWN G.len.val
        (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l upto next parts'.val ⦄ := by
    unfold draw.strings_loop0
    refine loop.spec_decr_nat (fun x => blocks.val - x.2.2.2.2.1.val) (fun x => Reads x.1 form ∧ Clear x.2.2.1 room.val ∧
      x.2.2.2.1.val.length = 4 * room.val ∧ x.2.2.2.2.1.val ≤ blocks.val ∧ Spread 1 OWN G.len.val
        (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l (4 * x.2.2.2.2.1.val) x.2.2.2.2.2.val x.2.1.val)
      _ _ _ ?_ ⟨hr, h0, by simp [hrun, hi], by simp, h⟩
    rintro ⟨rd, ps, s, v, a, next⟩ ⟨r1, c1, lv, ha, sp⟩
    dsimp only at r1 c1 lv ha sp
    simp only [draw.strings_loop0.body, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i lt
      have lt : a.val < blocks.val := lt
      step with run_end_spec W chunk G a blocks hk.1 (by omega) (by omega) lt as ⟨b, b1, b2, b3⟩
      step with core.slice.Slice.fill.spec core.clone.CloneU32 v.slice 0#u32 ((spec_ok _).2 rfl) as ⟨z, z1, z2⟩
      step with strings_run W A rd r1 streams G.start held room s ⟨z⟩ a b hl hS b1.le (by omega) (by omega) c1
        (z2.trans (congrArg (List.replicate · _) lv)) as ⟨rd', s', v', r2, both⟩
      obtain ⟨ok', lv', w, o⟩ := both
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      step with spread_spec W core.marker.CopyU32 ps next v'.deref 1#usize i5 i6 i8 (h6 ▸ sp) (by omega) (by omega)
        (by simp; omega) (by simp; omega) (by simp) (by omega) (fun c hc oc t ht _ => by
          have hc : c ≤ 1 := hc
          rw [deref_val, StringSum, h6, show 4 * G.start.val + (4 * a.val + t) = 4 * (G.start.val + a.val) + t by omega]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
          · simpa using w.isQ (n := t) (by omega) (by omega)
          · simpa [h5] using (o (oc rfl)).isQ (n := t) (by omega) (by omega)) as ⟨next', ps', sp'⟩
      refine ⟨r2, ⟨ok', w.zero, fun c => (o c).zero⟩, lv', b2, ?_, by omega⟩
      rwa [show i6.val + i8.val = 4 * b.val by omega] at sp'
    · rename_i lt
      have lt : ¬ a.val < blocks.val := lt
      exact (spec_ok _).2 ⟨r1, _, _, by omega, sp⟩
  step with this as ⟨rd, ps, v, r1, upto, next, r2, r3⟩
  refine spec_bind (spec_bind (Reader.wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial) fun _ (_ : True) => ?_
  exact (spec_ok _).2 ⟨r1, upto, next, r2, r3⟩

end Refine.SeedEngine.Batch.Proof.Draw

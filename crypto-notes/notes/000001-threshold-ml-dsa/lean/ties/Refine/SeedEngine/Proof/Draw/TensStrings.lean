import Refine.SeedEngine.Proof.Draw.TensFold
import Refine.SeedEngine.Proof.Draw.TensSink
import Refine.SeedEngine.Proof.Draw.TensSort
import Refine.SeedEngine.Proof.Draw.Of
import Refine.SeedEngine.Proof.Short
/-! # Regions of strings of ten bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The sums are A n for the strings n, modulo 2^32. -/
def Has (s : draw.tens.Sums) (room : ℕ) (A : ℕ → ℕ) : Prop := Room s room ∧ ∀ g < room,
  ((s.both.val[g]!).val : ZMod (2 ^ 32)) = A (3 * g) + 2 ^ 16 * A (3 * g + 1) ∧ ((s.third.val[g]!).val : ZMod (2 ^ 32)) = A (3 * g + 2)
theorem Clear.has {s room} (h : Clear s room) : Has s room fun _ => 0 := ⟨h.1, fun g hg => by rw [(h.2 g hg).1, (h.2 g hg).2]; simp⟩
theorem Has.congr {s room A B} (h : Has s room A) (e : ∀ n, B n = A n) : Has s room B := by rwa [funext e]
theorem cast_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e : (a : ZMod (2 ^ 32)) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
theorem Has.cell {s room A} (h : Has s room A) (hA : ∀ n, A n < 2 ^ 16) {g k} (hg : g < room) (hk : k < 3) :
    cell s g k = A (3 * g + k) := by
  have a0 := hA (3 * g)
  have a1 := hA (3 * g + 1)
  have a2 := hA (3 * g + 2)
  have e1 : (s.both.val[g]!).val = A (3 * g) + 2 ^ 16 * A (3 * g + 1) :=
    cast_inj (UScalar.hBounds _) (by omega) (by rw [(h.2 g hg).1]; push_cast; rfl)
  have e2 : (s.third.val[g]!).val = A (3 * g + 2) := cast_inj (UScalar.hBounds _) (by omega) (h.2 g hg).2
  unfold Tens.cell half
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [if_neg (by omega), e1]; simp only [Nat.add_zero, Nat.mul_zero, pow_zero, Nat.div_one]; omega
  · rw [if_neg (by omega), e1]; omega
  · rw [if_pos rfl, e2]; omega
theorem Has.add {s s' room A} {x : ℕ → ℕ} (h : Has s room A) (a : Adds s s' room fun n => x n) : Has s' room fun n => A n + x n :=
  ⟨a.1, fun g hg => ⟨by rw [(a.2 g hg).1, (h.2 g hg).1]; push_cast; ring, by rw [(a.2 g hg).2, (h.2 g hg).2]; push_cast; ring⟩⟩
theorem sum_lt {S : Finset ℕ} {f : ℕ → ℕ} {B : ℕ} (h : ∀ i ∈ S, f i ≤ B) : ∑ i ∈ S, f i ≤ S.card * B :=
  Finset.sum_le_card_nsmul S f B h

/-- The weight of set number i in plane k. -/
def weightIn (held : List draw.Held) (k i : ℕ) : ℕ := if k < 3 then held[i]!.short.val else 1
/-- All streams on one run of blocks. -/
theorem pour_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (reader : long.Reader) {form} (hr : Reads reader form)
    (streams : Slice (Array U8 64#usize)) (held : Slice draw.Held) (first count : Usize) (own : Bool) (sums : draw.tens.Sums)
    (wide : Slice U64) {room : ℕ} (hh : ∀ h ∈ held.val, h.at.val < streams.val.length ∧ h.short.val < 1021)
    (hn : held.val.length < 2 ^ 40) (hc : first.val + count.val < 2 ^ 56) (hroom : 4 * count.val ≤ room) (h0 : Has sums room fun _ => 0)
    (hl : wide.val.length = (3 + 3 * own.toNat) * room) (hz : ∀ n : ℕ, (wide.val[n]!).val = 0) :
    draw.tens.pour reader streams held (first, count, own) sums wide ⦃ reader' sums' wide' => Reads reader' form ∧
      Has sums' room (fun _ => 0) ∧ wide'.val.length = wide.val.length ∧ ∀ k < 3 + 3 * own.toNat, ∀ g < 4 * count.val,
        (wide'.val[k * room + g]!).val = ∑ i ∈ Finset.range held.val.length, weightIn held.val k i *
          shortAt aes form (keyAt streams.val held.val[i]!.at.val) (12 * first.val + (3 * g + k % 3)) ⦄ := by
  have um := umax W
  set x := fun i n : ℕ => if n < 12 * count.val then shortAt aes form (keyAt streams.val held.val[i]!.at.val) (12 * first.val + n) else 0 with hx
  have xl : ∀ i n : ℕ, x i n ≤ 1020 := fun i n => by
    have := shortAt_lt aes form (keyAt streams.val held.val[i]!.at.val) (12 * first.val + n)
    simp only [hx]; split <;> omega
  have mem : ∀ i < held.val.length, held.val[i]! ∈ held.val := fun i hi => by rw [getElem!_pos held.val _ hi]; exact List.getElem_mem hi
  unfold draw.tens.pour draw.tens.pour_loop
  refine index_loop _ (fun j (z : long.Reader × draw.tens.Sums × Slice U64 × Usize) => Reads z.1 form ∧ z.2.2.2.val ≤ j ∧ z.2.2.2.val < 64 ∧
    (j = held.val.length → z.2.2.2.val = 0) ∧ (∀ i, j - z.2.2.2.val ≤ i → i < j → held.val[i]!.short = held.val[j]!.short) ∧
    Has z.2.1 room (fun n => ∑ i ∈ Finset.Ico (j - z.2.2.2.val) j, x i n) ∧ z.2.2.1.val.length = wide.val.length ∧
    ∀ k < 3 + 3 * own.toNat, ∀ g < 4 * count.val, (z.2.2.1.val[k * room + g]!).val =
      ∑ i ∈ Finset.range (j - z.2.2.2.val), weightIn held.val k i * x i (3 * g + k % 3)) _ _ _ _ (by simp)
    ⟨hr, by simp, by simp, by simp, by simp, h0.congr (by simp), rfl, fun k _ g _ => (hz _).trans (by simp)⟩ ?_ ?_
  · rintro j it it' ⟨rd, s, v, c⟩ hj ee ⟨r1, c1, c2, -, same, has, lv, sv⟩
    have hj : j.val < held.val.length := by simpa using hj
    dsimp only at r1 c1 c2 same has lv sv
    simp only [draw.tens.pour_loop.body, ee, bind_tc_ok, alloc.vec.Vec.clear]
    step with Residue.slice_at_spec held j hj as ⟨h, eh⟩
    obtain ⟨m1, m2⟩ := hh _ (eh ▸ mem _ hj)
    step with Residue.slice_at_spec streams h.at m1 as ⟨key, hkey⟩
    step with pour_sums_spec W A rd r1 key first count hc { s with refused := alloc.vec.Vec.new Usize } has.1 hroom rfl as ⟨rd', s', p1, p2⟩
    have ek : bytes key.val = keyAt streams.val held.val[j.val]!.at.val := by rw [hkey, eh]; rfl
    have now : Has s' room fun n => ∑ i ∈ Finset.Ico (j.val - c.val) (j.val + 1), x i n := by
      refine (Has.add (s := { s with refused := alloc.vec.Vec.new Usize }) (x := x j.val)
        (A := fun n => ∑ i ∈ Finset.Ico (j.val - c.val) j.val, x i n) ⟨has.1, has.2⟩ (p2.congr fun n _ => ?_)).congr fun n => ?_
      · simp only [hx, ek]; split <;> simp
      · rw [Finset.sum_Ico_succ_top (by omega)]
    step as ⟨c', e1⟩
    step with ends_spec held j c' hj as ⟨b, eb⟩
    split
    · step as ⟨i1, e2⟩
      step with Residue.slice_at_spec held j hj as ⟨h1, eh1⟩
      step with flush_spec W v s' i1 h1.short own now.1 (by omega) (lv.trans hl) (by rw [eh1, ← eh]; omega) (fun k hk g hg => by
        rw [sv k hk g (by omega)]
        have := sum_lt (S := Finset.range (j.val - c.val)) (f := fun i => weightIn held.val k i * x i (3 * g + k % 3)) (B := 1021 * 1020)
          fun i hi => Nat.mul_le_mul (by
            have := (hh _ (mem i (by have := Finset.mem_range.1 hi; omega))).2
            unfold weightIn; split <;> omega) (xl _ _)
        rw [Finset.card_range] at this
        omega) as ⟨v', s2, l2, cl, q⟩
      refine ⟨_, rfl, p1, by simp, by simp, by simp, fun i h1 h2 => by simp at h1; omega, cl.has.congr (by simp), l2.trans lv,
        fun k hk g hg => ?_⟩
      dsimp only
      rw [q k hk g (by omega), sv k hk g hg, now.cell (fun n => by
        have := sum_lt (S := Finset.Ico (j.val - c.val) (j.val + 1)) (f := fun i => x i n) fun i _ => xl i n
        rw [Nat.card_Ico] at this
        omega) (by omega) (Nat.mod_lt _ (by omega)), show j.val + 1 - (0#usize : Usize).val = j.val + 1 by simp,
        Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j.val - c.val)) (show j.val - c.val ≤ j.val + 1 by omega),
        Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [Finset.mem_Ico] at hi
      rw [mul_comm, weightIn, eh1]
      by_cases d : i = j.val
      · rw [d]
      · rw [same i hi.1 (by omega)]
    · rename_i d
      obtain ⟨d1, d2, d3⟩ := eb.1 (by simpa using d)
      have e3 : j.val + 1 - c'.val = j.val - c.val := by omega
      refine (spec_ok _).2 ⟨_, rfl, p1, by dsimp only; omega, by dsimp only; omega, fun u => by omega, fun i h1 h2 => ?_, ?_, lv, ?_⟩
      · dsimp only at h1
        rw [d3]
        by_cases u : i = j.val
        · rw [u]
        · exact same i (by omega) (by omega)
      · dsimp only; rwa [e3]
      · dsimp only; rwa [e3]
  · rintro it it' ⟨rd, s, v, c⟩ ee ⟨r1, -, -, c0, -, has, lv, sv⟩
    simp only [draw.tens.pour_loop.body, ee, bind_tc_ok]
    have c0 : c.val = 0 := c0 (by simp)
    dsimp only at has sv
    rw [c0, show (Slice.len held).val = held.val.length by simp, Nat.sub_zero] at has sv
    refine (spec_ok _).2 ⟨_, rfl, r1, has.congr (by simp), lv, fun k hk g hg => ?_⟩
    rw [sv k hk g hg]
    exact Finset.sum_congr rfl fun i _ => by simp only [hx]; rw [if_pos (by omega)]

theorem thirds_spec (W : Words64) (run : Slice U32) (first : Usize) (wide : Slice U64)
    (h : ∀ g < wide.val.length, first.val + 3 * g < run.val.length) :
    draw.tens.thirds run first wide ⦃ r => r.val.length = run.val.length ∧
      (∀ g < wide.val.length, (r.val[first.val + 3 * g]!).val = (wide.val[g]!).val % 1021) ∧
      ∀ n, (∀ g < wide.val.length, n ≠ first.val + 3 * g) → r.val[n]! = run.val[n]! ⦄ := by
  have big := run.property
  unfold draw.tens.thirds draw.tens.thirds_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = run.val.length ∧
    (∀ g < k, (r.val[first.val + 3 * g]!).val = (wide.val[g]!).val % 1021) ∧
      ∀ n, (∀ g < k, n ≠ first.val + 3 * g) → r.val[n]! = run.val[n]!) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨p1, p2, p3⟩
    have hj : j.val < wide.val.length := by simpa using hj
    have := h _ hj
    simp only [draw.tens.thirds_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec wide j hj as ⟨i1, e1⟩
    step with fp.reduce_word_spec i1 as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨y, e5⟩
    have e4 : i4.val = first.val + 3 * j.val := by omega
    refine ⟨_, rfl, by simp [e5, p1], fun g hg => ?_, fun n hn => ?_⟩
    · by_cases c : g = j.val
      · subst c; rw [← e4, show y.val[i4.val]! = i2 by rw [e5]; simp_lists, e2, e1]
      · rw [show y.val[first.val + 3 * g]! = x.val[first.val + 3 * g]! by rw [e5]; simp_lists, p2 g (by omega)]
    · have := hn j.val (by omega)
      rw [show y.val[n]! = x.val[n]! by rw [e5]; simp_lists, p3 n fun g hg => hn g (by omega)]
  · rintro it it' x e I
    simp only [draw.tens.thirds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

/-- The planes of wide sums go to the run, three to a plane of strings. -/
theorem planes_loop (W : Words64) (planes room : Usize) (wide : alloc.vec.Vec U64) (run : alloc.vec.Vec U32) (a b : Usize) {own : Bool}
    (hp : planes.val = 3 + 3 * own.toNat) (hw : wide.val.length = planes.val * room.val) (hr : run.val.length = planes.val * room.val)
    (hab : a.val ≤ b.val) (hc : 4 * (b.val - a.val) ≤ room.val) (hb : room.val < 2 ^ 40) :
    draw.tens.strings_loop0_loop0 ⟨0#usize, planes⟩ room wide run a b ⦃ r => r.val.length = run.val.length ∧
      ∀ k < planes.val, ∀ g < 4 * (b.val - a.val),
        (r.val[3 * (k / 3 * room.val) + k % 3 + 3 * g]!).val = (wide.val[k * room.val + g]!).val % 1021 ⦄ := by
  have um := umax W
  have ow := Bool.toNat_le own
  have small : planes.val * room.val ≤ 6 * room.val := Nat.mul_le_mul_right _ (by omega)
  have third : ∀ k < planes.val, 3 * (k / 3 * room.val) + 3 * room.val ≤ planes.val * room.val := fun k hk => by
    rw [← Nat.mul_assoc, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have apart : ∀ j k g g', j < k → k < 6 → g < room.val → g' < room.val →
      3 * (j / 3 * room.val) + j % 3 + 3 * g ≠ 3 * (k / 3 * room.val) + k % 3 + 3 * g' := fun j k g g' h1 h2 h3 h4 => by
    by_cases c : j / 3 = k / 3
    · rw [c]; omega
    · rw [show j / 3 = 0 by omega, show k / 3 = 1 by omega]; omega
  unfold draw.tens.strings_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => r.val.length = run.val.length ∧ ∀ k < j, ∀ g < 4 * (b.val - a.val),
    (r.val[3 * (k / 3 * room.val) + k % 3 + 3 * g]!).val = (wide.val[k * room.val + g]!).val % 1021) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨p1, p2⟩
    have t := third _ hj
    have pl := plane_le (n := room.val) hj
    simp only [draw.tens.strings_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    step as ⟨i, e0⟩
    have : i.val * room.val ≤ Usize.max := by rw [e0]; omega
    step as ⟨i1, e1⟩
    rw [e0] at e1
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have : i2.val + i3.val ≤ Usize.max := by omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val ≤ wide.length := by simp only [alloc.vec.Vec.length]; omega
    step as ⟨s1, g1, g2⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have : i7.val ≤ s1.length := by simp only [Slice.length, alloc.vec.Vec.length] at *; omega
    step as ⟨s2, k1, k2⟩
    have k2 : s2.val.length = 4 * (b.val - a.val) := by rw [← e6, ← e7]; exact k2
    have e4 : i4.val = 3 * (j.val / 3 * room.val) + j.val % 3 := by omega
    step with thirds_spec W x.slice i4 s2 (fun g hg => show _ < x.val.length by omega) as ⟨y, q1, q2, q3⟩
    refine ⟨_, rfl, q1.trans p1, fun k hk g hg => ?_⟩
    rw [vec_mk_val]
    by_cases c : k = j.val
    · subst c
      rw [← e4, q2 g (by omega), k1, List.getElem!_slice _ _ _ _ (by simp only [Slice.length] at *; omega), g1, List.getElem!_drop, e5,
        Nat.zero_add]
    · rw [q3 _ fun g' hg' => e4 ▸ apart k j.val g g' (by omega) (by omega) (by omega) (by omega)]
      exact p2 k (by omega) g hg
  · rintro it it' x e I
    simp only [draw.tens.strings_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- v is string p of the sums over the held sets, with their weights in plane 0 and with none in plane 1. -/
def TenSum (held : List draw.Held) (x : ℕ → ℕ → ℕ) (base c p : ℕ) (v : U32) : Prop :=
  IsS v (held.map fun h => (if c = 0 then resS h.short else 1) * x h.at.val (base + p)).sum

theorem fill_tens_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (own : Bool) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (G : Region) (held : Slice draw.Held) (parts : Slice (draw.Part U32))
    {l} (hh : ∀ h ∈ held.val, h.at.val < streams.val.length ∧ h.short.val < 1021) (hn : held.val.length < 2 ^ 40)
    (hs : G.start.val < 2 ^ 55) (hc : G.len.val < 2 ^ 39)
    (h : Spread 1 own G.len.val (TenSum held.val (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l 0 0 parts.val) :
    draw.tens.strings reader streams G held own parts ⦃ reader' parts' => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread 1 own G.len.val (TenSum held.val (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l upto next parts'.val ⦄ := by
  unfold draw.tens.strings
  have um := umax W
  have ow := Bool.toNat_le own
  step as ⟨blocks, hb⟩
  have hb : blocks.val = (G.len.val + 11) / 12 := hb
  step with chunk_spec hr true as ⟨chunk, hk⟩
  have hk : 0 < chunk.val ∧ chunk.val ≤ 1088 := by rw [hk]; cases form <;> simp [chunkOf]
  step with sorted_spec W held (fun x hx => (hh x hx).2) as ⟨sorted, perm⟩
  have : (if blocks < chunk then ok blocks else ok chunk) ⦃ r => r.val = min blocks.val chunk.val ⦄ := by
    split <;> refine (spec_ok _).2 ?_ <;> scalar_tac
  step with this as ⟨least, hl⟩
  step as ⟨room, hroom⟩
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl room as ⟨v, hv⟩
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl room as ⟨v1, hv1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨planes, hp⟩
  have hp : planes.val = 3 + 3 * own.toNat := by omega
  have small : planes.val * room.val ≤ 6 * room.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i2, hi2⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i2 as ⟨wide, hwide⟩
  step as ⟨i3, hi3⟩
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl i3 as ⟨run, hrun⟩
  have : draw.tens.strings_loop0 reader streams G.stream G.family G.unit G.slot G.also G.name G.copy G.apart G.len G.start own parts blocks
      chunk sorted room ⟨v, v1, alloc.vec.Vec.new Usize⟩ planes wide run 0#usize 0#usize ⦃ reader' parts' _ _ => Reads reader' form ∧
        ∃ upto next, G.len.val ≤ upto ∧ Spread 1 own G.len.val
          (TenSum held.val (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l upto next parts'.val ⦄ := by
    unfold draw.tens.strings_loop0
    refine loop.spec_decr_nat (fun x => blocks.val - x.2.2.2.2.2.1.val) (fun x => Reads x.1 form ∧ Has x.2.2.1 room.val (fun _ => 0) ∧
      x.2.2.2.1.val.length = planes.val * room.val ∧ (∀ n : ℕ, (x.2.2.2.1.val[n]!).val = 0) ∧
      x.2.2.2.2.1.val.length = planes.val * room.val ∧ x.2.2.2.2.2.1.val ≤ blocks.val ∧ Spread 1 own G.len.val
        (TenSum held.val (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l (12 * x.2.2.2.2.2.1.val)
          x.2.2.2.2.2.2.val x.2.1.val) _ _ _ ?_
      ⟨hr, Clear.has ⟨⟨by simp [hv], by simp [hv1]⟩, fun g _ => ⟨by rw [hv]; exact Residue.replicate_zero rfl _ _,
        by rw [hv1]; exact Residue.replicate_zero rfl _ _⟩⟩, by simp [hwide, hi2], fun n => by rw [hwide]; exact Residue.replicate_zero rfl _ _,
        by simp [hrun, hi3], by simp, h⟩
    rintro ⟨rd, ps, s, w, r, a, next⟩ ⟨r1, c1, lw, zw, lr, ha, sp⟩
    dsimp only at r1 c1 lw zw lr ha sp
    simp only [draw.tens.strings_loop0.body, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i lt
      have lt : a.val < blocks.val := lt
      step with run_end_spec W chunk G a blocks hk.1 (by omega) (by omega) lt as ⟨b, b1, b2, b3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step with pour_spec W A rd r1 streams sorted.deref i4 i5 own s w.slice (room := room.val)
        (fun x hx => hh x (perm.subset (by simpa using hx))) (by rw [deref_val, perm.length_eq]; exact hn) (by omega) (by omega) c1
        (hp ▸ lw) zw as ⟨rd', s', w', r2, c2, lw', sums⟩
      step with planes_loop W planes room ⟨w'⟩ r a b hp (lw'.trans lw) lr b1.le (by omega) (by omega) as ⟨r', lr', q⟩
      step with core.slice.Slice.fill.spec core.clone.CloneU64 w' 0#u64 ((spec_ok _).2 rfl) as ⟨z, z1, z2⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      step with spread_own W core.marker.CopyU32 ps next r'.deref 1#usize i6 i7 i9 (h7 ▸ sp) (by omega) (by omega)
        (by rw [deref_val, lr', lr, h6, hp]; simp; ring_nf; rfl) (by simp; omega) (by simp) (by omega) (fun c hc oc t ht _ => by
          have hc : c ≤ 1 := hc
          have hk : 3 * c + t % 3 < planes.val := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
            · omega
            · rw [hp, oc rfl]; simp; omega
          have e := q _ hk (t / 3) (by omega)
          rw [vec_mk_val w', sums _ (hp ▸ hk) _ (by omega), show (3 * c + t % 3) / 3 = c by omega, show (3 * c + t % 3) % 3 = t % 3 by omega,
            show 3 * (c * room.val) + t % 3 + 3 * (t / 3) = c * i6.val + t by rw [h6, Nat.mul_left_comm c]; omega,
            Nat.div_add_mod, deref_val] at e
          rw [deref_val]
          refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
          rw [resS, e, ZMod.natCast_mod, ← (perm.map _).sum_eq, sum_map_range, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.cast_mul, h7, h4, show 12 * G.start.val + (12 * a.val + t) = 12 * (G.start.val + a.val) + t by omega, weightIn]
          congr 1
          by_cases d : c = 0
          · rw [if_pos (by omega), if_pos d]; rfl
          · rw [if_neg (by omega), if_neg d, Nat.cast_one]) as ⟨next', ps', sp'⟩
      refine ⟨r2, c2, z1.trans (lw'.trans lw), fun n => by rw [vec_mk_val, z2]; exact Residue.replicate_zero rfl _ _, lr'.trans lr, b2, ?_,
        by omega⟩
      rwa [show i7.val + i9.val = 12 * b.val by omega] at sp'
    · rename_i lt
      have lt : ¬ a.val < blocks.val := lt
      exact (spec_ok _).2 ⟨r1, _, _, by omega, sp⟩
  step with this as ⟨rd, ps, w, r, r1, upto, next, r2, r3⟩
  refine spec_bind (wipe_spec _ Refine.Mldsa.u64_returns w) fun _ _ => ?_
  refine spec_bind (wipe_spec _ Refine.Mldsa.u32_returns r) fun _ _ => ?_
  exact (spec_ok _).2 ⟨r1, upto, next, r2, r3⟩

end Refine.SeedEngine.Batch.Proof.Draw.Tens

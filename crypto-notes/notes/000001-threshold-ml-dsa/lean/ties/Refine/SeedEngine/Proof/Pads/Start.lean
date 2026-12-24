import Refine.SeedEngine.Proof.Lanes
/-! # The start of the pads -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
namespace Start

theorem bytes_setSlice (l w : List U8) (i : ℕ) : bytes (l.setSlice! i w) = (bytes l).setSlice! i (bytes w) := by
  simp [List.setSlice!, bytes, List.map_take, List.map_drop]
theorem bytes_set (l : List U8) (i : ℕ) (x : U8) : bytes (l.set i x) = (bytes l).set i (byte x) := by simp [bytes, List.map_set]
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (by simp)
theorem cut (b : Bytes) (n : ℕ) (h : n ≤ b.length) : ∃ x y, b = x ++ y ∧ x.length = n ∧ y.length = b.length - n :=
  ⟨b.take n, b.drop n, (List.take_append_drop ..).symm, by simp [h], by simp⟩
theorem set_front (x z w : Bytes) (h : x.length = w.length) : (x ++ z).setSlice! 0 w = w ++ z := by
  simpa using setSlice_mid [] x z w 0 rfl h
theorem set_back (x z w : Bytes) (i : ℕ) (hi : x.length = i) (h : z.length = w.length) : (x ++ z).setSlice! i w = x ++ w := by
  simpa using setSlice_mid x z [] w i hi h
theorem new_block (b a c d e : Bytes) (hb : b.length = 136) (ha : a.length = 64) (hc : c.length = 2) (hd : d.length = 64)
    (he : e.length = 4) : ∃ y : Bytes, y.length = 2 ∧
      (((b.setSlice! 0 a).setSlice! 66 c).setSlice! 68 d).setSlice! 132 e = a ++ y ++ (c ++ d ++ e) := by
  obtain ⟨x1, b, rfl, h1, k1⟩ := cut b 64 (by omega)
  obtain ⟨x2, b, rfl, h2, k2⟩ := cut b 2 (by omega)
  obtain ⟨x3, b, rfl, h3, k3⟩ := cut b 2 (by omega)
  obtain ⟨x4, x5, rfl, h4, k4⟩ := cut b 64 (by omega)
  refine ⟨x2, h2, ?_⟩
  rw [set_front _ _ _ (by omega), ← List.append_assoc, ← List.append_assoc, setSlice_mid _ _ _ _ _ (by simp; omega) (by omega),
    ← List.append_assoc, setSlice_mid _ _ _ _ _ (by simp; omega) (by omega), set_back _ _ _ _ (by simp; omega) (by omega)]
  simp
theorem covers_block (b a d e : Bytes) (c : Fin 256) (hb : b.length = 136) (ha : a.length = 64) (hd : d.length = 64)
    (he : e.length = 3) : ∃ y : Bytes, y.length = 4 ∧
      (((b.setSlice! 0 a).set 68 c).setSlice! 69 d).setSlice! 133 e = a ++ y ++ ([c] ++ d ++ e) := by
  obtain ⟨x1, b, rfl, h1, k1⟩ := cut b 64 (by omega)
  obtain ⟨x2, b, rfl, h2, k2⟩ := cut b 4 (by omega)
  obtain ⟨x3, b, rfl, h3, k3⟩ := cut b 1 (by omega)
  obtain ⟨x4, x5, rfl, h4, k4⟩ := cut b 64 (by omega)
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h3
  refine ⟨x2, h2, ?_⟩
  rw [set_front _ _ _ (by omega), ← List.append_assoc, List.set_append_right _ _ (by simp; omega),
    show 68 - (a ++ x2).length = 0 by simp; omega, List.singleton_append, List.set_cons_zero, ← List.singleton_append,
    ← List.append_assoc, ← List.append_assoc, setSlice_mid _ _ _ _ _ (by simp; omega) (by omega),
    set_back _ _ _ _ (by simp; omega) (by omega)]
  simp
theorem key_block : bytes ((Array.repeat 136#usize 0#u8).val.setSlice! 0 lanes.KEY_HEAD.to_slice.val) = keyBlock (List.replicate 32 0) := by
  unfold lanes.KEY_HEAD; decide +kernel

/-- The first i states have taken their blocks f l. -/
def Fed (s0 s : lanes.States) (f : ℕ → Bytes) (i : ℕ) : Prop :=
  ∀ l < 4, side s l = if l < i then xorBlock (side s0 l) (f l) else side s0 l
theorem Fed.zero (s f) : Fed s s f 0 := fun _ _ => by simp
theorem Fed.next {s0 s s' f i b} (h : Fed s0 s f i) (h' : ∀ l < 4, side s' l = if l = i then xorBlock (side s l) b else side s l)
    (e : b = f i) : Fed s0 s' f (i + 1) := fun l hl => by
  rw [h' l hl, h l hl]
  by_cases c : l = i
  · subst c; simp [e]
  · rw [if_neg c]; exact if_congr (by omega) rfl rfl
/-- The block holds m bytes of any value between x and z. -/
def Between (x z : Bytes) (m : ℕ) (b : Array U8 136#usize) : Prop := ∃ y : Bytes, y.length = m ∧ bytes b.val = x ++ y ++ z
theorem Between.set {x z m b} (h : Between x z m b) {b' : Array U8 136#usize} {w : List U8} {i} (hi : x.length = i) (hw : w.length = m)
    (e : b'.val = b.val.setSlice! i w) : bytes b'.val = x ++ bytes w ++ z := by
  obtain ⟨y, hy, h⟩ := h
  rw [e, bytes_setSlice, h, setSlice_mid _ _ _ _ _ hi (by simp; omega)]
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = (l[i]).val := by
  rw [getElem!_pos _ _ (by simpa)]; simp [nats]
theorem keyList_get (v : alloc.vec.Vec (Array U8 32#usize)) (i : ℕ) (h : i < v.val.length) : (keyList v)[i]! = bytes (v.val[i]).val := by
  rw [getElem!_pos _ _ (by simpa [keyList])]; simp [keyList]
/-- n empty vectors. -/
def Empty (v : alloc.vec.Vec (alloc.vec.Vec U8)) (n : ℕ) : Prop := v.val.length = n ∧ ∀ x ∈ v.val, x.val = []
theorem Empty.zero (c : Usize) : Empty (alloc.vec.Vec.with_capacity _ c) 0 := ⟨rfl, by simp⟩
theorem holds_of {s : lanes.States} {v n} {t : ℕ → Tape} (hn : n ≤ 4) (hv : Empty v n)
    (h : ∀ l < n, ∀ j, t l j = readByte (keccakF^[j / 136 + 1] (side s l)) (j % 136)) :
    Holds ⟨s, v, Array.repeat 4#usize 0#usize⟩ n t fun _ => 0 := by
  refine ⟨hn, hv.1, fun l hl => by rw [repeat_get _ _ _ hl]; rfl, 0, by norm_num, fun l hl => ⟨?_, fun j => by
    dsimp only; rewrite [Nat.zero_add]; exact h l hl j⟩⟩
  have := hv.1
  rw [getElem!_pos _ _ (by dsimp only; omega), hv.2 _ (List.getElem_mem _)]
  rfl

theorem new_keys (k : keys.Keys) (these : Slice Usize) (s : lanes.States) (b : Array U8 136#usize) (h4 : these.val.length ≤ 4)
    (hl : ∀ l ∈ these.val, l.val < k.pairs.val.length) (hb : Between [1, 136, 2, 1, 0] (List.replicate 99 0) 32 b) :
    pads.Pads.new_loop0 ⟨0#usize, these.len⟩ k these s b ⦃ k' s' _ => k' = k ∧
      Fed s s' (fun l => keyBlock (keyList k.pairs)[(nats these.val)[l]!]!) these.val.length ⦄ := by
  unfold pads.Pads.new_loop0
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => Between [1, 136, 2, 1, 0] (List.replicate 99 0) 32 q.2 ∧
    Fed s q.1 (fun l => keyBlock (keyList k.pairs)[(nats these.val)[l]!]!) i) _ _ _ _ (by simp) ⟨hb, Fed.zero _ _⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < these.val.length := by simpa using hi
    have hp := hl _ (List.getElem_mem hi')
    simp only [pads.Pads.new_loop0.body, e, bind_tc_ok]
    step as ⟨u, back, _, hu, hback⟩
    step as ⟨j, hj⟩
    subst hj
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨s2, hs⟩
    have e' := h1.set (b' := back w) (w := a.val) (i := 5) rfl (by simp) (by rw [hback, hw, hv, to_slice_val])
    refine ⟨_, rfl, ⟨_, by simp, e'⟩, h2.next hs ?_⟩
    rw [e', nats_get _ _ hi', keyList_get _ _ hp, ha, keyBlock]
  · rintro it it' ⟨s1, b1⟩ e ⟨-, h2⟩
    simp only [pads.Pads.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h2⟩

theorem covers_keys (k : keys.Keys) (these : Slice Usize) (s : lanes.States) (b : Array U8 136#usize) (h4 : these.val.length ≤ 4)
    (hl : ∀ l ∈ these.val, l.val < k.covers.val.length) (hb : Between [1, 136, 2, 1, 0] (List.replicate 99 0) 32 b) :
    pads.Pads.covers_loop0 ⟨0#usize, these.len⟩ k these s b ⦃ k' s' _ => k' = k ∧
      Fed s s' (fun l => keyBlock (keyList k.covers)[(nats these.val)[l]!]!) these.val.length ⦄ := by
  unfold pads.Pads.covers_loop0
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => Between [1, 136, 2, 1, 0] (List.replicate 99 0) 32 q.2 ∧
    Fed s q.1 (fun l => keyBlock (keyList k.covers)[(nats these.val)[l]!]!) i) _ _ _ _ (by simp) ⟨hb, Fed.zero _ _⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < these.val.length := by simpa using hi
    have hp := hl _ (List.getElem_mem hi')
    simp only [pads.Pads.covers_loop0.body, e, bind_tc_ok]
    step as ⟨u, back, _, hu, hback⟩
    step as ⟨j, hj⟩
    subst hj
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨s2, hs⟩
    have e' := h1.set (b' := back w) (w := a.val) (i := 5) rfl (by simp) (by rw [hback, hw, hv, to_slice_val])
    refine ⟨_, rfl, ⟨_, by simp, e'⟩, h2.next hs ?_⟩
    rw [e', nats_get _ _ hi', keyList_get _ _ hp, ha, keyBlock]
  · rintro it it' ⟨s1, b1⟩ e ⟨-, h2⟩
    simp only [pads.Pads.covers_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h2⟩

theorem Empty.push {v v' : alloc.vec.Vec (alloc.vec.Vec U8)} {n} {c : Usize} (h : Empty v n)
    (e : v'.val = v.val ++ [alloc.vec.Vec.with_capacity U8 c]) : Empty v' (n + 1) := by
  refine ⟨by simp [e, h.1], fun x hx => ?_⟩
  rw [e, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  exacts [h.2 x hx, rfl]

theorem new_inputs (W : Words64) (me : Usize) (these : Slice Usize) (room : Usize) (s : lanes.States) (b : Array U8 136#usize) (g x z)
    (h4 : these.val.length ≤ 4) (hr : room.val < 2 ^ 60) (hm : me.val < 256) (hl : ∀ l ∈ these.val, l.val < 256) (hx : x.length = 64)
    (hb : Between x z 2 b) (hg : Empty g 0) :
    pads.Pads.new_loop1 ⟨0#usize, these.len⟩ me these room s b g ⦃ s' g' => Empty g' these.val.length ∧
      Fed s s' (fun l => x ++ (le 1 (min me.val (nats these.val)[l]!) ++ le 1 (max me.val (nats these.val)[l]!)) ++ z) these.val.length ⦄ := by
  have hw : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  unfold pads.Pads.new_loop1
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize × alloc.vec.Vec (alloc.vec.Vec U8)) => Between x z 2 q.2.1 ∧
    Fed s q.1 (fun l => x ++ (le 1 (min me.val (nats these.val)[l]!) ++ le 1 (max me.val (nats these.val)[l]!)) ++ z) i ∧ Empty q.2.2 i)
    _ _ _ _ (by simp) ⟨hb, Fed.zero _ _, hg⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1, g0⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < these.val.length := by simpa using hi
    have hp := hl _ (List.getElem_mem hi')
    have hg0 : g0.val.length = i.val := h3.1
    simp only [pads.Pads.new_loop1.body, e, bind_tc_ok]
    step as ⟨m, hm'⟩
    step as ⟨j, hj⟩
    step as ⟨o, ho⟩
    step as ⟨u, back, _, hu, hback⟩
    have em : me.val = m.val := by rw [hm']; simp; omega
    have eo : j.val = o.val := by rw [ho, hj]; simp; omega
    split
    · step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨s2, hs⟩
      step as ⟨c1, h1'⟩
      step as ⟨c2, h2'⟩
      step as ⟨c3, h3'⟩
      step as ⟨g1, hg⟩
      have e' := h1.set (b' := back w) (w := [m, o]) hx rfl (by rw [hback, hw, hv]; rfl)
      refine ⟨_, rfl, ⟨_, rfl, e'⟩, h2.next hs ?_, h3.push hg⟩
      have c : m.val ≤ o.val := Nat.le_of_lt ‹m < o›
      rw [e', nats_get _ _ hi', ← hj, em, eo, Nat.min_eq_left c, Nat.max_eq_right c, le_one, le_one]
      rfl
    · step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨s2, hs⟩
      step as ⟨c1, h1'⟩
      step as ⟨c2, h2'⟩
      step as ⟨c3, h3'⟩
      step as ⟨g1, hg⟩
      have e' := h1.set (b' := back w) (w := [o, m]) hx rfl (by rw [hback, hw, hv]; rfl)
      refine ⟨_, rfl, ⟨_, rfl, e'⟩, h2.next hs ?_, h3.push hg⟩
      have c : o.val ≤ m.val := Nat.le_of_not_lt ‹¬ m < o›
      rw [e', nats_get _ _ hi', ← hj, em, eo, Nat.min_eq_right c, Nat.max_eq_left c, le_one, le_one]
      rfl
  · rintro it it' ⟨s1, b1, g0⟩ e ⟨-, h2, h3⟩
    simp only [pads.Pads.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3, by simpa using h2⟩

theorem covers_inputs (W : Words64) (crews : alloc.vec.Vec U32) (these : Slice Usize) (room : Usize) (s : lanes.States)
    (b : Array U8 136#usize) (g x z) (h4 : these.val.length ≤ 4) (hr : room.val < 2 ^ 60) (hl : ∀ l ∈ these.val, l.val < crews.val.length)
    (hx : x.length = 64) (hb : Between x z 4 b) (hg : Empty g 0) :
    pads.Pads.covers_loop1 ⟨0#usize, these.len⟩ crews these room s b g ⦃ s' g' => Empty g' these.val.length ∧
      Fed s s' (fun l => x ++ le 4 (nats crews.val)[(nats these.val)[l]!]! ++ z) these.val.length ⦄ := by
  have hw : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  have h17 := words_val
  unfold pads.Pads.covers_loop1
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize × alloc.vec.Vec (alloc.vec.Vec U8)) => Between x z 4 q.2.1 ∧
    Fed s q.1 (fun l => x ++ le 4 (nats crews.val)[(nats these.val)[l]!]! ++ z) i ∧ Empty q.2.2 i)
    _ _ _ _ (by simp) ⟨hb, Fed.zero _ _, hg⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1, g0⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < these.val.length := by simpa using hi
    have hp := hl _ (List.getElem_mem hi')
    have hg0 : g0.val.length = i.val := h3.1
    simp only [pads.Pads.covers_loop1.body, e, bind_tc_ok]
    step as ⟨u, back, _, hu, hback⟩
    step as ⟨j, hj⟩
    subst hj
    step as ⟨c, hc⟩
    refine spec_bind (Pₘ := fun a => a = core.num.U32.to_le_bytes c) (by simp [Std.lift]) fun a ha => ?_
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨s2, hs⟩
    step as ⟨c1, h1'⟩
    step as ⟨c2, h2'⟩
    step as ⟨g1, hg⟩
    have e' := h1.set (b' := back w) (w := a.val) hx (by simp) (by rw [hback, hw, hv, to_slice_val])
    refine ⟨_, rfl, ⟨_, by simp, e'⟩, h2.next hs ?_, h3.push hg⟩
    rw [e', nats_get _ _ hi', nats_get _ _ hp, ha, u32_to_le, hc]
  · rintro it it' ⟨s1, b1, g0⟩ e ⟨-, h2, h3⟩
    simp only [pads.Pads.covers_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3, by simpa using h2⟩

end Start
open Start

variable (W : Words64)
include W
theorem pads_new_spec (k : keys.Keys) (these : Slice Usize) (r room : Usize) (g : Array U8 64#usize) (hn : these.val.length ≤ 4)
    (hr : room.val < 2 ^ 60) (hm : k.me.val < 256) (hl : ∀ l ∈ these.val, l.val < 256 ∧ l.val < k.pairs.val.length) :
    pads.Pads.new k these r g room ⦃ p =>
      Holds p these.val.length (fun i => padTape k (nats these.val)[i]! "seed-engine/pad" (le 2 r.val ++ bytes g.val)) fun _ => 0 ⦄ := by
  have hs : (text "seed-engine/pad").length < 32 := by decide +kernel
  unfold pads.Pads.new
  step as ⟨s0, h0⟩
  step with prefix_spec _ _ (toStr_short (s := "KMAC") (by decide +kernel)) (toStr_short hs) as ⟨a, ha⟩
  step as ⟨s1, h1⟩
  step as ⟨u, back, _, _, hback⟩
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  step with new_keys k these s1 (back w) hn (fun l h => (hl l h).2)
    ⟨_, List.length_replicate, by rw [hback, hw, hv]; exact key_block⟩ as ⟨k', s2, b2, hk, h2⟩
  subst hk
  step as ⟨s3, h3⟩
  step as ⟨u1, back1, _, _, hb1⟩
  step as ⟨v1, hv1⟩
  step as ⟨w1, hw1⟩
  step as ⟨u2, back2, _, _, hb2⟩
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun a => a = core.num.U16.to_le_bytes c) (by simp [Std.lift]) fun a2 ha2 => ?_
  step as ⟨v2, hv2⟩
  step as ⟨w2, hw2⟩
  step as ⟨u3, back3, _, _, hb3⟩
  step as ⟨v3, hv3⟩
  step as ⟨w3, hw3⟩
  step as ⟨u4, back4, _, _, hb4⟩
  step as ⟨v4, hv4⟩
  step as ⟨w4, hw4⟩
  have e2 : bytes w2.val = le 2 r.val := by
    rw [hw2, hv2, to_slice_val, ha2, u16_to_le, hc, ← le_mod 2 r.val]; simp
  have e4 : bytes w4.val = [0, 1, 0x04, 0x80] := by rw [hw4, hv4]; unfold lanes.INPUT_TAIL; rfl
  have hb : Between (bytes k'.name.val) (le 2 r.val ++ bytes g.val ++ [0, 1, 0x04, 0x80]) 2 (back4 w4) := by
    unfold Between
    rw [hb4, hb3, hb2, hb1]
    simp only [bytes_setSlice, e2, e4, hw3, hv3, hw1, hv1, to_slice_val]
    exact new_block _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) rfl
  step with new_inputs W k'.me these room s3 _ _ _ _ hn hr hm (fun l h => (hl l h).1) (by simp) hb (Empty.zero these.len) as ⟨s4, g4, hg, h4⟩
  refine holds_of hn hg fun l hl' j => ?_
  have hp := (hl _ (List.getElem_mem hl')).2
  rw [h4 l (by omega), if_pos hl', h3 l (by omega), h2 l (by omega), if_pos hl', h1 l (by omega), ha, text_kmac, text_toStr hs, padTape,
    pairTape, prf, kmac_132 _ _ _ (by rw [nats_get _ _ hl', keyList_get _ _ hp]; simp) (by simp), keyed]
  simp only [List.append_assoc]
theorem pads_covers_spec (k : keys.Keys) (label : String) (these : Slice Usize) (r room : Usize) (g : Array U8 64#usize)
    (hn : these.val.length ≤ 4) (hr : room.val < 2 ^ 60) (hs : (text label).length < 32)
    (hl : ∀ b ∈ these.val, b.val < k.covers.val.length ∧ b.val < k.crews.val.length) :
    pads.Pads.covers k (toStr label) these r g room ⦃ p =>
      Holds p these.val.length (fun i => coverTape k (nats these.val)[i]! label r.val (bytes g.val)) fun _ => 0 ⦄ := by
  unfold pads.Pads.covers
  step as ⟨s0, h0⟩
  step with prefix_spec _ _ (toStr_short (s := "KMAC") (by decide +kernel)) (toStr_short hs) as ⟨a, ha⟩
  step as ⟨s1, h1⟩
  step as ⟨u, back, _, _, hback⟩
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  step with covers_keys k these s1 (back w) hn (fun l h => (hl l h).1)
    ⟨_, List.length_replicate, by rw [hback, hw, hv]; exact key_block⟩ as ⟨k', s2, b2, hk, h2⟩
  subst hk
  step as ⟨s3, h3⟩
  step as ⟨u1, back1, _, _, hb1⟩
  step as ⟨v1, hv1⟩
  step as ⟨w1, hw1⟩
  step as ⟨c, hc⟩
  step as ⟨b4, hb2⟩
  step as ⟨u3, back3, _, _, hb3⟩
  step as ⟨v3, hv3⟩
  step as ⟨w3, hw3⟩
  step as ⟨u4, back4, _, _, hb4⟩
  step as ⟨v4, hv4⟩
  step as ⟨w4, hw4⟩
  have e2 : [byte c] = le 1 r.val := by rw [← le_one, hc, ← le_mod 1 r.val]; simp
  have e4 : bytes w4.val = [0, 1, 0x84] := by rw [hw4, hv4]; rfl
  have hb : Between (bytes k'.name.val) (le 1 r.val ++ bytes g.val ++ [0, 1, 0x84]) 4 (back4 w4) := by
    unfold Between
    rw [hb4, hb3, hb2, Array.set_val_eq, hb1, ← e2]
    simp only [bytes_setSlice, bytes_set, e4, hw3, hv3, hw1, hv1, to_slice_val]
    exact covers_block _ _ _ _ _ (by simp) (by simp) (by simp) rfl
  step with covers_inputs W k'.crews these room s3 _ _ _ _ hn hr (fun l h => (hl l h).2) (by simp) hb (Empty.zero these.len) as ⟨s4, g4, hg, h4⟩
  refine holds_of hn hg fun l hl' j => ?_
  have hp := (hl _ (List.getElem_mem hl')).1
  rw [h4 l (by omega), if_pos hl', h3 l (by omega), h2 l (by omega), if_pos hl', h1 l (by omega), ha, text_kmac, text_toStr hs, coverTape,
    prf, kmac_133 _ _ _ (by rw [nats_get _ _ hl', keyList_get _ _ hp]; simp) (by simp), keyed]
  simp only [List.append_assoc]

end Refine.SeedEngine.Proof

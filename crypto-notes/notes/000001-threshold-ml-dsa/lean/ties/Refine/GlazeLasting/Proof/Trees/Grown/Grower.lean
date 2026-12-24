import Refine.GlazeLasting.Proof.Trees.Grown.Marks
import Refine.GlazeLasting.Proof.Trees.Grow
/-! # All leaves, and the messages of a grower -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64 strs)

theorem ix_perm {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) (l) : ((List.range (2 ^ l)).map (ix bit l)).Perm (List.range (2 ^ l)) :=
  (List.subperm_of_subset ((List.nodup_range).map_on fun p hp q hq h => ix_inj hb (List.mem_range.1 hp) (List.mem_range.1 hq) h)
    fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (ix_lt hb l p)).perm_of_length_le (by simp)
theorem LevelAt.held {lv sz c l I X} (h : LevelAt lv sz c l I X) {p} (hp : p < 2 ^ l) : held lv p = X p := by
  rw [← (h.holds p hp).2, ← h.size]; rfl
theorem xor_at (a b : List U8) (i) (h) (ha : i < a.length) (hb : i < b.length) : (xor (bytes a) (bytes b))[i]'h = byte (a[i] ^^^ b[i]) := by
  simp only [xor, bytes, List.getElem_zipWith, List.getElem_map]
  exact Fin.ext ((byte_xor _ _).trans (UScalar.val_xor ..).symm)
theorem room_ok {b : ℕ} : 2 ^ b ≤ max 16 (2 ^ b) := le_max_right ..

variable [S : Sponges.Laws] (w : Words64) {n : trees.Names} {N : Names} (hn : IsNames n N)
include w hn
theorem leaves_spec (b c : Usize) (root : Std.Array U8 32#usize) (hb : b.val ≤ 11) (hc : c.val < 31) : trees.leaves n b c root ⦃ r =>
    bytes r.val = grown.leaves N b.val c.val (bytes root.val) ∧ r.val.length = 32 * 2 ^ b.val ⦄ := by
  unfold trees.leaves
  step with new_spec w b hb as ⟨lv, h⟩
  step as ⟨s⟩
  simp only [lift, bind_tc_ok]
  step with of_root_spec w b c h room_ok s hn (by omega) root.to_slice (by simp) as ⟨l1, _, h1⟩
  have e := h1.level
  refine spec_mono (level_bytes_spec w l1 (by rw [h1.len, h1.size]) (by omega) (by rw [e, h1.size]; exact room_ok)) fun r ⟨r1, r2⟩ => ⟨?_, e ▸ r2⟩
  rw [r1, e]
  exact List.flatMap_congr fun y hy => by rw [h1.held (rev_lt ..), to_slice_val]; exact congrArg _ (rev_rev (List.mem_range.1 hy))

theorem turned_spec (b c : Usize) (h : trees.Punctured) (hb : b.val ≤ 11) (hc : c.val < 31) (h1 : c.val < h.digits.val.length)
    (h2 : ∀ x ∈ h.digits.val, x.val < 2 ^ b.val) (h3 : h.paths.val.length = 32 * b.val * h.digits.val.length) : trees.turned_leaves n b c h ⦃ r =>
      bytes r.val = grown.turned N b.val c.val (nats h.digits.val) (bytes h.paths.val) ∧ r.val.length = 32 * 2 ^ b.val ⦄ := by
  unfold trees.turned_leaves
  step with new_spec w b hb as ⟨lv, hl⟩
  step as ⟨s⟩
  have hd : h.digits.val[c.val]!.val < 2 ^ b.val := by rw [getElem!_pos h.digits.val c.val h1]; exact h2 _ (List.getElem_mem _)
  step with of_path_spec w b c hl room_ok s hn (by omega) h h1 hd (by rw [h3]; nlinarith) as ⟨l1, _, g⟩
  have e := g.level
  refine spec_mono (level_bytes_spec w l1 (by rw [g.len, g.size]) (by omega) (by rw [e, g.size]; exact room_ok)) fun r ⟨r1, r2⟩ => ⟨?_, e ▸ r2⟩
  have d : (nats h.digits.val)[c.val]! = h.digits.val[c.val]!.val := by
    rw [getElem!_pos h.digits.val c.val h1, getElem!_pos (nats h.digits.val) c.val (by simpa using h1)]; simp [nats]
  rw [r1, e]
  refine List.flatMap_congr fun y hy => ?_
  rw [g.held (rev_lt ..), ix_rev (bitOf_le _ _) (rev_lt ..), rev_rev (List.mem_range.1 hy), ix_zero hd le_rfl, d]; simp

omit S w hn in
theorem xor_loop (out : zeroize.Zeroizing (alloc.vec.Vec U8)) (a b : zeroize.Zeroizing (Std.Array U8 32#usize)) (h : out.val.val.length + 32 ≤ Usize.max) :
    trees.grow_loop0_loop0_loop0_loop0 ⟨0#usize, 32#usize⟩ out a b ⦃ r => bytes r.val.val = bytes out.val.val ++ xor (bytes a.val.val) (bytes b.val.val) ⦄ := by
  unfold trees.grow_loop0_loop0_loop0_loop0
  have lx : (xor (bytes a.val.val) (bytes b.val.val)).length = 32 := by simp [xor_length]
  refine index_loop _ (fun j (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes o.val.val = bytes out.val.val ++ (xor (bytes a.val.val) (bytes b.val.val)).take j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e g
    have hi : i.val < 32 := hi
    have lo := congrArg List.length g
    simp only [bytes_length, List.length_append, List.length_take, lx] at lo
    simp only [trees.grow_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, g, List.take_succ_eq_append_getElem (by omega), xor_at _ _ _ _ (by simp; omega) (by simp; omega), List.append_assoc, hx, hy]; rfl
  · intro it it' o e g
    simp only [trees.grow_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lx])] at g⟩

/-- The padded sum of one side of level l + 1. -/
def sideSum (N : Names) (b c : ℕ) (root : Bytes) (strings : List (List Bytes)) (l side : ℕ) : Bytes :=
  xor (xorAll 32 ((List.range (2 ^ l)).map fun i => node N c root (l + 1) (2 * i + side))) (pad N c (l + 1) side (strings[b * c + l]!)[side]!)
omit S w hn in
theorem sideSum_length (N b c root strings l side) : (sideSum N b c root strings l side).length = 32 := by
  rw [sideSum, xor_length, xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp [node, child, read_length]]; simp [pad, read_length]

theorem sides_loop (b t l : Usize) (s : Slice (Std.Array (Std.Array U8 32#usize) 2#usize)) {lv sz root} (hb : b.val ≤ 11) (ht : t.val < 31) (hl : l.val < b.val)
    (hs : b.val * t.val + b.val ≤ s.val.length) (h : LevelAt lv sz t.val (l.val + 1) (rev (l.val + 1)) fun p => node N t.val root (l.val + 1) (rev (l.val + 1) p))
    (hz : 2 ^ (l.val + 1) ≤ sz) (out : zeroize.Zeroizing (alloc.vec.Vec U8)) (ho : out.val.val.length ≤ 2 ^ 20) :
    trees.grow_loop0_loop0_loop0 ⟨0#usize, 2#usize⟩ n b s lv out t l ⦃ r =>
      bytes r.val.val = bytes out.val.val ++ (List.range 2).flatMap (sideSum N b.val t.val root (s.val.map (strs ·.val)) l.val) ⦄ := by
  unfold trees.grow_loop0_loop0_loop0
  obtain ⟨w1, w2, w3⟩ := big64 w
  refine index_loop _ (fun j (o : zeroize.Zeroizing (alloc.vec.Vec U8)) =>
    bytes o.val.val = bytes out.val.val ++ (List.range j).flatMap (sideSum N b.val t.val root (s.val.map (strs ·.val)) l.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' o hk e g
    have hk : k.val < 2 := hk
    have lo := congrArg List.length g
    simp only [bytes_length, List.length_append, List.length_flatMap, sideSum_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at lo
    have bt : b.val * t.val ≤ 11 * 31 := Nat.mul_le_mul hb ht.le
    simp only [trees.grow_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with shl_spec w k l (by omega) (by omega) as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step with shl_spec w i1 l (by omega) (by omega) as ⟨i2, e2⟩
    rw [e1, Nat.succ_mul] at e2
    have kl : k.val * 2 ^ l.val ≤ 2 ^ l.val := by nlinarith [Nat.one_le_two_pow (n := l.val)]
    rw [pow_succ] at hz
    step with sum_spec lv (by rw [h.len, h.size]) i i2 (by omega) (by rw [h.size]; omega) as ⟨u, hu⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    refine spec_bind (pad_spec w hn t i3 (by omega) (by omega) _ (by rw [usize_cast_u64]; exact hk) a1) fun v hv => ?_
    step with xor_loop o u v (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', g, List.range_succ, List.flatMap_append, List.append_assoc, hu, hv, usize_cast_u64, e3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sideSum]
    refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg₂ xor ?_ (congrArg _ ?_)))
    · refine Eq.trans ?_ (xorAll_perm ((ix_perm (bit := fun _ => 0) (fun _ => Nat.zero_le 1) l.val).map _))
      rw [show i2.val - i.val = 2 ^ l.val by omega, List.range'_eq_map_range, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      simp only [Function.comp]
      rw [h.held (by rw [pow_succ]; omega), e0]
      congr 1
      rcases (show k.val = 0 ∨ k.val = 1 by omega) with x | x <;> rw [x]
      · rw [zero_mul, zero_add]; exact ix_low hp
      · rw [one_mul, add_comm (2 ^ _)]; exact ix_high _ _
    · rw [getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, getElem!_pos _ _ (by simp [strs]; omega), ha1, ha]
      simp [strs, e6, e5]
  · intro it it' o e g
    simp only [trees.grow_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

omit S w hn in
theorem grown_level {lv sz c l root} (h : LevelAt lv sz c (l + 1) (fun p => if p < 2 ^ l then 2 * rev l p + (0#u64).val else 2 * rev l (p - 2 ^ l) + (1 - (0#u64).val))
      fun p => if p < 2 ^ l then child N c l (2 * rev l p + (0#u64).val) (node N c root l (rev l p))
        else child N c l (2 * rev l (p - 2 ^ l) + (1 - (0#u64).val)) (node N c root l (rev l (p - 2 ^ l)))) :
    LevelAt lv sz c (l + 1) (rev (l + 1)) fun p => node N c root (l + 1) (rev (l + 1) p) :=
  h.congr fun p _ => by
    simp only [ix, node, show (0#u64).val = 0 from rfl]
    split
    · exact ⟨trivial, by rw [show (2 * ix (fun _ => 0) l p + 0) / 2 = ix (fun _ => 0) l p by omega]⟩
    · exact ⟨trivial, by rw [show (2 * ix (fun _ => 0) l (p - 2 ^ l) + (1 - 0)) / 2 = ix (fun _ => 0) l (p - 2 ^ l) by omega]⟩

omit S w hn in
theorem words_out (out : zeroize.Zeroizing (alloc.vec.Vec U8)) (a : Std.Array U64 8#usize) (h : out.val.val.length + 64 ≤ Usize.max) :
    trees.grow_loop0_loop1 ⟨0#usize, 8#usize⟩ out a ⦃ r => bytes r.val.val = bytes out.val.val ++ ws 8 fun w => a.val[w]!.val ⦄ := by
  unfold trees.grow_loop0_loop1
  refine index_loop _ (fun j (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes o.val.val = bytes out.val.val ++ ws j fun w => a.val[w]!.val)
    _ _ _ _ (by simp) (by simp [ws]) ?_ ?_
  · intro i it it' o hi e g
    have hi : i.val < 8 := hi
    have lo := congrArg List.length g
    simp only [bytes_length, List.length_append, ws_length] at lo
    simp only [trees.grow_loop0_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨x, hx⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, g, ws_succ, le8, List.append_assoc, hx, getElem!_pos]
  · intro it it' o e g
    simp only [trees.grow_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

omit S w hn in
theorem message_length (N b c root strings) : (message N b c root strings).length = 64 * b + 128 := by
  have : ∀ l, ((List.range 2).flatMap (sideSum N b c root strings l)).length = 64 := fun l => by simp [List.range_succ, sideSum_length]
  show (((List.range b).flatMap fun l => (List.range 2).flatMap (sideSum N b c root strings l)) ++ _ ++ _).length = _
  rw [List.length_append, List.length_append, xorAll_length fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp [mark, read_length]]
  simp only [List.length_flatMap (l := List.range b), this, treeCheck, read_length]; simp; ring

theorem size_spec (b : Usize) (hb : b.val ≤ 11) : trees.message_bytes b ⦃ r => r.val = 64 * b.val + 128 ⦄ := by
  unfold trees.message_bytes
  have := usize_big
  step*

theorem grow_holds (b : Usize) (roots : Slice (Std.Array U8 32#usize)) (s : Slice (Std.Array (Std.Array U8 32#usize) 2#usize)) (h2 : 2 ≤ b.val) (hb : b.val ≤ 11)
    (hr : roots.length ≤ 31) (hs : b.val * roots.length ≤ s.length) : trees.grow n b roots s ⦃ r =>
      bytes r.val.val = grown.grow N b.val (strs roots.val) (s.val.map (strs ·.val)) ∧ r.val.val.length = roots.length * (64 * b.val + 128) ⦄ := by
  unfold trees.grow
  obtain ⟨w1, w2, w3⟩ := big64 w
  simp only [Slice.length] at hr hs ⊢
  step with new_spec w b hb as ⟨lv, hl⟩
  step as ⟨f⟩
  step with size_spec w hn b hb as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  · have : roots.val.length * i1.val ≤ 31 * 832 := Nat.mul_le_mul hr (by omega)
    simp; omega
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold trees.grow_loop0
  have pw : 2 ^ b.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hb
  generalize hM : (fun c => message N b.val c (bytes roots.val[c]!.val) (s.val.map (strs ·.val))) = M
  have lM (j) : ((List.range j).flatMap M).length = j * (64 * b.val + 128) := by subst hM; simp [List.length_flatMap, message_length]
  refine index_loop _ (fun j (q : trees.Level × lanes.Sponges 4#usize × zeroize.Zeroizing (alloc.vec.Vec U8)) => Room q.1 (max 16 (2 ^ b.val)) ∧
    bytes q.2.2.val.val = (List.range j).flatMap M) _ _ _ _ (by simp) ⟨hl, rfl⟩ ?_ ?_
  · rintro t it it' ⟨v, g, o⟩ ht e ⟨g1, g2⟩
    have ht : t.val < roots.val.length := by simpa using ht
    have lo : o.val.val.length ≤ 31 * 832 := by
      have := congrArg List.length g2; rw [bytes_length, lM] at this
      exact this ▸ Nat.mul_le_mul (by omega) (by omega)
    have bs : b.val * t.val + b.val ≤ s.val.length := by nlinarith
    dsimp only at g1 g2
    simp only [trees.grow_loop0.body, e, bind_tc_ok, lift, sec_deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    rw [← getElem!_pos roots.val t.val ht] at ha
    step with restart_spec g1 t a.to_slice (by simp) as ⟨v1, h1⟩
    rw [List.take_of_length_le (by simp), to_slice_val] at h1
    refine spec_bind (Pₘ := fun (q : trees.Level × lanes.Sponges 4#usize × zeroize.Zeroizing (alloc.vec.Vec U8)) =>
      LevelAt q.1 (max 16 (2 ^ b.val)) t.val b.val (rev b.val) (fun p => node N t.val (bytes a.val) b.val (rev b.val p)) ∧ bytes q.2.2.val.val = bytes o.val.val ++
        (List.range b.val).flatMap fun l => (List.range 2).flatMap (sideSum N b.val t.val (bytes a.val) (s.val.map (strs ·.val)) l)) ?_ ?_
    · unfold trees.grow_loop0_loop0
      refine index_loop _ (fun l (q : trees.Level × lanes.Sponges 4#usize × zeroize.Zeroizing (alloc.vec.Vec U8)) =>
        LevelAt q.1 (max 16 (2 ^ b.val)) t.val l (rev l) (fun p => node N t.val (bytes a.val) l (rev l p)) ∧ bytes q.2.2.val.val = bytes o.val.val ++
          (List.range l).flatMap fun l => (List.range 2).flatMap (sideSum N b.val t.val (bytes a.val) (s.val.map (strs ·.val)) l)) _ _ _ _ (by simp)
        ⟨h1, by simp⟩ ?_ ?_
      · rintro l it it' ⟨u, g', o'⟩ hl e ⟨k1, k2⟩
        dsimp only at k1 k2
        obtain ⟨z1, z2⟩ := ix_small (fun _ => Nat.zero_le 1) hl room_ok k1.high
        have lo' := congrArg List.length k2
        simp only [bytes_length, List.length_append, List.length_flatMap, sideSum_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at lo'
        simp only [trees.grow_loop0_loop0.body, e, bind_tc_ok]
        step with grow_spec' w k1 g' hn 0#u64 (by simp) (by omega) z1 z2 as ⟨u1, g1', k3⟩
        step with sides_loop w hn b t l s hb (by omega) hl bs (grown_level k3) z1 o' (by omega) as ⟨o2, k4⟩
        exact ⟨_, rfl, grown_level k3, by rw [k4, k2, List.range_succ (n := l.val), List.flatMap_append, List.append_assoc]; simp⟩
      · rintro it it' ⟨u, g', o'⟩ e k
        simp only [trees.grow_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, k⟩
    · rintro ⟨u, g', o1⟩ ⟨k1, k2⟩
      dsimp only at k1 k2
      have lo' := congrArg List.length k2
      simp only [bytes_length, List.length_append, List.length_flatMap, sideSum_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at lo'
      step with marks_spec w k1 g' hn (by omega) h2 hb room_ok (fun p _ => by have := rev_lt b.val p; omega) as ⟨m, g2', m1, m2⟩
      have em : (List.range (2 ^ b.val)).map (eight m.val) = (List.range (2 ^ b.val)).map fun x => mark N b.val t.val x (node N t.val (bytes a.val) b.val x) :=
        List.map_congr_left fun y hy => by have := m2 _ (rev_lt b.val y); rwa [rev_rev (List.mem_range.1 hy)] at this
      refine spec_bind (folded_spec (alloc.vec.Vec.deref m) (2 ^ b.val) (by simpa using m1) 0#usize (by simp)) fun all h3 => ?_
      step with words_out o1 all (by omega) as ⟨o2, k3⟩
      refine spec_bind (check_holds w hn b t (by omega) (by omega) (alloc.vec.Vec.deref m)) fun c h4 => ?_
      have l2 := congrArg List.length k3
      simp only [bytes_length, List.length_append, ws_length] at l2
      step as ⟨o3, k4⟩
      refine ⟨_, rfl, k1.toRoom, ?_⟩
      rw [Slice.length, deref_val, m1, Nat.mul_div_cancel_left _ (by norm_num), em] at h4
      rw [deref_val, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range', em] at h3
      rw [k4, bytes_append, to_slice_val, h4, k3, h3, k2, g2, List.range_succ (n := t.val), List.flatMap_append, List.append_assoc, List.append_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hM, ← ha, message, List.append_assoc]; rfl
  · rintro it it' ⟨v, g, o⟩ e ⟨-, g2⟩
    simp only [trees.grow_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g2.trans ?_, by have := congrArg List.length g2; rwa [bytes_length, lM, Slice.len_val] at this⟩
    subst hM
    simp only [grown, List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp [strs])
    intro c c1 c2
    have c3 : c < roots.val.length := by simpa using c1
    simp [strs, c3]
end Refine.GlazeLasting.Trees

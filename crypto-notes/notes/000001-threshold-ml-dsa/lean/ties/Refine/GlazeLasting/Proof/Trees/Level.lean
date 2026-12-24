import Refine.GlazeLasting.Proof.Trees.Add
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.MoulinCore.Proof.Secret
/-! # A level in memory -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Finset
open Common (Bytes)

section
variable {α : Type} [Inhabited α]
theorem vec_at (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h); rw [e, hx, getElem!_pos]
theorem vec_mut (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, b⟩, e, hx, hb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h); rw [e, hx, hb, getElem!_pos]
theorem vec_atu (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val]! := by
  rw [← alloc.vec.Vec.index_slice_index, vec_at _ _ h]
theorem vec_mutu (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val]!, v.set i) := by
  rw [← alloc.vec.Vec.index_mut_slice_index, vec_mut _ _ h]
end
theorem sec_deref {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sec_mut {T : Type} (W : moulin_core.secret.Wipe T) (x : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem sec_new {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem big : 2 ^ 32 - 1 ≤ Usize.max := usize_big
theorem slot_inj {n a b i j : ℕ} (hi : i < n) (hj : j < n) : a * n + i = b * n + j ↔ a = b ∧ i = j := by
  refine ⟨fun h => ?_, fun ⟨e, f⟩ => by rw [e, f]⟩
  have : a = b := by
    have := congrArg (· / n) h
    simpa [Nat.add_comm, Nat.add_mul_div_right _ _ (show 0 < n by omega), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] using this
  subst this; omega
theorem slot_lt {n a m i : ℕ} (ha : a < m) (hi : i ≤ n) : a * n + i ≤ m * n := by nlinarith

/-- Word w at place p. Row 4 holds the indices. -/
def wd (v : List U64) (sz w p : ℕ) : ℕ := v[w * sz + p]!.val
def nodeAt (v : List U64) (sz p : ℕ) : Bytes := (List.range 4).flatMap fun w => le 8 (wd v sz w p)
theorem nodeAt_congr {u v sz p q} (h : ∀ w < 4, wd u sz w p = wd v sz w q) : nodeAt u sz p = nodeAt v sz q :=
  List.flatMap_congr fun w hw => by rw [h w (List.mem_range.1 hw)]
structure Room (lv : trees.Level) (sz : ℕ) : Prop where
  (size : lv.size.val = sz) (len : lv.words.val.length = 5 * sz) (low : 16 ≤ sz) (high : sz ≤ 2 ^ 11)
/-- Level l of tree c, with the index I p and the node X p at place p. -/
structure LevelAt (lv : trees.Level) (sz c l : ℕ) (I : ℕ → ℕ) (X : ℕ → Bytes) : Prop extends Room lv sz where
  (tree : lv.tree.val = c) (level : lv.level.val = l) (holds : ∀ p < 2 ^ l, wd lv.words.val sz 4 p = I p ∧ nodeAt lv.words.val sz p = X p)
theorem LevelAt.congr {lv sz c l I X I' X'} (h : LevelAt lv sz c l I X) (e : ∀ p < 2 ^ l, I p = I' p ∧ X p = X' p) : LevelAt lv sz c l I' X' :=
  { h with holds := fun p hp => ⟨(h.holds p hp).1.trans (e p hp).1, (h.holds p hp).2.trans (e p hp).2⟩ }

theorem one_shl (h64 : Glaze.Words64) (l : Usize) (hl : l.val ≤ 11) : 1#usize <<< l ⦃ (r : Usize) => r.val = 2 ^ l.val ⦄ := by
  have e : System.Platform.numBits = 64 := h64
  refine spec_mono (Usize.ShiftLeft_spec 1#usize l (by omega)) fun r h => ?_
  have : 2 ^ l.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hl
  rw [h.1, Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq, e]; omega
theorem new_spec (h64 : Glaze.Words64) (b : Usize) (hb : b.val ≤ 11) : trees.Level.new b ⦃ lv => Room lv (max 16 (2 ^ b.val)) ⦄ := by
  unfold trees.Level.new
  have p : 2 ^ b.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hb
  have := big
  obtain ⟨i, e, hi⟩ := spec_imp_exists (one_shl h64 b hb)
  have r : trees.ROOM.val = 16 := by simp [trees.ROOM]
  rw [e, bind_tc_ok]
  refine spec_bind (Pₘ := fun (s : Usize) => s.val = max 16 (2 ^ b.val)) ?_ fun s hs => ?_
  · split
    · next c => have : i.val < trees.ROOM.val := c; exact (spec_ok _).2 (by omega)
    · next c => have : ¬ i.val < trees.ROOM.val := c; exact (spec_ok _).2 (by omega)
  have : s.val ≤ 2 ^ 11 := by omega
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 _ n rfl as ⟨v, _, hv⟩
  rw [sec_new, bind_tc_ok]
  exact (spec_ok _).2 ⟨hs, by rw [← hs, ← hn]; exact hv, by omega, by omega⟩

variable {lv : trees.Level} {sz : ℕ}
theorem lanes_spec (h : Room lv sz) (w p : Usize) (hw : w.val < 5) (hp : p.val + 4 ≤ sz) :
    trees.Level.lanes 4#usize lv w p ⦃ a => ∀ l < 4, a.val[l]!.val = wd lv.words.val sz w.val (p.val + l) ⦄ := by
  unfold trees.Level.lanes
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b := slot_lt (n := sz) hw hp
  have := big
  simp only [Array.to_slice_mut, lift, bind_tc_ok, uncurry_apply_pair, sec_deref]
  step as ⟨i, hi⟩
  rw [h1] at hi
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [h1] at e2
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = i3.val + 4 := e4
  step with alloc.vec.Vec.index_Range_spec lv.words ⟨i1, i4⟩ (by scalar_tac) (by show i4.val ≤ lv.words.val.length; omega) as ⟨s, s1, s2⟩
  have s2 : s.val.length = 4 := by have : s.val.length = i4.val - i1.val := s2; omega
  step as ⟨s', e⟩
  intro l hl
  rw [e, Array.from_slice, dif_pos (show s.val.length = (4#usize).val from s2), Array.from_val, s1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, wd, e1, hi, Nat.add_assoc]

theorem head_spec (t l : Usize) (i : U64) : trees.head t l i ⦃ r => t.val < 256 → l.val < 256 → i.val < 2 ^ 48 → r.val = title t.val l.val i.val ⦄ := by
  unfold trees.head
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha, _⟩
  step as ⟨b, hb, _⟩
  intro h1 h2 h3
  have s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  simp only [Nat.shiftLeft_eq, s64, usize_cast_u64] at ha hb
  have x : (UScalar.cast .U64 t ||| a).val = t.val + l.val * 2 ^ 8 := by
    rw [or_high (k := 8) (v := l.val) (by rw [usize_cast_u64]; omega) (by omega), usize_cast_u64]
  rw [or_high (k := 16) (v := i.val) (by omega) (by omega), x, title]; ring

variable [Sponges.Laws]
theorem start_spec (h : Room lv sz) (four : lanes.Sponges 4#usize) {x pre} (hx : IsPrefix x pre) (p : Usize) (hp : p.val + 4 ≤ sz)
    (ht : lv.tree.val < 256) (hl : lv.level.val < 256) : trees.Level.start lv four x p ⦃ r => ∀ l < 4,
      r.1.val[l]!.val = wd lv.words.val sz 4 (p.val + l) ∧ (wd lv.words.val sz 4 (p.val + l) < 2 ^ 48 →
        AtBlock r.2 l (turbo pre (title lv.tree.val lv.level.val (wd lv.words.val sz 4 (p.val + l))) (nodeAt lv.words.val sz (p.val + l))) 0) ⦄ := by
  unfold trees.Level.start
  step with lanes_spec h 4#usize p (by decide) hp as ⟨ind, hi⟩
  refine spec_bind (Pₘ := fun (r : trees.Level × W4) => r.1 = lv ∧ ∀ l < 4, ind.val[l]!.val < 2 ^ 48 →
    r.2.val[l]!.val = title lv.tree.val lv.level.val ind.val[l]!.val) ?_ ?_
  · unfold trees.Level.start_loop
    refine index_loop _ (fun j (r : W4) => ∀ l < j, ind.val[l]!.val < 2 ^ 48 → r.val[l]!.val = title lv.tree.val lv.level.val ind.val[l]!.val)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro l it it' r hl' e hr
      have hl' : l.val < 4 := hl'
      simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.Level.start_loop.body, e, uncurry_apply_pair, bind_tc_ok, arr_at, arr_up]
      step with head_spec as ⟨y, hy⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hl')]
      split
      · subst k; exact hy ht hl
      · exact hr k (by omega)
    · intro it it' r e hr
      simp only [trees.Level.start_loop.body, e, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
  rintro ⟨_, heads⟩ ⟨rfl, hh⟩
  simp only [uncurry_apply_pair]
  step with lanes_spec h 0#usize p (by decide) hp as ⟨a0, h0⟩
  step with lanes_spec h 1#usize p (by decide) hp as ⟨a1, h1⟩
  step with lanes_spec h 2#usize p (by decide) hp as ⟨a2, h2⟩
  step with lanes_spec h 3#usize p (by decide) hp as ⟨a3, h3⟩
  step with Sponges.Laws.start four heads _ hx as ⟨r, hr⟩
  refine fun l hl => ⟨hi l hl, fun s => ?_⟩
  have := hr l hl
  rw [hh l hl (by rw [hi l hl]; exact s), hi l hl] at this
  convert this using 2
  refine List.flatMap_congr fun w hw => ?_
  have := List.mem_range.1 hw
  congr 1
  interval_cases w
  exacts [(h0 l hl).symm, (h1 l hl).symm, (h2 l hl).symm, (h3 l hl).symm]

theorem put_spec (h : Room lv sz) (p : Usize) (hp : p.val < sz) (node : Slice U8) (hn : 32 ≤ node.val.length) :
    trees.Level.put lv p node ⦃ r => Room r sz ∧ r.tree = lv.tree ∧ r.level = lv.level ∧ nodeAt r.words.val sz p.val = (bytes node.val).take 32 ∧
      (∀ q < sz, q ≠ p.val → nodeAt r.words.val sz q = nodeAt lv.words.val sz q) ∧ ∀ q < sz, wd r.words.val sz 4 q = wd lv.words.val sz 4 q ⦄ := by
  unfold trees.Level.put trees.Level.put_loop
  refine index_loop _ (fun j (r : trees.Level) => Room r sz ∧ r.tree = lv.tree ∧ r.level = lv.level ∧ ∀ w, ∀ q < sz,
    wd r.words.val sz w q = if w < j ∧ q = p.val then number (((bytes node.val).drop (8 * w)).take 8) else wd lv.words.val sz w q)
    _ _ _ _ (by simp) ⟨h, rfl, rfl, by simp⟩ ?_ ?_
  · rintro w it it' r hw e ⟨⟨r1, r2, r3, r4⟩, t1, t2, hr⟩
    have hw : w.val < 4 := hw
    have b := slot_lt (n := sz) (m := 5) (i := p.val + 1) (show w.val < 5 by omega) hp
    have := big
    simp only [trees.Level.put_loop.body, e, uncurry_apply_pair, bind_tc_ok, sec_mut]
    step as ⟨y, hy⟩
    step as ⟨i, hi⟩
    rw [r1] at hi
    step as ⟨i2, h2⟩
    rw [vec_mutu _ _ (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨r1, by simpa using r2, r3, r4⟩, t1, t2, fun w' q hq => ?_⟩
    have := hr w' q hq
    unfold wd at this ⊢
    simp only [alloc.vec.Vec.set_val_eq]
    rw [get_set _ _ _ _ (by omega), h2, hi]
    simp only [slot_inj hq hp]
    by_cases c : w' = w.val ∧ q = p.val
    · rw [if_pos c, if_pos ⟨by omega, c.2⟩, hy, c.1]
    · rw [if_neg c, this]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨r1, t1, t2, hr⟩
    simp only [trees.Level.put_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, t1, t2, ?_, fun q hq n => nodeAt_congr fun w _ => by rw [hr w q hq, if_neg (by omega)],
      fun q hq => by rw [hr 4 q hq, if_neg (by simp)]⟩
    rw [← bytes_four _ (by simpa using hn)]
    exact List.flatMap_congr fun w hw => by rw [hr w _ hp, if_pos ⟨List.mem_range.1 hw, rfl⟩]

theorem restart_spec (h : Room lv sz) (c : Usize) (node : Slice U8) (hn : 32 ≤ node.val.length) :
    trees.Level.restart lv c node ⦃ r => LevelAt r sz c.val 0 (fun _ => 0) fun _ => (bytes node.val).take 32 ⦄ := by
  unfold trees.Level.restart
  have lo := h.low; have hi := h.high; have := big
  step with put_spec (lv := { lv with tree := c, level := 0#usize }) (sz := sz) ⟨h.1, h.2, h.3, h.4⟩ 0#usize (by show 0 < sz; omega) node hn
    as ⟨r, rr, t1, t2, n1, _, _⟩
  obtain ⟨r1, r2, r3, r4⟩ := rr
  simp only [sec_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, e⟩
  rw [vec_mutu _ _ (by omega), bind_tc_ok, uncurry_apply_pair]
  refine (spec_ok _).2 ⟨⟨r1, by simpa using r2, r3, r4⟩, by rw [t1], by rw [t2]; rfl, fun p hp => ?_⟩
  obtain rfl : p = 0 := by omega
  have key (w) : wd (r.words.val.set i.val 0#u64) sz w 0 = if w = 4 then 0 else wd r.words.val sz w 0 := by
    unfold wd
    rw [get_set _ _ _ _ (by omega), e, r1, show 4 * sz = 4 * sz + 0 from rfl]
    simp only [slot_inj (show 0 < sz by omega) (show 0 < sz by omega), and_true]
    split <;> rfl
  simp only [alloc.vec.Vec.set_val_eq]
  exact ⟨by rw [key, if_pos rfl], (nodeAt_congr fun w hw => by rw [key, if_neg (by omega)]).trans n1⟩
end Refine.GlazeLasting.Trees

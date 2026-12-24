import Refine.Frazil.Proof.Second.Store
/-! # A move from its stored form -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
variable [X : Ext]

omit X in
theorem le4_inj {a b : U32} (h : le 4 a.val = le 4 b.val) : a = b := by
  have := congrArg number h
  rw [number_le, number_le, Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at this
  exact UScalar.eq_of_val_eq this
omit X in
/-- Vectors of the right lengths and widths are fixed by their bytes. -/
theorem lists_inj {l l' : List (alloc.vec.Vec U32)} {g g' : List U64} (n : l.length = l'.length)
    (a : ∀ x ∈ l, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) (a' : ∀ x ∈ l', x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23)
    (k : g.length = g'.length) (c : ∀ y ∈ g, y.val < 2 ^ 49) (c' : ∀ y ∈ g', y.val < 2 ^ 49)
    (e : (l.flatMap fun v => pack 23 (nats v.val)) ++ pack 49 (nats g) = (l'.flatMap fun v => pack 23 (nats v.val)) ++ pack 49 (nats g')) :
    l = l' ∧ g = g' := by
  obtain ⟨e1, e3⟩ := List.append_inj' e (by rw [pack_length, pack_length, nats_length, nats_length, k])
  have L {x : alloc.vec.Vec U32} (h : x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) : (pack 23 (nats x.val)).length = 3680 := by
    rw [pack_length, nats_length, h.1]
  exact ⟨flat_inj (fun _ => L) (fun x y hx hy e =>
    alloc.vec.Vec.ext _ _ (nats_inj (pack_inj (nats_lt hx.2) (nats_lt hy.2) (by simp [hx.1, hy.1]) e))) a a' n e1,
    nats_inj (pack_inj (nats_lt c) (nats_lt c') (by simp [k]) e3)⟩
omit X in
theorem narrow {sh m} (f : FitMove sh m) : (∀ x ∈ m.lanes.val, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) ∧ ∀ y ∈ m.gamma.val, y.val < 2 ^ 49 :=
  ⟨fun x hx => ⟨(f.lanes.2 x hx).1, fun y hy => ((f.lanes.2 x hx).2 y hy).trans (by decide)⟩, fun y hy => (f.gamma.2 y hy).trans P_lt⟩
omit X in
theorem spread (m : Moved) : storedMove m = le 4 m.names.signers.val ++ bytes m.names.setup.val ++ bytes m.names.last.val ++ bytes m.digest.val ++ vectors m := rfl
omit X in
theorem move_inj {sh} {m m' : Moved} (f : FitMove sh m) (f' : FitMove sh m') (e : storedMove m = storedMove m') : m = m' := by
  rw [spread, spread] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := five e (by simp [le]) (by simp) (by simp) (by simp)
  have s := le4_inj e1
  obtain ⟨a, b⟩ := lists_inj (by rw [f.lanes.1, f'.lanes.1, s]) (narrow f).1 (narrow f').1 (by rw [f.gamma.1, f'.gamma.1, s]) (narrow f).2 (narrow f').2 e5
  have := Std.Array.ext _ _ (bytes_injective e2)
  have := Std.Array.ext _ _ (bytes_injective e3)
  have := Std.Array.ext _ _ (bytes_injective e4)
  have := alloc.vec.Vec.ext _ _ a
  have := alloc.vec.Vec.ext _ _ b
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := m
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := m'
  simp_all
omit X in
theorem stored_length {sh m} (h : ShareOn Tabled sh) (f : FitMove sh m) :
    (storedMove m).length = 196 + 3680 * m.lanes.val.length + 49 * m.gamma.val.length / 8 := by
  simp [storedMove, names_length, vectors_length (short h f)]; omega
omit X in
theorem cut5' (b : Slice U8) : bytes b.val = part b 0 4 ++ part b 4 64 ++ part b 68 64 ++ part b 132 64 ++ (bytes b.val).drop 196 := by
  rw [← part_add, ← part_add b 0 68 64, ← part_add b 0 132 64, part, List.drop_zero, List.take_append_drop]
theorem lanes_loop' (W : Words64) (n : Usize) (b : Slice U8) (a : Usize) (z : alloc.vec.Vec (alloc.vec.Vec U32)) (hz : z.val = []) (hn : n.val ≤ 11)
    (ha : a.val + n.val * 3680 ≤ b.val.length) :
    Moved.decode_loop ⟨0#usize, n⟩ b a 0#u64 z ⦃ a' o v => a'.val = a.val + n.val * 3680 ∧ v.val.length = n.val ∧
      (∀ x ∈ v.val, x.val.length = 1280 ∧ ∀ y ∈ x.val, y.val < 2 ^ 23) ∧
      (v.val.flatMap fun x => pack 23 (nats x.val)) = part b a.val (n.val * 3680) ∧ (o.val = 0 ↔ ∀ x ∈ v.val, Red x.val) ⦄ := by
  rw [show z = alloc.vec.Vec.new _ from alloc.vec.Vec.ext _ _ hz]
  exact lanes_loop W n b a hn ha
set_option maxHeartbeats 800000 in
theorem decode_spec (W : Words64) (sh : Share) (h : ShareOn Tabled sh) (b : Slice U8) : Moved.decode sh b ⦃ r => match r with
    | .Ok m => FitMove sh m ∧ storedMove m = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ m, FitMove sh m ∧ storedMove m = bytes b.val ⦄ := by
  unfold Moved.decode
  have := umax W
  have := b.property
  have := h.group.row.sizes
  have := h.me
  dsimp only
  split
  · have : b.val.length < 196 := by scalar_tac
    refine (spec_ok _).2 ⟨rfl, fun ⟨m, f, e⟩ => ?_⟩
    have := congrArg List.length e
    rw [stored_length h f, bytes_length] at this; omega
  have hl : 196 ≤ b.val.length := by scalar_tac
  have parts {m : Moved} (e : storedMove m = bytes b.val) := five ((spread m).symm.trans (e.trans (cut5' b)))
    (by rw [part_length (by omega)]; simp [le]) (by rw [part_length (by omega)]; simp)
    (by rw [part_length (by omega)]; simp) (by rw [part_length (by omega)]; simp)
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  simp only [lift, bind_tc_ok]
  generalize hS : core.num.U32.from_le_bytes _ = S
  have eS : le 4 S.val = part b 0 4 := by
    have : S.val = number (part b 0 4) := by
      rw [← hS, u32_from_le, part, List.drop_zero, ← bytes_take]
      congr 2
      obtain ⟨w, x, y, z, l, e⟩ : ∃ w x y z l, b.val = w :: x :: y :: z :: l := by
        match b.val, hl with
        | w :: x :: y :: z :: l, _ => exact ⟨w, x, y, z, l, rfl⟩
      simp [e, h1, h2, h3, h4]
    rw [this]
    have t := le_number (part b 0 4)
    rwa [part_length (by omega)] at t
  have same {m : Moved} (e : storedMove m = bytes b.val) : m.names.signers = S := le4_inj ((parts e).1.trans eS.symm)
  step with kept_spec h.group.row S sh.me (by omega) as ⟨n, g, hn, hg⟩
  obtain ⟨n11, g128⟩ := kept_le h.group.row S.val sh.me.val
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step with Wide.bytes_spec W g 49#usize (by omega) (by simp) as ⟨i8, h8⟩
  have h8 : i8.val = 49 * g.val / 8 := by rw [h8]; rcases g128 with c | c <;> simp [hg, c]
  have : i7.val + i8.val ≤ Usize.max := by omega
  step as ⟨i9, h9⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨m, f, e⟩ => ?_⟩
    have := congrArg List.length e
    rw [stored_length h f, bytes_length, f.lanes.1, f.gamma.1, same e] at this
    scalar_tac
  have len : b.val.length = 196 + 3680 * n.val + 49 * g.val / 8 := by scalar_tac
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s1, k1, k1'⟩
  step as ⟨s2, k2⟩
  step as ⟨s4, k4, k4'⟩
  step as ⟨s5, k5⟩
  step as ⟨s7, k7, k7'⟩
  step as ⟨s8, k8⟩
  step with lanes_loop' W n b 196#usize _ (with_capacity_val _) (by omega) (by simp; omega) as ⟨a1, o1, v, j1, j2, j3, j4, j5⟩
  step with large_P as ⟨pp, hp⟩
  have := P_lt
  have j1 : a1.val = 196 + n.val * 3680 := j1
  step with read_spec W b a1 g 49#usize pp o1 (49 * g.val / 8) (by simp; omega) (by omega) (by simp) (by omega)
    (by rw [hp]; decide) (by omega) as ⟨v2, a3, o3, i1', i2', i3', i4', i5'⟩
  have all : (v.val.flatMap fun x => pack 23 (nats x.val)) ++ pack 49 (nats v2.val) = (bytes b.val).drop 196 := by
    rw [j4, show pack 49 (nats v2.val) = _ from i3', j1, ← part_add, part,
      List.take_of_length_le (by simp; omega)]
  simp only [ct.open, bind_tc_ok]
  split
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, fun ⟨m, f, e⟩ => ?_⟩
    obtain ⟨c1, c3⟩ := lists_inj (by rw [f.lanes.1, same e, j2, hn]) (narrow f).1 j3 (by rw [f.gamma.1, same e, i1', hg]) (narrow f).2 i2'
      ((parts e).2.2.2.2.trans all.symm)
    have : o3.val = 0 := i5'.2 ⟨j5.2 fun y hy => (f.lanes.2 y (c1 ▸ hy)).2, fun y hy => hp ▸ f.gamma.2 y (c3 ▸ hy)⟩
    exact absurd this (by simpa [UScalar.eq_equiv] using c)
  · rename_i c
    have z : o3.val = 0 := by simpa [UScalar.eq_equiv] using c
    obtain ⟨z1, z2⟩ := i5'.1 z
    refine (spec_ok _).2 ⟨⟨⟨j2.trans hn, fun y hy => ⟨(j3 y hy).1, j5.1 z1 y hy⟩⟩, i1'.trans hg, fun y hy => hp ▸ z2 y hy⟩, ?_⟩
    rw [cut5' b, spread, vectors]
    dsimp only
    rw [all, eS, k2, k5, k8, Array.from_slice_val _ _ (by simp only [Slice.length] at k1'; simp; omega),
      Array.from_slice_val _ _ (by simp only [Slice.length] at k4'; simp; omega),
      Array.from_slice_val _ _ (by simp only [Slice.length] at k7'; simp; omega), k1, k4, k7]
    simp only [List.slice, bytes_take, bytes_drop]
    rfl
theorem stores_holds : Stores := fun W => ⟨names_spec, fun sh h =>
  ⟨fun m f => ⟨encode_spec' W m (short h f), fun _ k hk => fits_spec' W sh k m h hk f⟩, fun _ _ => move_inj, decode_spec W sh h⟩⟩

end Refine.Frazil.Second.Proof

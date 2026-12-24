import Refine.Pingo.Statement.Late
import Refine.Pingo.Proof.Bound.Prove.Loose
/-! # The entries under late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Rust.Scalar Finset En ControlFlow
open _root_.Pingo.Relation (Entry Shared)
namespace Late
theorem least_spec (l : Usize) (hl : l.val < 16) : relation.late.least l ⦃ r => (r.val : ℤ) = least l.val ⦄ := by
  unfold relation.late.least
  have n : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have := @usize_big
  step as ⟨i, hi⟩
  split
  · step with tails_spec as ⟨tl, htl⟩
    step as ⟨j, hj⟩
    refine spec_mono (Sq.get_spec tl j (by simp; scalar_tac)) fun r hr => ?_
    rw [hr, htl _ (by scalar_tac), hj]; rfl
  · have : l.val = 15 := by scalar_tac
    simp [this, least, Scores.start]
theorem least_le : ∀ l < 16, 0 ≤ least l ∧ least l ≤ 2 ^ 32 ∧ (Scores.start l : ℤ) ≤ 2 ^ 32 := by decide +kernel

theorem vec_to {T} (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.take n.val ⦄ := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (show n.val ≤ v.slice.length from h)]
  simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
theorem vec_from {T} (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.drop n.val ⦄ := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [if_pos (show n.val ≤ v.slice.length from h)]
  simp only [spec_ok]; simp [Slice.drop]; rfl

theorem ends_spec (s : Usize) (hs : s.val < 16) (radii : Std.Array I64 16#usize) (z) (hz : ∀ j < 3, (z.val.val[j]!).val = 0) :
    relation.late.entries_loop0 ⟨0#usize, params.SHELLS⟩ s radii z ⦃ r => (r.val.val[0]!).val = least s.val ∧
      (r.val.val[1]!).val = (Scores.start s.val : ℤ) - 1 ∧ (r.val.val[2]!).val = (radii.val[s.val]!).val ⦄ := by
  unfold relation.late.entries_loop0
  have n : params.SHELLS.val = 16 := by simp [params.SHELLS]
  refine index_loop _ (fun k (r : zeroize.Zeroizing (Std.Array I64 3#usize)) => (r.val.val[0]!).val = (if s.val < k then least s.val else 0) ∧
    (r.val.val[1]!).val = (if s.val < k then (Scores.start s.val : ℤ) - 1 else 0) ∧
    (r.val.val[2]!).val = if s.val < k then (radii.val[s.val]!).val else 0) _ _ _ _ (by simp) ⟨by simpa using hz 0, by simpa using hz 1, by simpa using hz 2⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h0, h1, h2⟩
    rw [n] at hl
    simp only [relation.late.entries_loop0.body, e, bind_tc_ok, lift, core.num.I64.wrapping_neg, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with Sq.sign64 as ⟨i4, e4⟩
    have e5 := Sq.sign_not e4
    step as ⟨here, eh⟩
    have vh : here.val = if s.val = l.val then -1 else 0 := by
      rw [eh, e5]; congr 1; exact propext (same s l hs hl)
    have pick (y x : I64) (v : ℤ) (hy : y.val = if s.val < l.val then v else 0) (hx : s.val = l.val → x.val = v) :
        (y ||| here &&& x).val = if s.val < l.val + 1 then v else 0 := by
      have a := (sign_and vh x).1
      by_cases c : s.val = l.val
      · rw [(Sq.zero_or (x := y) (by rw [hy, if_neg (by omega)]) _).1, a, if_pos c, if_pos (by omega), hx c]
      · rw [(Sq.zero_or (x := here &&& x) (by rw [a, if_neg c]) y).2, hy]; congr 1; apply propext; omega
    obtain ⟨b0, b1, b2⟩ := least_le _ hl
    step with least_spec l hl as ⟨lo, hlo⟩
    have vl : (UScalar.hcast .I64 lo).val = least l.val := by rw [UScalar.hcast_val_eq, hlo]; exact Sq.b64 (by omega) (by omega)
    step with Sq.get_spec r.val 0#usize (by simp) as ⟨x0, hx0⟩
    step as ⟨a1, ha1⟩
    step with tails_spec as ⟨tl, htl⟩
    step with Sq.get_spec tl l (by simpa using hl) as ⟨t, ht⟩
    have vt : (UScalar.hcast .I64 t).val = Scores.start l.val := by
      rw [UScalar.hcast_val_eq, ht, htl _ hl]; exact Sq.b64 (by omega) (by omega)
    step as ⟨t1, ht1⟩
    step with Sq.get_spec a1 1#usize (by simp) as ⟨x1, hx1⟩
    step as ⟨a4, ha4⟩
    step with Sq.get_spec radii l (by simpa using hl) as ⟨q, hq⟩
    step with Sq.get_spec a4 2#usize (by simp) as ⟨x2, hx2⟩
    step as ⟨a6, ha6⟩
    obtain ⟨u, v, w, er⟩ : ∃ u v w, r.val.val = [u, v, w] := List.length_eq_three.1 r.val.property
    have p0 := pick x0 _ _ (by rw [hx0]; exact h0) fun c => vl.trans (by rw [c])
    have p1 := pick x1 t1 _ (by rw [hx1, ha1]; simpa [er] using h1) fun c => by rw [ht1, vt, c]
    have p2 := pick x2 q (radii.val[s.val]!).val (by rw [hx2, ha4, ha1]; simpa [er] using h2) fun c => by rw [hq, c]
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp only [ha6, ha4, ha1]
    · simpa [er] using p0
    · simpa [er] using p1
    · simpa [er] using p2
  · rintro it it' r e ⟨h0, h1, h2⟩
    simp only [relation.late.entries_loop0.body, e, bind_tc_ok]
    rw [n, if_pos hs] at h0 h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, h2⟩

theorem radii_spec (radii : Std.Array I64 16#usize) (z : zeroize.Zeroizing (alloc.vec.Vec I128)) (hz : z.val.val.length = 258) :
    relation.late.entries_loop1 ⟨0#usize, params.SHELLS⟩ radii z ⦃ r => ints r.val.val = ints z.val.val ++ ints radii.val ⦄ := by
  unfold relation.late.entries_loop1
  have n : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have := @usize_big
  have lr : (ints radii.val).length = 16 := by simp [ints]
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints r.val.val = ints z.val.val ++ (ints radii.val).take k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' r hl e h
    rw [n] at hl
    have lt : r.val.val.length = 258 + l.val := by
      have := congrArg List.length h
      simp only [ints, List.length_map, List.length_append, List.length_take] at this lr
      omega
    simp only [relation.late.entries_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    show ints v.val = _
    rw [hv, List.take_add_one, ← List.append_assoc, ← h, List.getElem?_eq_getElem (by omega)]
    simp [ints, ha]
  · intro it it' r e h
    simp only [relation.late.entries_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, n, List.take_of_length_le lr.le]⟩

/-- The entries that the code writes, also where the test fails. -/
def written (x : Squares.Secrets) (r : Coin.Row) (P : Relation.Public) : Entry → ℤ
  | .inr (.root3 i) => Squares.four (4 * ((x.rank P - least (x.shell P)) * (Scores.start (x.shell P) - 1 - x.rank P)) + 1) i
  | e => coded x r P e
set_option maxHeartbeats 1000000 in
theorem entries_written (hw : Words64) {d r st nm P w x} (hr : OnRow d r) (hp : IsPublic st nm P) (hs : IsSecret w x P) (hx : x.Honest r P)
    (radii : Std.Array I64 16#usize) {ρ} (hρ : IntsAre radii.val ρ) : relation.late.entries d st w radii ⦃ v ok =>
      ints v.val.val = listOf (written x r P) ρ ∧ (ok = true ↔ x.Passes r P ∧ (List.ofFn ρ)[x.shell P]! = x.radius) ⦄ := by
  have psh := hp.2.2.2.2.2.2.1
  have su := hs.2.1
  have ssh := hs.2.2.1
  have sr := hs.2.2.2.1
  obtain ⟨k1, k2, k3⟩ := x.shell_mem P
  obtain ⟨k4, k5⟩ := x.rank_mem P
  obtain ⟨b0, b1, b2⟩ := least_le _ k1
  obtain ⟨⟨u0, u1⟩, ⟨s0, s1⟩⟩ := And.intro hx.u hx.shift
  have rb := RANK_BITS_val
  have aQ := at_vals.2.2.2.2.2.2.2.2.2
  have rd : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have := @usize_big
  obtain ⟨a, ea⟩ : ∃ a, a = (x.rank P - least (x.shell P)) * (Scores.start (x.shell P) - 1 - x.rank P) := ⟨_, rfl⟩
  have t : ∀ l < 16, (Scores.start l : ℤ) - least l ≤ 2 ^ 30 := by decide +kernel
  have t := t _ k1
  have a1 : 0 ≤ a := ea ▸ mul_nonneg (by unfold least; omega) (by omega)
  have a2 : a < 2 ^ 62 := by rw [ea]; unfold least at t ⊢; nlinarith
  unfold relation.late.entries
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, ct.secret]
  step with entries_coded hw hr hp hs hx as ⟨plain, holds, hh, hv⟩
  have lp : plain.val.length = 311 := by simpa [order, ints] using congrArg List.length hv
  have a0 : Ag True ((order (written x r P))[·]!) plain.val fun j => j < 311 ∧ (j < 295 ∨ 299 ≤ j) := ⟨lp, fun _ j hj => by
    have := congrArg (·[j]!) hv
    rw [ints, getElem!_pos (List.map ..) j (by simp; omega), List.getElem_map, ← getElem!_pos plain.val j] at this
    obtain ⟨e, rfl⟩ : ∃ e : Entry, e.index = j := (Relation.order_holds.1.2.2 hj.1).imp fun _ h => h.2
    beta_reduce
    rw [this, order_at, order_at]
    rcases e with e | e
    · rfl
    · cases e <;> first | rfl | (rename_i i; have := i.2; have : Entry.index (.inr (.root3 i)) = 295 + i := rfl; omega)⟩
  step with ends_spec w.shell (by omega) radii ⟨Array.repeat 3#usize 0#i64⟩ (fun j hj => by interval_cases j <;> rfl) as ⟨ends, v0, v1, v2⟩
  rw [ssh] at v0 v1 v2
  step with Sq.get_spec ends.val 2#usize (by simp) as ⟨q, hq⟩
  have vq : q.val = (List.ofFn ρ)[x.shell P]! := by
    rw [hq]; refine v2.trans ?_
    rw [getElem!_pos radii.val _ (by simpa using k1), intsAre_get hρ _ k1, getElem!_pos _ _ (by simpa using k1), List.getElem_ofFn]
  have z0 : (0#u128 ||| IScalar.hcast .U128 (q ^^^ w.radius)).val = 0 ↔ (List.ofFn ρ)[x.shell P]! = x.radius := by
    rw [← vq, ← sr, UScalar.val_or, show (0#u128).val = 0 from rfl, Nat.zero_or, IScalar.hcast_val_eq]
    have bx := (q ^^^ w.radius).hBounds
    simp only [IScalarTy.numBits, UScalarTy.numBits] at bx ⊢
    have : (q ^^^ w.radius).val = 0 ↔ q.val = w.radius.val := by
      show (q.bv ^^^ w.radius.bv).toInt = 0 ↔ q.bv.toInt = w.radius.bv.toInt
      rw [BitVec.toInt_inj, ← BitVec.xor_eq_zero_iff, ← BitVec.toInt_inj]; rfl
    omega
  step as ⟨i4, e4, _⟩
  have v4 : i4.val = 2 ^ 32 := by rw [e4, rb]; simp [U64.size, U64.numBits]
  step as ⟨i5, e5, _⟩
  have vr : (UScalar.hcast .I64 (core.num.U64.wrapping_add w.u st.shift &&& i5)).val = x.rank P := by
    have : (core.num.U64.wrapping_add w.u st.shift &&& i5).val = (w.u.val + st.shift.val) % 2 ^ 32 := by
      rw [UScalar.val_and, e5, v4, Nat.and_two_pow_sub_one_eq_mod, core.num.U64.wrapping_add_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]; omega
    rw [UScalar.hcast_val_eq, this, Squares.Secrets.rank, Scores.rank, ← su, ← psh]
    exact (Sq.b64 (by omega) (by omega)).trans (by push_cast; rfl)
  generalize UScalar.hcast .I64 (core.num.U64.wrapping_add w.u st.shift &&& i5) = rank at vr ⊢
  step with Sq.get_spec ends.val 0#usize (by simp) as ⟨lo, hlo⟩
  step with Sq.get_spec ends.val 1#usize (by simp) as ⟨hi, hhi⟩
  have va : (core.num.I128.wrapping_mul (IScalar.cast .I128 (core.num.I64.wrapping_sub rank lo))
      (IScalar.cast .I128 (core.num.I64.wrapping_sub hi rank))).val = a := by
    have l0 : lo.val = least (x.shell P) := hlo ▸ v0
    have l1 : hi.val = Scores.start (x.shell P) - 1 := hhi ▸ v1
    rw [core.num.I128.wrapping_mul_val_eq, c128, c128, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_sub_val_eq, l0, l1, vr, ea]
    show (Int.bmod _ (2 ^ 64) * Int.bmod _ (2 ^ 64)).bmod (2 ^ 128) = _
    rw [Sq.b64 (by omega) (by omega), Sq.b64 (by omega) (by omega)]
    have := abs_le.1 (mul_abs (show |x.rank P - least (x.shell P)| ≤ 2 ^ 33 by rw [abs_le]; omega)
      (show |(Scores.start (x.shell P) : ℤ) - 1 - x.rank P| ≤ 2 ^ 33 by rw [abs_le]; omega))
    exact b128 (by omega) (by omega)
  step with within_spec _ 62#u32 _ (by simp) as ⟨j, c1, ej, hc⟩
  obtain ⟨l3, m3⟩ := kept ej va
  rw [va, z0] at hc
  have l3' : j.val < 2 ^ 62 := l3
  step with odd_spec j (by omega) as ⟨t, ho⟩
  obtain ⟨o, o'⟩ := ho (t ||| 1#u128) rfl
  generalize t ||| 1#u128 = n at o o' ⊢
  rw [alloc.vec.Vec.deref_mut]
  step as ⟨p, ep⟩
  have vp : p.val = 295 := by omega
  step with four_spec hw _ as ⟨y, hy⟩
  rw [o', ← o] at hy
  have root := (Squares.fourSquares (n.val : ℤ) (by omega) (by omega) (by omega)).1
  step with put_roots _ a0 p y n c1 _ hy root (by omega) (by omega) (by omega) (fun c i => by
    rw [vp, o]; push_cast; rw [m3 a1 a2, ea]
    exact (order_at (written x r P) (.inr (.root3 i))).symm) as ⟨s, c2, g, hc2⟩
  replace g := g.mono (D' := (· < 311)) fun j hj => by omega
  have ls := g.1
  have en : relation.late.ENTRIES ⦃ n => n.val = 327 ⦄ := by
    unfold relation.late.ENTRIES relation.late.LEAF
    have : params.SHELLS.val = 16 := by simp [params.SHELLS]
    have : params.LATER.val = 53 := by simp [params.LATER]
    step as ⟨n, hn⟩
    step as ⟨m, hm⟩
    omega
  step with en as ⟨cap, _⟩
  obtain ⟨V, eV, hV⟩ : ∃ V : alloc.vec.Vec I128, V = ⟨s⟩ ∧ V.val = s.val := ⟨_, rfl, rfl⟩
  rw [← eV]
  have lV : V.val.length = 311 := hV ▸ ls
  step with vec_to V relation.late.RADII (by omega) as ⟨s3, hs3⟩
  step with extend_spec' core.clone.CloneI128 (fun _ => rfl) (alloc.vec.Vec.with_capacity I128 cap) s3 (by simp [alloc.vec.Vec.with_capacity]) as ⟨v5, h5⟩
  have e5 : v5.val = s.val.take 258 := by rw [h5, hs3, rd, hV]; simp [alloc.vec.Vec.with_capacity]
  step with radii_spec radii ⟨v5⟩ (by show v5.val.length = _; rw [e5]; simp; omega) as ⟨out, hout⟩
  have lo' : out.val.val.length = 274 := by
    have := congrArg List.length hout
    simp only [ints, List.length_map, List.length_append, e5, List.length_take] at this
    have : radii.val.length = 16 := radii.property
    omega
  step with vec_from V relation.late.RADII (by omega) as ⟨s4, hs4⟩
  step with extend_spec' core.clone.CloneI128 (fun _ => rfl) out.val s4 (by simp [lo', hs4]; omega) as ⟨v8, h8⟩
  have e8 : ints v8.val = (ints s.val).take 258 ++ List.ofFn ρ ++ (ints s.val).drop 258 := by
    rw [h8, ints, List.map_append, ← ints, hout, e5, hs4, rd, hV, show ints radii.val = List.ofFn ρ from hρ]; simp [ints]
  refine ⟨by rw [listOf, ← g.whole trivial]; exact e8, ?_⟩
  rw [Bool.and_eq_true, hh, decide_eq_true_iff, UScalar.eq_equiv]
  exact and_congr_right' ((hc2.trans hc).trans (and_iff_left ⟨a1, a2⟩))

theorem entries_spec (hw : Words64) {d r st nm P w x} (hr : OnRow d r) (hp : IsPublic st nm P) (hs : IsSecret w x P) (hx : x.Honest r P)
    (radii : Std.Array I64 16#usize) {ρ} (hρ : IntsAre radii.val ρ) : relation.late.entries d st w radii ⦃ v ok =>
      v.val.length = 327 ∧ (∀ y ∈ v.val.val, |y.val| ≤ 2 ^ 120) ∧
      (if ok then some (ints v.val.val) else none) = (entriesOf x r P ρ).map fun s => listOf s.entry ρ ⦄ := by
  refine spec_mono (entries_written hw hr hp hs hx radii hρ) ?_
  rintro ⟨v, ok⟩ ⟨h1, h2⟩
  refine ⟨by simpa [ints, listOf, order] using congrArg List.length h1, fun y hy => ?_, ?_⟩
  · have small : ∀ e, |written x r P e| ≤ 2 ^ 120 := by
      obtain ⟨-, -, -, -, -, -, ss, ba, -, bn⟩ := hs
      have sm (l) : 0 ≤ x.sums l ∧ x.sums l < 2 ^ 16 := by
        have : x.sums l ∈ (nats w.sums.val).map (Nat.cast : ℕ → ℤ) := ss ▸ List.mem_ofFn.2 ⟨l, rfl⟩
        simp only [nats, List.map_map, List.mem_map, Function.comp] at this
        obtain ⟨u, -, e⟩ := this
        have : u.val < 2 ^ 16 := u.hBounds
        omega
      rintro (e | e)
      · cases e
        · exact (ba _).trans (by norm_num)
        · have := hx.u; show |x.u| ≤ _; rw [abs_le]; omega
      have c := Bound.Pv.coded_small hr hx ba hp.2.2.2.2.2.1 bn sm e
      cases e <;> try exact c
      rename_i i
      obtain ⟨k1, k2, k3⟩ := x.shell_mem P
      have t : ∀ l < 16, (Scores.start l : ℤ) - least l ≤ 2 ^ 30 := by decide +kernel
      have t := t _ k1
      show |Squares.four _ i| ≤ _
      generalize ea : (x.rank P - least (x.shell P)) * (Scores.start (x.shell P) - 1 - x.rank P) = a
      have a1 : 0 ≤ a := ea ▸ mul_nonneg (by unfold least; omega) (by omega)
      have a2 : a < 2 ^ 62 := by rw [← ea]; unfold least at t ⊢; nlinarith
      have := single_le_sum (f := fun i => Squares.four (4 * a + 1) i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [(Squares.fourSquares (4 * a + 1) (by omega) (by omega) (by omega)).1.1] at this
      exact (abs_lt_of_sq_lt_sq (b := 2 ^ 120) (by omega) (by norm_num)).le
    have : y.val ∈ listOf (written x r P) ρ := h1 ▸ List.mem_map_of_mem hy
    simp only [listOf, List.mem_append] at this
    rcases this with (m | m) | m
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (List.mem_of_mem_take m); exact e ▸ small _
    · obtain ⟨u, -, e⟩ := List.mem_map.1 ((show ints radii.val = List.ofFn ρ from hρ) ▸ m)
      have := u.hBounds
      simp only [IScalarTy.numBits] at this
      rw [← e, abs_le]; omega
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (List.mem_of_mem_drop m); exact e ▸ small _
  unfold entriesOf Squares.Secrets.entries
  by_cases c : x.Passes r P ∧ (List.ofFn ρ)[x.shell P]! = x.radius
  · dsimp only
    rw [if_pos (h2.2 c), if_pos c.2, if_pos c.1, h1]
    refine congrArg (fun s => some (listOf s ρ)) (funext fun e => ?_)
    have := congrFun (coded_pass hr c.1) e
    rcases e with e | e
    · exact this
    · cases e <;> first | rfl | exact this
  · dsimp only
    rw [if_neg (mt h2.1 c)]
    split_ifs with h1 h2 <;> first | rfl | exact (c ⟨h2, h1⟩).elim

end Late
end Refine.Pingo

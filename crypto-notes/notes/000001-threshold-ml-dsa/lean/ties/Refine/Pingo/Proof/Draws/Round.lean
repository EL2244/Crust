import Refine.Pingo.Proof.Draws.Round.Queue
import Refine.Pingo.Proof.Stream
import Refine.Pingo.Proof.Hash
/-! # The rounding of a nonce -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Rn Sq
theorem rounder_new : ∃ x, round.Rounder.new = ok x := let ⟨x, e, _⟩ := spec_imp_exists new_spec; ⟨x, e⟩
theorem named_draw (l : String) (h : l ∈ ["pingo/round", "pingo/sample"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

set_option maxHeartbeats 1000000 in
theorem all_spec (hx : Laws) (hw : Words64) {x} (h : round.Rounder.new = ok x) (seed) (c : Slice (Std.Array I128 256#usize)) (out : Slice Ints)
    (lc : c.length = 11) (lo : out.length = 11) (bc : ∀ i, |joined c.val i| < 2 ^ 110) (y) (hy : y ∈ rounding (bytes seed.val) (joined c.val)) :
    round.Rounder.impl.all x seed c out ⦃ r => r.length = 11 ∧ joined r.val = y ∧ ∀ i, |y i - (joined c.val i + 2 ^ 63) / 2 ^ 64| ≤ 224 ⦄ := by
  have big := hw.max
  have hr : IsRounder x := by have := new_spec; rw [h] at this; exact (spec_ok _).1 this
  let f (l : ℕ) := lanes "pingo/round" (bytes seed.val) l
  let T (p : ℕ) := tryAt (bytes seed.val) (if h : p < 11 * 256 then joined c.val ⟨p, h⟩ else 0)
  let q (n : ℕ) := (Queue.step T)^[n] ⟨List.range 2816, 0, 0, 0⟩
  let B (p : ℕ) (v : ℤ) := |v - (val c.val p + 2 ^ 63) / 2 ^ 64| ≤ 212
  have bv : ∀ p < 2816, |val c.val p| < 2 ^ 110 := fun p hp => bc ⟨p, hp⟩
  unfold rounding at hy
  dsimp only at hy
  split at hy
  swap; · cases hy
  next ex =>
  cases hy
  obtain ⟨N1, N2⟩ := Nat.find_spec ex
  have least : ∀ n ≤ Nat.find ex, (q n).pos = (q n).line.length → n = Nat.find ex := fun n hn e =>
    le_antisymm hn (Nat.find_min' ex ⟨by omega, e⟩)
  change (q _).pos = (q _).line.length at N2
  change _ ⦃ (r : Slice Ints) => r.length = 11 ∧ joined r.val = (fun i : Fin (11 * 256) => (q (Nat.find ex)).out i) ∧
    ∀ i : Fin (11 * 256), |(q (Nat.find ex)).out i - (joined c.val i + 2 ^ 63) / 2 ^ 64| ≤ 224 ⦄
  generalize Nat.find ex = N at N1 N2 least
  have q0 : q 0 = ⟨List.range 2816, 0, 0, 0⟩ := rfl
  have qs (n) : q (n + 1) = Queue.step T (q n) := Function.iterate_succ_apply' ..
  have Tp (p) (hp : p < 2816) : T p = tryAt (bytes seed.val) (val c.val p) := by simp only [T, dif_pos (show p < 11 * 256 from hp)]; rfl
  clear ex
  clear_value q T
  unfold round.Rounder.impl.all
  step with private_spec hx (named_draw "pingo/round" (by simp)) seed as ⟨four, hf⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  have v4 : i4.val = 2816 := by scalar_tac
  have one : round.Rounder.impl.all_loop0 ⟨0#usize, i4⟩ (alloc.vec.Vec.with_capacity Usize i2) ⦃ l => nats l.val = List.range 2816 ⦄ := by
    unfold round.Rounder.impl.all_loop0
    refine index_loop _ (fun k (l : alloc.vec.Vec Usize) => nats l.val = List.range k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro p it it' l hp e h
      have : l.val.length = p.val := by simpa [nats] using congrArg List.length h
      simp only [round.Rounder.impl.all_loop0.body, e, bind_tc_ok]
      step as ⟨l1, e1⟩
      exact ⟨_, rfl, by rw [e1, List.range_succ, ← h]; simp [nats]⟩
    · intro it it' l e h
      simp only [round.Rounder.impl.all_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, v4 ▸ h⟩
  step with one as ⟨line, hl⟩
  unfold round.Rounder.impl.all_loop1
  refine loop.spec_decr_nat (fun s => N - s.2.2.2.2.2.val) (fun s => let n := s.2.2.2.2.2.val
    n ≤ N ∧ s.1.length = 11 ∧ Ahead s.2.1 f ((n + 4) / 5) ∧ (n % 5 ≠ 0 → WordsOf s.2.2.1.val.val f (17 * (n / 5))) ∧
    nats s.2.2.2.1.val = (q n).line ∧ s.2.2.2.2.1.val = (q n).pos ∧ (q n).turn = n ∧ (q n).pos ≤ (q n).line.length ∧
    (q n).line.length ≤ 2816 + 4 * n ∧ (∀ p ∈ (q n).line, p < 2816) ∧
    ∀ p < 2816, p ∈ (q n).line.drop (q n).pos ∨ (val s.1.val p = (q n).out p ∧ B p ((q n).out p))) _ _ _ ?_
    (by
      have z : (0#usize).val = 0 := rfl
      simp only [z, q0, List.length_range, List.mem_range, List.drop_zero]
      exact ⟨by omega, lo, hf, by simp, hl, trivial, trivial, by omega, by omega, fun _ h => h, fun p hp => .inl hp⟩)
  rintro ⟨o, fr, bl, ln, a, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ll : ln.val.length = (q t.val).line.length := by rw [← h5]; simp [nats]
  simp only [round.Rounder.impl.all_loop1.body]
  split
  swap
  · next c' =>
    have e : t.val = N := least _ h1 (by scalar_tac)
    have z : (q t.val).line.drop (q t.val).pos = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp only [z, List.not_mem_nil, false_or] at h11
    rw [e] at h11
    exact (spec_ok _).2 ⟨h2, funext fun i => (h11 i i.2).1, fun i => ((h11 i i.2).2).trans (by norm_num)⟩
  next c' =>
  have lt : a.val < ln.val.length := by scalar_tac
  have ne : t.val ≠ N := fun e => by rw [← e] at N2; omega
  step as ⟨m, em⟩
  have fresh : (if m = 0#usize then do
      let (a, back) ← zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) bl
      let (s, back') ← lift (Array.to_slice_mut a)
      let (s1, four2) ← stream.Four.block fr
      let s2 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64) s s1
      ok (four2, back (back' s2)) else ok (fr, bl)) ⦃ fr' bl' => Ahead fr' f (t.val / 5 + 1) ∧ WordsOf bl'.val.val f (17 * (t.val / 5)) ⦄ := by
    split
    · next z =>
      have z : t.val % 5 = 0 := by rw [← em, z]; rfl
      rw [show (t.val + 4) / 5 = t.val / 5 by omega] at h3
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
      step with block_spec hx h3 as ⟨w, fr', g1, g2, g3⟩
      step as ⟨s2, e⟩
      refine ⟨g3, ?_⟩
      rw [e, back_val _ _ (by simpa using g1)]; exact g2
    · next z =>
      have z : t.val % 5 ≠ 0 := fun e => z (UScalar.eq_of_val_eq (em.trans e))
      exact (spec_ok _).2 ⟨by rwa [show (t.val + 4) / 5 = t.val / 5 + 1 by omega] at h3, h4 z⟩
  step with fresh as ⟨fr', bl', g1, g2⟩
  step as ⟨i3, e3⟩
  step as ⟨n, en⟩
  have vn : n.val = min 4 (ln.val.length - a.val) := by
    have := LANES_val
    rw [en, core.cmp.impls.OrdUsize.min_val, this, e3]; simp
  step as ⟨k, ek⟩
  step with read_spec hw n a k c bl' ln lc (by omega) (by omega) (by scalar_tac) (h5 ▸ h10) as ⟨cs, coins, hc⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨j4, f4⟩
  step as ⟨j5, f5⟩
  step as ⟨j6, f6⟩
  step as ⟨w, ew, lw⟩
  have lb : bl'.val.val.length = 17 := bl'.val.property
  rw [to_slice_val] at ew
  have word (l j : ℕ) (hl : l < 4) (hj : j < 17) : ((bl'.val.val[j]!).val[l]!).val = number (read (f l) (136 * (t.val / 5) + 8 * j) 8) := by
    rw [g2 l hl j (by omega)]; congr 2; omega
  have mem (l) (hl : l < n.val) : (q t.val).line[a.val + l]! < 2816 := by
    rw [getElem!_pos _ _ (by omega)]; exact h10 _ (List.getElem_mem _)
  have b64' (j l : ℕ) : ((bl'.val.val[j]!).val[l]!).val < 2 ^ 64 := ((bl'.val.val[j]!).val[l]!).hBounds
  rw [h5] at hc
  step with tries_spec hr cs w coins (by omega) (fun l hl => by rw [(hc l hl).1]; split; exacts [bv _ (mem l ‹_›), by norm_num])
    (fun l hl => by
      rw [(hc l hl).2]; split
      · have := b64' (3 * k.val + 2) l
        have := Nat.mod_lt (((bl'.val.val[15 + k.val / 4]!).val[l]!).val / 2 ^ (16 * (k.val % 4))) (show 0 < 2 ^ 16 by norm_num)
        omega
      · norm_num) as ⟨z, kept, ht⟩
  step with serve_spec hw n a o ln z kept _ h2 (by omega) (by scalar_tac) (by scalar_tac) (h5 ▸ h10) (fun l hl => (ht l hl).1) as ⟨o', ln', s1, s2, s3⟩
  step as ⟨a', ea⟩
  step as ⟨t', et⟩
  have w0 : w.val[0]! = bl'.val.val[3 * k.val]! := by rw [ew, List.getElem!_slice _ _ _ _ (by omega), f4]; rfl
  have w1 : w.val[1]! = bl'.val.val[3 * k.val + 1]! := by rw [ew, List.getElem!_slice _ _ _ _ (by omega), f4]
  rw [h5] at s2 s3
  generalize hn : (List.mapIdx _ (((q t.val).line.drop a.val).take n.val) : List (ℕ × Option ℤ)) = now at s2 s3
  have tk : ((q t.val).line.drop a.val).take n.val = ((q t.val).line.drop a.val).take 4 := by
    rw [List.take_eq_take_iff, List.length_drop]; omega
  have lk : (((q t.val).line.drop a.val).take 4).length = n.val := by rw [List.length_take, List.length_drop]; omega
  have at' (l) (hl : l < (((q t.val).line.drop a.val).take 4).length) :
      (((q t.val).line.drop a.val).take 4)[l] = (q t.val).line[a.val + l]! := by
    rw [List.getElem_take, List.getElem_drop, getElem!_pos]
  have same : now = (((q t.val).line.drop (q t.val).pos).take 4).mapIdx fun l p => (p, T p (q t.val).turn l) := by
    rw [← hn, tk, ← h6, h7]
    refine List.ext_getElem (by simp) fun l l1 l2 => ?_
    have l3 : l < n.val := by simpa [lk] using l1
    have l4 : l < 4 := by omega
    simp only [List.getElem_mapIdx, at', Prod.mk.injEq, true_and]
    rw [(hc l l4).1, (hc l l4).2, if_pos l3, if_pos l3, w0, w1, word _ _ l4 (by omega), word _ _ l4 (by omega), word _ _ l4 (by omega),
      word _ _ l4 (by omega), ek]
    rw [Tp _ (mem l l3)]
    rfl
  have good : ∀ x ∈ now, x.1 < 2816 ∧ ∀ v ∈ x.2, B x.1 v := by
    rw [← hn, tk]
    intro x hx'
    obtain ⟨l, l1, rfl⟩ := List.mem_iff_getElem.1 hx'
    have l3 : l < n.val := by simpa [lk] using l1
    have l4 : l < 4 := by omega
    simp only [List.getElem_mapIdx, at']
    refine ⟨mem l l3, fun v hv => ?_⟩
    have := (ht l l4).2
    rw [← (ht l l4).1] at hv
    rw [(hc l l4).1, if_pos l3] at this
    split at hv
    · cases hv; exact this
    · cases hv
  have ln' : now.length = n.val := by rw [← hn, List.length_mapIdx, tk, lk]
  have fsts : now.map (·.1) = ((q t.val).line.drop a.val).take 4 := by rw [← hn, tk]; exact List.ext_getElem (by simp) fun _ _ _ => by simp
  have nx : q (t.val + 1) = ⟨(q t.val).line ++ (now.filter (·.2.isNone)).map (·.1), a.val + n.val, t.val + 1, now.foldl put (q t.val).out⟩ := by
    rw [qs, Queue.step, ← same, ln', ← h6, h7]; rfl
  have lf := List.length_filter_le (fun x : ℕ × Option ℤ => x.2.isNone) now
  rw [et, nx]
  refine ⟨by omega, s1, by rwa [show (t.val + 1 + 4) / 5 = t.val / 5 + 1 by omega], fun z => by rwa [show (t.val + 1) / 5 = t.val / 5 by omega],
    s2, ea, rfl, by simp; omega, by simp; omega, fun p hp => ?_, fun p hp => ?_, by omega⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact h10 p hp
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hp
      exact (good x (List.mem_filter.1 hx').1).1
  · dsimp only
    rw [s3, List.drop_append_of_le_length (by omega), List.mem_append]
    have fg := fold_good B p now (fun x hx' => (good x hx').2) (val o.val) (q t.val).out
    rcases h11 p hp with hp' | hp'
    · rw [← h6, ← List.take_append_drop 4 ((q t.val).line.drop a.val), List.mem_append, ← fsts, List.drop_drop] at hp'
      rcases hp' with hp' | hp'
      · obtain ⟨⟨p', v⟩, hx', rfl⟩ := List.mem_map.1 hp'
        rcases v with _ | v
        · exact .inl (.inr (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx', rfl⟩, rfl⟩))
        · exact .inr (fg (.inr ⟨v, hx'⟩))
      · exact .inl (.inl (List.drop_subset_drop_left _ (by omega) hp'))
    · exact .inr (fg (.inl hp'))
end Dr

end Refine.Pingo

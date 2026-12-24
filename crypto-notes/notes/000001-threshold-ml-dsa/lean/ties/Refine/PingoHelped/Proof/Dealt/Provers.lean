import Refine.PingoHelped.Proof.Dealt.ProverParts
import Refine.PingoHelped.Proof.Dealt.Names
import Refine.Pingo.Proof.Stream.Bytes
/-! # The provers -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
namespace Pr

theorem tail_eq {α β γ : Type} (x : Option α) (y : α → Option β) (k : α → β → γ) (j : ℕ) :
    (do let a ← StateT.lift x; let b ← StateT.lift (y a); pure (k a b) : Dr γ) j = x >>= fun a => (y a).map fun b => (k a b, j) := by
  rcases x with _ | a
  · rfl
  · show ((y a >>= _) >>= _) = Option.map _ (y a)
    cases y a <;> rfl
theorem named_fold : Named relation.FOLDING "pingo/dealt-fold" ∧ Named link.FOLDING "pingo/dealt-link-fold" := by
  unfold relation.FOLDING link.FOLDING
  exact ⟨⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩, ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩⟩
theorem from_spec {α : Type} (s : Slice α) (i : Usize) (h : i.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := i } ⦃ r => r.val = s.val.drop i.val ⦄ := by
  step as ⟨r, hr, _⟩
  exact hr
theorem extend_spec (v : alloc.vec.Vec U8) (w : alloc.vec.Vec U8) (hw : Words64) (h : v.length + w.length < 2 ^ 60) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v w.deref ⦃ r => bytes r.val = bytes v.val ++ bytes w.val ∧ r.length = v.length + w.length ⦄ := by
  have := hw.max
  have l : w.deref.length = w.length := by simp
  step as ⟨r, hr⟩
  rw [deref_val] at hr
  exact ⟨by rw [hr, bytes_append], by simp [hr]⟩

variable (hw : Words64)
include hw
/-- The end of both bodies. -/
theorem end_runs {s l} (hs : Named s l) (k : Usize) (hk : k.val ≤ 24) {c y} (hc : IsClaim c y) (h : Digest) (μ : Slice fp.Fp) {u} (hu : AreFp μ.val u)
    (lu : 6 * k.val ≤ u.length) (lx : y.x.length ≤ 2 ^ k.val) (ly : y.y.length ≤ 2 ^ k.val) (out : alloc.vec.Vec U8) (lo : out.length < 2 ^ 50) :
    Runs (do let v ← fold.prove s k c h μ; fold.put v.deref out) (foldProve l k.val y (bytes h.val) u)
      fun r z => bytes r.val = bytes out.val ++ z.flatMap putK :=
  Runs.last (folds' hw s l hs k c y h μ u hk hc hu lu lx ly).1 fun v z e hv =>
    put_spec' hw _ (by rw [deref_val]; exact hv) out (by rw [folded_length e]; omega)
theorem close_runs {c y} (hc : IsClaim c y) (lx : y.x.length = 437) (ly : y.y.length = 437) (h : Digest) (a : relation.rows.Drawn) (l1 : a.masked.length = 960)
    (l2 : a.sums.length = 360) (zero : Slice fp.Fp) {u} (hu : AreFp zero.val u) (lu : u.length = 462) (out : alloc.vec.Vec U8) (lo : out.length < 2 ^ 40) :
    Runs (relation.close c h a zero out) (foldProve "pingo/dealt-fold" 9 y (bytes h.val) (u.drop 405))
      fun r z => bytes r.val = bytes out.val ++ bytes a.masked.val ++ bytes a.sums.val ++ z.flatMap putK := by
  have n1 : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  have n2 : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  have := hu.length
  unfold relation.close
  refine Runs.step (spec_mono (extend_spec out _ hw (by omega)) fun o1 ⟨e1, k1⟩ => ?_)
  refine Runs.step (spec_mono (extend_spec o1 _ hw (by omega)) fun o2 ⟨e2, k2⟩ => ?_)
  refine Runs.step (spec_mono (from_spec zero _ (by simp only [Slice.length]; omega)) fun μ e => ?_)
  rw [← e1, ← e2, ← n2]
  exact end_runs hw named_fold.1 _ (by omega) hc h μ (by rw [e, n1]; exact hu.drop _) (by simp; omega) (by rw [n2]; omega) (by rw [n2]; omega) o2 (by omega)
theorem link_close_runs (m : Usize) (hm : m.val < 2 ^ 20) {c y} (hc : IsClaim c y) (lx : y.x.length ≤ 2 ^ levels m.val) (ly : y.y.length ≤ 2 ^ levels m.val)
    (h : Digest) (a : relation.rows.Drawn) (l1 : a.masked.length = 960) (l2 : a.sums.length = 312) (zero : Slice fp.Fp) {u} (hu : AreFp zero.val u)
    (lu : u.length = sharings m.val) (out : alloc.vec.Vec U8) (lo : out.length < 2 ^ 40) :
    Runs (link.close m c h a zero out) (foldProve "pingo/dealt-link-fold" (levels m.val) y (bytes h.val) (u.drop (entries m.val)))
      fun r z => bytes r.val = bytes out.val ++ bytes a.masked.val ++ bytes a.sums.val ++ z.flatMap putK := by
  obtain ⟨-, -, s3, s4, -, -, b2, -⟩ := Pt.link_sizes hw m hm
  have := hu.length
  unfold sharings at lu
  unfold link.close
  refine Runs.step (spec_mono (extend_spec out _ hw (by omega)) fun o1 ⟨e1, k1⟩ => ?_)
  refine Runs.step (spec_mono (extend_spec o1 _ hw (by omega)) fun o2 ⟨e2, k2⟩ => ?_)
  refine Runs.step (spec_mono s3 fun k hk => Runs.step (spec_mono s4 fun i hi => ?_))
  refine Runs.step (spec_mono (from_spec zero _ (by simp only [Slice.length]; omega)) fun μ e => ?_)
  rw [← e1, ← e2, ← hk]
  exact end_runs hw named_fold.2 _ (by omega) hc h μ (by rw [e, hi]; exact hu.drop _) (by simp; omega) (hk ▸ lx) (hk ▸ ly) o2 (by omega)

theorem prove_runs {d f i} (zero : Slice fp.Fp) {u} (hd : Gives d f i) (hu : AreFp zero.val u) {n A w a st x} (hn : IsNumbers n a) (hA : IsPublic A st)
    (hs : IsSecret x w) (lu : u.length = 462) : Runs (relation.prove a st x zero d) (proveOf n A w u f i) (Sent f) := by
  have lz := hu.length
  have aW : relation.at.ROWS.val = 309 := by simp [relation.at.ROWS]
  unfold relation.prove proveOf
  refine Runs.step (spec_mono (entries_spec hw hn hA hs) ?_)
  rintro ⟨v, ok⟩ ⟨lv, h1, h2⟩
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ct.open_slice, Std.lift]
  rw [entriesOf_eq]
  by_cases c : Holds n A w
  swap
  · rw [if_neg c, if_neg (fun e => c (h1.1 e))]
    exact (spec_ok _).2 ⟨rfl, hd⟩
  rw [if_pos c, if_pos (h1.2 c)]
  have small := listed_small hn.2.2.2.1 hn.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1 c
  have ll := (listed_get n A w).1
  replace h2 := h2 c
  generalize listed n A w = V at *
  refine Runs.step (spec_mono (signed_spec' v lv (h2 ▸ small) _ rfl) fun x1 e1 => ?_)
  refine Runs.step (spec_mono (short_spec v lv (h2 ▸ small) _ rfl) fun sh ⟨e2, b2⟩ => ?_)
  rw [h2] at e1 e2
  refine Runs.step (spec_mono body_is fun k _ => ?_)
  have e1' : AreFp x1.val.deref.val (V.map Int.cast) := by rw [deref_val]; exact e1
  refine Runs.step (spec_mono (mask_spec hw _ zero e1' hu (by simp; omega) (alloc.vec.Vec.with_capacity U8 k)
    (by simp [alloc.vec.Vec.with_capacity]; omega)) fun o eo => ?_)
  replace eo : bytes o.val = masking (V.map Int.cast) u := eo
  have lo : o.val.length = 3090 := by rw [← bytes_length, eo, masking_length (by simp; omega)]; simp [ll]
  refine Runs.step (spec_mono (Pt.opening_spec hA o.deref (by simp [Short, lo])) fun fixed hf => ?_)
  rw [deref_val, eo] at hf
  refine Runs.step (spec_mono (from_spec zero _ (by simp only [Slice.length]; omega)) fun μ em => ?_)
  refine Runs.step (spec_mono proof_scale fun sc hsc => ?_)
  have ls : sh.val.val.length = 291 := by simpa [ints] using congrArg List.length e2
  have := draw_runs' hsc hw (by decide) hf sh.val.deref (by simp [ls]) (by rw [deref_val]; exact b2) μ (u := u.drop 309) (by rw [em, aW]; exact hu.drop _)
    (by simp; omega) hd
  rw [deref_val, e2] at this
  refine Runs.bind this ?_
  rintro ⟨r, d1⟩ ⟨_ | y, j⟩ - ⟨g1, g2⟩
  · obtain rfl : r = .Err .Own := g2
    show _ ⦃ r => Sent f r (.error .Own, j) ⦄
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact ⟨rfl, g1⟩
  obtain ⟨b, rfl, m1, m2, k3, k4, k5⟩ := g2
  dsimp only
  rw [tail_eq]
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  replace k5 : b.sums.length = 360 := k5
  have := Pt.proof_weights hw b.h b.sums.deref (by simp [Short, show b.sums.val.length = 360 from k5])
  rw [deref_val, m2, k3] at this
  refine Runs.bind this ?_
  rintro ⟨h, bs⟩ γ - ⟨j1, j2, j3⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (lift_spec hw x.kappa.to_slice (by simp)) fun κ eκ => ?_)
  rw [Array.val_to_slice, show ints x.kappa.val = List.ofFn w.κ from hs.2.2.2.2.1, List.map_ofFn] at eκ
  refine Runs.step (spec_mono (spread_spec x.twins) fun tw et => ?_)
  rw [hs.2.2.2.2.2.2.2.1] at et
  refine Runs.step (spec_mono masks_is fun k1 ek1 => ?_)
  refine Runs.step ?_
  step as ⟨k2, ek2⟩
  refine Runs.step (spec_mono (Pt.kat hw hu k2 459 (by omega) (by omega)) fun e he => ?_)
  refine Runs.step (spec_mono (Pt.claim_spec hw hn hA ((deref_val bs).symm ▸ j2 : AreK bs.deref.val γ.2) e1'
    ((deref_val κ.val).symm ▸ eκ : AreFp κ.val.deref.val (List.ofFn fun t => (w.κ t : Fp))) ((deref_val tw.val).symm ▸ et : AreFp tw.val.deref.val (bitsOf w.twins 13))
    he (by omega) (by simp; omega) List.length_ofFn (by simp [bitsOf])) fun cl ⟨q1, q2, q3⟩ => ?_)
  have := close_runs hw q1 q2 q3 h b k4 k5 zero hu lu o (by simp [lo])
  rw [show bytes h.val = γ.1 from j1] at this
  refine Runs.map this fun o2 z _ e2 => ?_
  step as ⟨o3, e3⟩
  exact ⟨show bytes o3.val = _ by rw [show o3.val = o2.val by rw [← deref_val o2, e3], e2, eo, m1, m2], g1⟩

omit hw
theorem sum_spec (bits : Slice U8) (row : alloc.vec.Vec I32) (m : Usize) (S : Finset ℕ) (hm : m.val < 2 ^ 20) (lb : m.val ≤ bits.length)
    (hb : ∀ b ∈ bits.val, b.val ≤ 1) (hr : ints row.val = (List.range m.val).map fun s => if s ∈ S then 1 else 0) (g : U32) (hg : g.val ≤ 1) :
    link.split_loop0_loop0 ⟨0#usize, m⟩ bits row g ⦃ r => r.val = g.val + ∑ s ∈ range m.val with s ∈ S, (nats bits.val)[s]! ⦄ := by
  have len : row.val.length = m.val := by simpa [ints] using congrArg List.length hr
  unfold link.split_loop0_loop0
  refine index_loop _ (fun k (r : U32) => r.val = g.val + ∑ s ∈ range k with s ∈ S, (nats bits.val)[s]! ∧ r.val ≤ 1 + k) _ _ _ _ (by simp) (by simpa using hg) ?_ ?_
  · rintro s it it' r hs e ⟨h, h'⟩
    have m1 : s.val < bits.val.length := by simp at lb; omega
    have v : (row.val[s.val]'(by omega)).val = if s.val ∈ S then 1 else 0 := by
      have := congrArg (·[s.val]?) hr
      simpa [ints, hs, len] using this
    simp only [link.split_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    have l1 : s.val < row.length := by simp only [alloc.vec.Vec.length]; omega
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have c : (IScalar.hcast .U32 x).val = if s.val ∈ S then 1 else 0 := by
      rw [IScalar.hcast_val_eq, hx, v]; split <;> simp
    have b : y.val ≤ 1 := hb y (hy ▸ List.getElem_mem _)
    have vy : (nats bits.val)[s.val]! = y.val := by rw [getElem!_pos _ _ (by simpa [nats] using m1), hy]; simp [nats]
    have t : (IScalar.hcast .U32 x &&& UScalar.cast .U32 y).val = if s.val ∈ S then y.val else 0 := by
      rw [UScalar.val_and, c, show (UScalar.cast .U32 y).val = y.val by simp]
      split
      · rw [Nat.one_and_eq_mod_two]; omega
      · simp
    have a : (core.num.U32.wrapping_add r (IScalar.hcast .U32 x &&& UScalar.cast .U32 y)).val = r.val + if s.val ∈ S then y.val else 0 := by
      rw [core.num.U32.wrapping_add_val_eq, t]; exact Nat.mod_eq_of_lt (by
        rw [Rust.Scalar.size_eq, show UScalarTy.U32.numBits = 32 from rfl]; split <;> omega)
    refine ⟨_, rfl, ?_, by rw [a]; split <;> omega⟩
    rw [a, h, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [sum_insert (by simp), vy]; omega
    · rfl
  · rintro it it' r e ⟨h, -⟩
    simp only [link.split_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem or_bit : ∀ x < 256, ∀ b < 2, ∀ k < 8, ∀ j < 8, (x ||| b <<< k % 256).testBit j = (x.testBit j || decide (j = k ∧ b = 1)) := by decide +kernel

include hw
theorem split_spec {S st} (hS : IsLink S st) {m : ℕ} (hm : m < 2 ^ 20) (bits : Slice U8) (lb : bits.length = m + 160) (hb : ∀ b ∈ bits.val, b.val ≤ 1) :
    link.split st bits ⦃ a h => let sum (t : ℕ) := (nats bits.val)[m + t]! + ∑ s ∈ picked S.tr S.party m t, (nats bits.val)[s]!
      bytes a.val.val = putBits (.replicate 160 1) ((List.range 160).map (sum · % 2)) ∧ a.val.length = 20 ∧
      AreFp h.val.val ((List.range 160).flatMap fun t => bitsOf (sum t / 2) (width m)) ⦄ := by
  have n := tests_count
  have := @usize_big
  unfold link.split link.split_loop0
  step as ⟨k, hk⟩
  obtain rfl : m = k.val := by simp at hk lb; omega
  obtain ⟨s1, -, -, -, -, b1, -⟩ := Pt.link_sizes hw k hm
  step with Pt.tests_new st.tr st.party k as ⟨ts, h0⟩
  rw [hS.1, hS.2.1] at h0
  step as ⟨row, hrow⟩
  step as ⟨q, hq⟩
  step as ⟨par, hpar⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with s1 as ⟨wd, hwd⟩
  have : link.TESTS.val * wd.val ≤ 160 * 20 := by rw [n]; omega
  step as ⟨cap, _⟩
  generalize eS : (fun t => (nats bits.val)[k.val + t]! + ∑ s ∈ picked S.tr S.party k.val t, (nats bits.val)[s]!) = sum
  have eS' : ∀ t, (nats bits.val)[k.val + t]! + ∑ s ∈ picked S.tr S.party k.val t, (nats bits.val)[s]! = sum t := fun t => congrFun eS t
  simp only [eS']
  refine index_loop _ (fun t (y : link.Tests × alloc.vec.Vec I32 × zeroize.Zeroizing (alloc.vec.Vec U8) × Kept) => Pt.Tested y.1 S.tr S.party k.val t ∧
    y.2.1.length = k.val ∧ y.2.2.1.val.length = 20 ∧ (∀ j < 20, ∀ b < 8, (y.2.2.1.val.val[j]!).val.testBit b = decide (8 * j + b < t ∧ sum (8 * j + b) % 2 = 1)) ∧
    AreFp y.2.2.2.val.val ((List.range t).flatMap fun t => bitsOf (sum t / 2) (width k.val))) _ _ _ _ (by simp)
    ⟨h0, by simp [hrow], by simp [hpar]; omega, fun j hj b _ => by rw [hpar, getElem!_pos _ _ (by simp; omega)]; simp, .nil⟩ ?_ ?_
  · rintro t it it' ⟨ts, row, par, hv⟩ ht e ⟨g1, g2, g3, g4, g5⟩
    rw [n] at ht
    dsimp only at g1 g2 g3 g4 g5
    obtain ⟨s0, back, e0, e1, e2⟩ := mut_vec row
    simp only [link.split_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, e0, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with Pt.tests_row g1 s0 (by simpa [e1] using g2) as ⟨ts', r, k1, k2⟩
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have bx : x.val ≤ 1 := hb x (hx ▸ List.getElem_mem _)
    have cx : (UScalar.cast .U32 x).val = x.val := by simp
    step with sum_spec bits (back r) k _ hm (by omega) hb (by rw [e2]; exact k2) (UScalar.cast .U32 x) (by omega) as ⟨sm, hsm⟩
    have vs : sm.val = sum t.val := by
      rw [hsm, cx, ← eS', getElem!_pos (nats bits.val) _ (by simp [nats] at lb ⊢; omega), hx]
      congr 1
      · simp [nats, hi]
      · exact sum_congr (by ext s; simp [picked]) fun _ _ => rfl
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    step as ⟨i6, e6⟩
    have l6 : i6.val < par.val.length := by omega
    step as ⟨old, bk, ho, hbk⟩
    step with s1 as ⟨w', hw'⟩
    have lf : ((List.range t.val).flatMap fun t => bitsOf (sum t / 2) (width k.val)).length = t.val * width k.val := by
      simp [List.length_flatMap, bitsOf]
    step with halves_spec w' (by omega) hv g5 (by rw [lf]; have := Nat.mul_le_mul ht.le b1; omega) sm as ⟨h2, k3⟩
    refine ⟨_, rfl, k1, by simpa [e2, ints] using congrArg List.length k2, by simp [hbk, g3], fun j hj b hb' => ?_, ?_⟩
    · have bit : (UScalar.cast .U8 sm &&& 1#u8).val = sum t.val % 2 := by
        rw [and_low (k := 1) rfl, UScalar.cast_val_eq, vs]; show _ % 2 ^ 8 % _ = _; omega
      show ((bk (old ||| i5)).val[j]!).val.testBit b = _
      rw [hbk, alloc.vec.Vec.set_val_eq]
      by_cases c : j = i6.val
      · subst c
        rw [getElem!_pos _ _ (by simpa using l6), List.getElem_set_self, UScalar.val_or, e5, bit, show U8.size = 256 by simp [U8.size, U8.numBits],
          or_bit _ old.hBounds _ (by omega) _ (by omega) _ hb', ho, ← getElem!_pos par.val.val, g4 _ hj _ hb', ← Bool.decide_or]
        refine decide_eq_decide.2 ⟨?_, fun ⟨a1, a2⟩ => ?_⟩
        · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
          · exact ⟨by omega, a2⟩
          · exact ⟨by omega, by rwa [show 8 * i6.val + b = t.val by omega]⟩
        · by_cases d : 8 * i6.val + b = t.val
          · exact .inr ⟨by omega, d ▸ a2⟩
          · exact .inl ⟨by omega, a2⟩
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, g4 _ hj _ hb']
        exact decide_eq_decide.2 (and_congr_left' (by omega))
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← vs]; rwa [hw'] at k3
  · rintro it it' ⟨ts, row, par, hv⟩ e ⟨-, -, g3, g4, g5⟩
    simp only [link.split_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [n] at g4 g5
    dsimp only at g3 g4 g5
    refine (spec_ok _).2 ⟨_, rfl, ((getBits_iff _ _ _).1 ?_).2.2, g3, g5⟩
    have l : (bytes par.val.val).length = 20 := by rw [bytes_length]; exact g3
    have lt := number_lt (bytes par.val.val)
    have s160 : (List.replicate 160 1).sum = 160 := by rw [List.sum_replicate]; rfl
    rw [getBits, if_pos ⟨by rw [l, s160], by rw [s160]; rw [l] at lt; exact lt.trans_le (by norm_num)⟩, List.length_replicate]
    refine congrArg some (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.1 hi
    rw [List.take_replicate, List.sum_replicate, min_eq_left hi.le, smul_eq_mul, mul_one,
      getElem!_pos (List.replicate 160 1) _ (by rwa [List.length_replicate]), List.getElem_replicate, pow_one]
    have b := Four.number_bit (bytes par.val.val) i
    have g := g4 (i / 8) (by omega) (i % 8) (by omega)
    rw [getElem!_pos par.val.val _ (by have : par.val.val.length = 20 := g3; omega), Nat.div_add_mod] at g
    rw [List.getD_eq_getElem _ _ (by omega), Nat.testBit_eq_decide_div_mod_eq] at b
    have := decide_eq_decide.1 (b.trans (by simpa [bytes] using g) : _ = decide (i < 160 ∧ sum i % 2 = 1))
    omega

theorem link_runs {d f i} (zero : Slice fp.Fp) {u} (hd : Gives d f i) (hu : AreFp zero.val u) {S st κ} {m : ℕ} (kappa : Std.Array I64 128#usize) (bits : Slice U8)
    (hm : m < 2 ^ 20) (hS : IsLink S st) (hk : IntsAre kappa.val κ) (bk : ∀ t, |κ t| < 2 ^ 20) (lb : bits.length = m + 160) (hb : ∀ b ∈ bits.val, b.val ≤ 1)
    (lu : u.length = sharings m) : Runs (link.prove st kappa bits zero d) (linkProve S m κ (nats bits.val) u f i) (Sent f) := by
  have lz := hu.length
  have n := tests_count
  have := hw.max
  unfold link.prove linkProve
  refine Runs.step ?_
  step as ⟨k, ek⟩
  obtain rfl : m = k.val := by simp at ek lb; omega
  obtain ⟨-, -, -, -, s5, b1, b2, b3⟩ := Pt.link_sizes hw k hm
  refine Runs.step (spec_mono (split_spec hw hS hm bits lb hb) ?_)
  rintro ⟨par, hv⟩ ⟨e1, l1, e2⟩
  dsimp only at e1 l1 e2 ⊢
  generalize putBits (.replicate 160 1) _ = PA at e1 ⊢
  have lh : ((List.range 160).flatMap fun t => bitsOf (((nats bits.val)[k.val + t]! + ∑ s ∈ picked S.tr S.party k.val t, (nats bits.val)[s]!) / 2)
      (width k.val)).length = 160 * width k.val := by
    simp only [List.length_flatMap, bitsOf, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  generalize (List.range 160).flatMap _ = H at e2 lh ⊢
  have lv := e2.length
  have su : sharings k.val = 160 * width k.val + 96 + 3 * (2 * levels k.val + 1) := rfl
  have tu : tested k.val = k.val + 160 + 160 * width k.val := rfl
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ct.open_slice, Std.lift]
  refine Runs.step (spec_mono (body_len_is hw k hm) fun c _ => ?_)
  refine Runs.step (spec_mono (extend_spec (alloc.vec.Vec.with_capacity U8 c) par.val hw (by rw [l1]; simp [alloc.vec.Vec.with_capacity])) fun o1 ⟨p1, q1⟩ => ?_)
  replace p1 : bytes o1.val = PA := p1.trans e1
  replace q1 : o1.length = 20 := q1.trans (by rw [l1]; simp [alloc.vec.Vec.with_capacity])
  have e2' : AreFp hv.val.deref.val H := by rw [deref_val]; exact e2
  refine Runs.step (spec_mono (mask_spec hw _ zero e2' hu (by omega) o1 (by omega)) fun o eo => ?_)
  have lp : PA.length = 20 := by rw [← p1, bytes_length]; exact q1
  rw [p1] at eo
  have lo : o.val.length = 20 + 10 * H.length := by rw [← bytes_length, eo, List.length_append, masking_length (by omega), lp]
  refine Runs.step ?_
  step as ⟨i2, f2⟩
  refine Runs.step ?_
  step as ⟨s2, g2, _⟩
  refine Runs.step ?_
  step as ⟨i3, f3⟩
  refine Runs.step ?_
  step as ⟨s3, g3, _⟩
  have v2 : bytes s2.val = PA := by rw [g2, List.slice, List.drop_zero, bytes_take, eo, show i2.val - 0 = PA.length by omega, List.take_left]
  have v3 : bytes s3.val = masking H u := by rw [g3, bytes_drop, eo, show i3.val = PA.length by omega, List.drop_left]
  refine Runs.step (spec_mono (Pt.link_opening_spec hS s2 s3 (by simp only [Short, Slice.length]; rw [← bytes_length, v2]; omega)
    (by simp only [Short, Slice.length]; rw [← bytes_length, v3, masking_length (by omega)]; omega)) fun fixed hf => ?_)
  rw [v2, v3] at hf
  have lw : hv.val.len.val = 160 * width k.val := by simp; omega
  refine Runs.step (spec_mono (from_spec zero _ (by simp only [Slice.length]; omega)) fun μ em => ?_)
  have := draw_runs' link_scale hw (by decide) hf kappa.to_slice (by simp) (by
    rw [Array.val_to_slice, show ints kappa.val = List.ofFn κ from hk]
    exact fun v hv => by obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv; exact (bk t).trans (by norm_num)) μ (u := u.drop (160 * width k.val))
    (by rw [em, lw]; exact hu.drop _) (by simp; omega) hd
  rw [Array.val_to_slice, show ints kappa.val = List.ofFn κ from hk] at this
  refine Runs.bind this ?_
  rintro ⟨r, d1⟩ ⟨_ | y, j⟩ - ⟨g1, g4⟩
  · obtain rfl : r = .Err .Own := g4
    show _ ⦃ r => Sent f r (.error .Own, j) ⦄
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact ⟨rfl, g1⟩
  obtain ⟨b, rfl, m1, m2, k3, k4, k5⟩ := g4
  dsimp only
  erw [tail_eq]
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  replace k5 : b.sums.length = 312 := k5
  have := Pt.link_weights hw k hm b.h b.sums.deref (by simp [Short, show b.sums.val.length = 312 from k5])
  rw [deref_val, m2, k3] at this
  refine Runs.bind this ?_
  rintro ⟨h, bs⟩ γ - ⟨j1, j2, j3⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (bits_spec' bits (by omega)) fun tw et => ?_)
  refine Runs.step (spec_mono s5 fun k1 ek1 => ?_)
  refine Runs.step ?_
  step as ⟨k2, ek2⟩
  refine Runs.step (spec_mono (Pt.kat hw hu k2 (sharings k.val - 3) (by omega) (by omega)) fun e he => ?_)
  have lt : ((nats bits.val).map (Nat.cast : ℕ → Fp)).length = k.val + 160 := by simpa [nats] using lb
  refine Runs.step (spec_mono (Pt.link_claim_spec hw k hm ((deref_val bs).symm ▸ j2 : AreK bs.deref.val γ.2)
    ((deref_val tw.val).symm ▸ et : AreFp tw.val.deref.val ((nats bits.val).map Nat.cast)) e2' he (by omega) (by omega)) fun cl q1 => ?_)
  have := link_close_runs hw k hm q1 (by simp [linkClaim, Claim.on, bitPlaces] at lt ⊢; omega) (by simp [linkClaim, Claim.on, bitPlaces] at lt ⊢; omega)
    h b k4 k5 zero hu lu o (by simp only [alloc.vec.Vec.length]; omega)
  rw [show bytes h.val = γ.1 from j1] at this
  refine Runs.map this fun o2 z _ e2 => ?_
  step as ⟨o3, e3⟩
  exact ⟨show bytes o3.val = _ by rw [show o3.val = o2.val by rw [← deref_val o2, e3], e2, eo, m1, m2], g1⟩

end Pr

theorem provers : Provers := fun hw _ _ _ zero _ hd hu => ⟨fun _ _ _ _ _ _ hn hA hs lu => Pr.prove_runs hw zero hd hu hn hA hs lu,
  fun _ _ _ kappa _ bits hm hS hk bk lb hb lu => Pr.link_runs hw zero hd hu kappa bits hm hS hk bk lb hb lu⟩

end Refine.PingoHelped.Dealt

import Refine.GlazeKeygen.Proof.Direct.Part
/-! # The first program, and the key check on its rests -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Sto (vget vmut sget aget bang_set)
open ControlFlow
open Blk

namespace Blk
theorem between (f : ℕ → ℕ) (x : ℕ) (h0 : f 0 ≤ x) : ∀ n, x < f n → ∃ w < n, f w ≤ x ∧ x < f (w + 1)
  | 0, h => absurd h (by omega)
  | n + 1, h => if c : x < f n then (between f x h0 n c).imp fun _ g => ⟨by omega, g.2⟩ else ⟨n, by omega, by omega, h⟩
/-- Each place lies in the part of one worker. -/
theorem some_part {count parts : ℕ} (hp : 1 ≤ parts) (B : ℕ → Prop) :
    (∃ w < parts, ∃ x, count * w / parts ≤ x ∧ x < count * (w + 1) / parts ∧ B x) ↔ ∃ x < count, B x := by
  refine ⟨fun ⟨w, hw, x, _, h, b⟩ => ⟨x, h.trans_le (Nat.div_le_of_le_mul ?_), b⟩, fun ⟨x, hx, b⟩ => ?_⟩
  · rw [mul_comm parts]; exact Nat.mul_le_mul_left _ hw
  · obtain ⟨w, hw, h⟩ := between (count * · / parts) x (by simp) parts (by rwa [Nat.mul_div_cancel _ hp])
    exact ⟨w, hw, x, h.1, h.2, b⟩
theorem item_eq {v : Vec Usize} {n : ℕ} (h : nats v.val = range n) : v.val.length = n ∧ ∀ w (hw : w < v.val.length), v.val[w].val = w := by
  have l : v.val.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨l, fun w hw => ?_⟩
  have := Pingo.Sto.nats_at h w (by simpa [l] using hw)
  rwa [getElem!_pos v.val w hw, List.getElem_range] at this
theorem fine_parts {k : Held} (F : Facts k.c) (hi : k.i < k.c.N) {n} (hn : 1 ≤ n) : (∃ w < n, ¬ k.Fine (k.upTo n w k.c.m)) ↔ ¬ k.Good := by
  rw [← fine_iff F.sizes.2.2.1 hi]
  have := cover k hn
  simp only [Held.Fine, ← this.mem_iff, List.mem_flatMap, List.mem_range]
  push Not
  exact ⟨fun ⟨w, hw, x, hx, b⟩ => ⟨x, ⟨w, hw, hx⟩, b⟩, fun ⟨x, ⟨w, hw, hx⟩, b⟩ => ⟨w, hw, x, hx, b⟩⟩
theorem tot_share {k : Held} {rows sets} (hc : classOf rows sets = some k.c) (hi : k.i < k.c.N) {S} (hS : S ⊆ Finset.range k.c.N) (h : k.i ∈ S)
    (hs : S.card ∈ k.c.sizes) (e) : tot k S.card (k.idle S) 0 k.levels e = k.share S e := by
  have F := facts hc
  obtain ⟨-, -, m1, -⟩ := Blk.polys_le F
  have : k.levels = (range (k.c.m - 1)).flatMap k.level ++ k.level (k.c.m - 1) := by
    rw [Held.levels, show k.c.m = k.c.m - 1 + 1 by omega, List.range_succ]; simp
  rw [this, tot_append, share_eq hc hi hS h hs, tot, tot, List.sum_eq_zero, zero_add]
  · refine congrArg _ (List.map_congr_left fun w hw => ?_)
    rw [weight, if_pos rfl, if_pos (by rw [(Alg.mem_level F.sizes.2.2.1 hw).2]; omega)]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
    rw [weight, if_pos rfl, if_neg (by rw [(Alg.mem_level F.sizes.2.2.1 hw).2]; simp at ha; omega), zero_mul]
theorem at_set {T : Type} [Inhabited T] (v : List (Std.Array T 256#usize)) (j c : Usize) (hj : j.val < v.length) (hc : c.val < 256) (z : T) (e : ℕ) :
    at' (v.set j.val (v[j.val].set c z)) e = if e = 256 * j.val + c.val then z else at' v e := by
  rw [← getElem!_pos v _ hj]
  exact (Pingo.Sto.cell_set v j c hj hc z _ _).trans (if_congr (by omega) rfl rfl)
theorem at_cell {T : Type} [Inhabited T] (v : List (Std.Array T 256#usize)) {j c : ℕ} (hc : c < 256) : at' v (256 * j + c) = (v[j]!).val[c]! := by
  rw [at', show (256 * j + c) / 256 = j by omega, show (256 * j + c) % 256 = c by omega]
variable [pingo.Keys]
theorem round_spec (x : Slice Ints) (Y : ℕ → ℤ) (h : ∀ e < 256 * x.length, (at' x.val e).val ≡ Y e [ZMOD 2 ^ 64] ∧ |Y e| < 2 ^ 62) : rests.round x ⦃ r =>
    r.length = x.length ∧ ∀ e < 256 * x.length, (at' r.val e).val = -((2 ^ 29 - Y e) / 2 ^ 30) ⦄ := by
  let I (n : ℕ) (r : Slice Ints) := r.length = x.length ∧ ∀ e < 256 * x.length,
    if e < n then (at' r.val e).val = -((2 ^ 29 - Y e) / 2 ^ 30) else at' r.val e = at' x.val e
  unfold rests.round rests.round_loop0
  refine index_loop _ (fun j r => I (256 * j) r) _ _ _ _ (by simp) ⟨rfl, fun _ _ => by simp⟩ ?_ ?_
  · rintro j it it' r hj e g
    have hj : j.val < x.length := by simpa using hj
    simp only [rests.round_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : rests.round_loop0_loop0 ⟨0#usize, 256#usize⟩ r j ⦃ s => I (256 * (j.val + 1)) s ⦄ := by
      unfold rests.round_loop0_loop0
      refine index_loop _ (fun c s => I (256 * j.val + c) s) _ _ _ _ (by simp) g ?_ ?_
      · rintro c it it' s hc e ⟨l, g⟩
        have hc : c.val < 256 := hc
        have ls : j.val < s.val.length := by simp at l hj; omega
        simp only [rests.round_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step with sget s j ls as ⟨a, ea⟩
        step with aget a c hc as ⟨u, eu⟩
        have p := g (256 * j.val + c.val) (by omega)
        rw [if_neg (lt_irrefl _), at_cell _ hc, ← ea, ← eu] at p
        have q := h (256 * j.val + c.val) (by omega)
        rw [← p] at q
        step with rounded_spec (IScalar.hcast .U64 u) _ (Int.ModEq.trans (by
          rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))]; exact Int.mod_modEq _ _) q.1) q.2 as ⟨z, ez⟩
        step as ⟨o, back, eo, eb⟩
        step as ⟨o', eo'⟩
        refine ⟨_, rfl, by simp [eb, ← l], fun t ht => ?_⟩
        rw [eb, eo', eo, Slice.set_val_eq, at_set _ _ _ ls hc]
        by_cases b : t = 256 * j.val + c.val
        · rw [if_pos (by omega), if_pos b, ez, b]
        · rw [if_neg b]; exact (if_congr (by omega) Iff.rfl.eq Iff.rfl.eq).mp (g t ht)
      · rintro it it' s e g
        simp only [rests.round_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    exact spec_bind this fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' r e g
    simp only [rests.round_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.1, fun e he => (if_pos (by simpa using he)).mp (g.2 e he)⟩
theorem settle_totals {t x n} {k : Held} (hx : IsClass x k.c) (hi : k.i < k.c.N) (h : Summed t k k.levels n) (hn : n ≤ 2 ^ 21) (s : Slice Ints)
    (hs : s.val = t.carried.val.val.drop k.c.polys) : rests.settle s ⦃ r => ∀ v : Vec Ints,
      v.val = t.carried.val.val.setSlice! k.c.polys r.val → IsTotals { t with carried := ⟨v⟩ } k ⦄ := by
  have l : t.carried.val.val.length = 2 * k.c.polys := h.carried.1
  have ls : s.length = k.c.polys := by simp [hs, l]; omega
  refine spec_mono (settle_spec s fun e he => ?_) fun r ⟨lr, hr⟩ v hv => h.settled hx hi hn v (by simp [hv, l]) fun e he => ?_
  · obtain ⟨-, a, b, -⟩ := h.carried.2 e (ls ▸ he)
    have : (n : ℤ) * q ≤ 2 ^ 21 * q := by gcongr; exact_mod_cast hn
    rw [hs, at_drop, abs_of_nonneg a]
    simp only [q] at this b ⊢; omega
  · have lr : r.val.length = k.c.polys := lr.trans ls
    rw [hv, at_put _ _ _ _ (by omega), at_put _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hr e (ls ▸ he), hs, at_drop]
    exact ⟨rfl, rfl⟩
theorem joined_spec {k : Held} {sets} (all : Vec (Z (Vec Ints) × rests.Totals)) (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 2 ^ 20) (U : ℕ → List ℕ)
    (h : List.Forall₂ (fun w z => Outs z.1.val.val k sets (fun _ => U w) ∧ Summed z.2 k (U w) 1) (range n) all.val) : rests.joined all ⦃ r =>
      ∃ z, r = .Ok z ∧ Outs z.1.val.val k sets (fun _ => (range n).flatMap U) ∧ Summed z.2 k ((range n).flatMap U) n ⦄ := by
  obtain ⟨l, g⟩ := List.forall₂_iff_get.1 h
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range] at l g
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold rests.joined rests.joined_loop
  have last : all.val.getLast? = some (all.val[n]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, show all.val.length - 1 = n by omega, List.getElem?_eq_getElem]
  simp only [alloc.vec.Vec.pop, last, bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, Pingo.branch_ok]
  generalize hv : alloc.vec.Vec.from all.val.dropLast _ = v
  have hv : v.val = all.val.dropLast := hv ▸ alloc.vec.Vec.from_val ..
  have lv : v.val.length = n := by simp [hv, ← l]
  refine spec_bind (index_loop _ (fun j (z : Z (Vec Ints) × rests.Totals) => Outs z.1.val.val k sets (fun _ => U n ++ (range j).flatMap U) ∧
    Summed z.2 k (U n ++ (range j).flatMap U) (j + 1)) (fun z => Outs z.1.val.val k sets (fun _ => U n ++ (range n).flatMap U) ∧
    Summed z.2 k (U n ++ (range n).flatMap U) (n + 1)) _ _ _ (by simp) (by simpa using g n (by omega) (by omega)) ?_ ?_) ?_
  · rintro j it it' ⟨z, t⟩ hj e ⟨g1, g2⟩
    have hj : j.val < n := by simpa [lv] using hj
    simp only [rests.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
      alloc.vec.Vec.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, deref_eq]
    have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v j = ok (all.val[j.val]'(by omega)) := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v j (by simpa [lv] using hj))
      rw [alloc.vec.Vec.index_slice_index, e1, e2]; simp [hv]
    obtain ⟨q1, q2⟩ := g j.val (by omega) (by omega)
    generalize all.val[j.val] = y at this q1 q2
    obtain ⟨z', t'⟩ := y
    simp only [this, bind_tc_ok, uncurry_apply_pair]
    step with add_long_spec z.val.slice z'.val.slice (g1.1.trans q1.1.symm).le as ⟨u, lu, hu⟩
    step with totals_add g2 q2 (by omega) as ⟨t2, ht⟩
    refine ⟨_, rfl, ⟨lu.trans g1.1, fun x hx e he => ?_⟩, by simpa [List.range_succ, List.flatMap_append] using ht⟩
    have : (x + 1) * k.c.polys ≤ 2 * sets.length * k.c.polys := Nat.mul_le_mul_right _ hx
    have lz : z.val.slice.length = 2 * sets.length * k.c.polys := g1.1
    rw [add_mul] at this
    have r := (bmod_mod _ 64).trans ((g1.2 x hx e he).add (q1.2 x hx e he))
    rw [← tot_append] at r
    have r := (hu (256 * (x * k.c.polys) + e) (by omega)).symm ▸ r
    simpa [List.range_succ, List.flatMap_append] using r
  · rintro it it' ⟨z, t⟩ e g
    simp only [rests.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using g⟩
  · rintro ⟨z, t⟩ ⟨g1, g2⟩
    have p : (U n ++ (range n).flatMap U).Perm ((range (n + 1)).flatMap U) := by
      simpa [List.range_succ, List.flatMap_append] using List.perm_append_comm
    exact (spec_ok _).2 ⟨_, rfl, g1.congr fun _ _ => p, g2.perm p⟩
end Blk

variable [pingo.Keys]
theorem passes_spec {x c} (h : IsClass x c) (size : Usize) (rest : Slice Ints) {f} (hr : Holds rest.val c.polys f) :
    rests.passes x size rest ⦃ b => (b = true ↔ c.Passes size.val f) ⦄ := by
  have F := h.facts
  have lr : x.rows.val.length = c.rows.length := by rw [h.rows.1, List.length_map]
  unfold rests.passes rests.passes_loop
  step with alloc.slice.Slice.to_vec_spec _ rest (fun y _ => clone_grid core.clone.CloneI64 y fun _ => rfl) as ⟨v, ev⟩
  have hv : Holds v.val c.polys f := by rw [ev] at hr; exact hr
  step with IsClass.scale h as ⟨d, ed⟩
  refine index_loop _ (fun n (b : Bool) => (b = true ↔ ∀ r ∈ c.rows.take n, r.1.signers.val = size.val →
    (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf c.polys f) c.D).isOk)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' b hn e g
    have hn : n.val < c.rows.length := by simpa [lr] using hn
    simp only [rests.passes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.rows n = ok c.rows[n.val].1 := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec x.rows n (by simpa [lr] using hn))
      rw [alloc.vec.Vec.index_slice_index, e1, e2]; simp [h.rows.1]
    obtain ⟨r1, r2, r3, -⟩ := F.rows _ (List.getElem_mem hn)
    simp only [get, bind_tc_ok, List.take_succ_eq_append_getElem hn, List.forall_mem_append, List.forall_mem_singleton, ← g]
    generalize c.rows[n.val] = r at r1 r2 r3
    split
    · rename_i s
      have s : r.1.signers.val = size.val := by rw [s]
      split
      · rename_i t
        obtain ⟨d', e', D, -⟩ := spec_imp_exists (Glaze.Wide.rowsHold.1 _ r1)
        obtain rfl : d' = r.2 := by rw [r2, ok.injEq] at e'; exact e'.symm
        have lv : v.val.length = c.polys := hv.1
        have fit : rests.fits r.1 ⟨v, d⟩ ⦃ y => (y = true ↔ (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf c.polys f) c.D).isOk) ⦄ := by
          unfold rests.fits
          rw [r2, bind_tc_ok]
          refine spec_bind ((Glaze.listedCheck.1.1 r.2 ⟨v, d⟩ (Glaze.listedCheck.2.2.1 _ _ (.inr r1) D).1).2.2 r.1) fun y hy => ?_
          have D1 := F.sizes.2.2.2.2.1
          have D2 := F.sizes.2.2.2.2.2.1
          rw [if_pos ⟨by rw [r3]; exact lv, D.format.1.symm, by simp only [ed]; omega⟩, Glaze.Listed.verdict, if_pos ⟨by
            show _ = (Mldsa.par (Glaze.setOf r.2.format)).l + (Mldsa.par (Glaze.setOf r.2.format)).k
            rw [D.format.1, r3]; exact lv, by simp only [ed]; omega, by simp only [ed]; omega⟩] at hy
          dsimp only at hy
          rw [ed, polysOf_iff.2 hv] at hy
          rw [← hy]
          rcases y with ⟨a, b⟩ | e <;> simp [core.result.Result.is_ok, Glaze.Listed.told, Except.isOk, Except.toBool]
        step with fit as ⟨y, hy⟩
        exact ⟨_, rfl, by simp [t, s, hy]⟩
      · rename_i t
        exact (spec_ok _).2 ⟨_, rfl, by simp [t]⟩
    · rename_i s
      have s : r.1.signers.val ≠ size.val := fun e => s (UScalar.eq_of_val_eq e)
      exact (spec_ok _).2 ⟨_, rfl, by simp [s]⟩
  · rintro it it' b e g
    simp only [rests.passes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lr])] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
variable (hw : Words64) {s k} (h : IsSource s k) {W} {I : Workers W} {w} (hI : Returns I w) (asked : Slice U32) (sets : List (Finset ℕ))
  (ha : nats asked.val = sets.map word) (hl : sets.length ≤ 2 ^ 30) (hs : ∀ S ∈ sets, S ⊆ Finset.range k.c.N ∧ k.i ∈ S ∧ S.card ∈ k.c.sizes)
  (hl2 : sets.length ≤ 2 ^ 31)
omit [pingo.Keys] in
include hw hl in
theorem IsDirect.get {d} (hd : IsDirect d k sets) (hp : k.c.polys ≤ 15) (n : Usize) (hn : n.val < sets.length) :
    d.share n ⦃ y => Holds y.val k.c.polys (k.share sets[n.val]!) ⦄ ∧ d.rest n ⦃ y => Holds y.val k.c.polys (k.rest sets[n.val]!) ⦄ := by
  have B := holds_iff.1 hd.sums
  have ep := hd.polys
  constructor
  · unfold rests.Direct.share
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with mul_ok hw 2#usize n (2 * n.val) rfl (by omega) as ⟨i, ei⟩
    step with mul_ok hw i d.polys (2 * n.val * k.c.polys) (by rw [ei, ep]) (small (by omega) (by omega)) as ⟨i1, e1⟩
    step with mul_ok hw 2#usize n (2 * n.val) rfl (by omega) as ⟨i2, e2⟩
    step with add_ok hw i2 1#usize (2 * n.val + 1) (by rw [e2]; rfl) (by omega) as ⟨i3, e3⟩
    step with mul_ok hw i3 d.polys ((2 * n.val + 1) * k.c.polys) (by rw [e3, ep]) (small (by omega) (by omega)) as ⟨i4, e4⟩
    have f := B.fits (a := 2 * n.val) (c := 1) (by omega)
    have ab : i1.val ≤ i4.val := by rw [e1, e4]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨y, ey⟩
    simpa [Holds] using one_iff.1 (B.sub _ 1 (by omega) e1 e4 ey)
  · unfold rests.Direct.rest
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with mul_ok hw 2#usize n (2 * n.val) rfl (by omega) as ⟨i, ei⟩
    step with add_ok hw i 1#usize (2 * n.val + 1) (by rw [ei]; rfl) (by omega) as ⟨i1, e1⟩
    step with mul_ok hw i1 d.polys ((2 * n.val + 1) * k.c.polys) (by rw [e1, ep]) (small (by omega) (by omega)) as ⟨i2, e2⟩
    step with mul_ok hw 2#usize n (2 * n.val) rfl (by omega) as ⟨i3, e3⟩
    step with add_ok hw i3 2#usize (2 * n.val + 1 + 1) (by rw [e3]; rfl) (by omega) as ⟨i4, e4⟩
    step with mul_ok hw i4 d.polys ((2 * n.val + 1 + 1) * k.c.polys) (by rw [e4, ep]) (small (by omega) (by omega)) as ⟨i5, e5⟩
    have f := B.fits (a := 2 * n.val + 1) (c := 1) (by omega)
    have ab : i2.val ≤ i5.val := by rw [e2, e5]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨y, ey⟩
    simpa [Holds, show (2 * n.val + 1) / 2 = n.val by omega] using one_iff.1 (B.sub _ 1 (by omega) e2 e5 ey)
omit [pingo.Keys] in
include h ha hs in
theorem asked_at (x : Usize) (hx : x.val < sets.length) : Slice.index_usize asked x ⦃ u => u.val = word sets[x.val]! ∧ pop u.val = sets[x.val]!.card ⦄ := by
  have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length ha
  refine spec_mono (sget asked x (by omega)) fun u eu => ?_
  have := Pingo.Sto.nats_at ha x.val (by simpa using hx)
  rw [List.getElem_map, ← getElem!_pos sets _ hx, ← eu] at this
  refine ⟨this, this ▸ pop_word ((hs _ (Pingo.Sto.bang_mem hx)).1.trans (Finset.range_subset_range.2 ?_))⟩
  have := h.cls.facts.sizes.2.2.1; omega
include hw h ha hl2 hs in
theorem asked_spec : rests.Asked.new s asked ⦃ r => ∃ y, r = .Ok y ∧ IsAsked y k sets ⦄ := by
  have F := h.cls.facts
  have := Pingo.Words64.max hw
  have N := F.sizes
  have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length ha
  have lz : s.class.sizes.val.length = k.c.sizes.length := by simpa [nats] using congrArg List.length h.cls.rows.2
  have place (z : Usize) (hz : z.val ∈ k.c.sizes) : rests.place s.class.sizes.slice z ⦃ r => ∃ u, r = .Ok u ∧ k.c.sizes[u.val]? = some z.val ⦄ := by
    unfold rests.place rests.place_loop
    refine span_scan stepsSize _ (fun n => z.val ∉ k.c.sizes.take n) _ _ _ (by simp) ?_ ?_
    · rintro n it it' - hn e g
      have hn : n.val < k.c.sizes.length := lz ▸ (show n.val < s.class.sizes.slice.val.length by simpa using hn)
      simp only [rests.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with sget s.class.sizes.slice n (lz ▸ hn) as ⟨u, eu⟩
      have eu : u.val = k.c.sizes[n.val] := eu ▸ Pingo.Sto.nats_at h.cls.rows.2 _ hn
      split
      · rename_i c; exact (spec_ok _).2 (.inr ⟨_, rfl, _, rfl, by rw [List.getElem?_eq_getElem hn, ← eu, c]⟩)
      · rename_i c
        refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
        rw [List.take_succ_eq_append_getElem hn, List.mem_append, List.mem_singleton, ← eu]
        exact fun d => d.elim g fun d => c (UScalar.eq_of_val_eq d.symm)
    · rintro it it' e g
      rw [List.take_of_length_le (by rw [← lz]; simp; rfl)] at g
      exact absurd hz g
  have places : rests.places s.class.sizes.slice asked ⦃ r => ∃ v, r = .Ok v ∧ v.length = sets.length ∧
      ∀ x < sets.length, k.c.sizes[(v.val[x]!).val]? = some sets[x]!.card ⦄ := by
    unfold rests.places rests.places_loop
    simp only [space_eq, Pingo.branch_ok, bind_tc_ok]
    refine span_loop stepsSize _ (fun n (v : Vec Usize) => v.val.length = n ∧ ∀ x < n, k.c.sizes[(v.val[x]!).val]? = some sets[x]!.card) _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
    · rintro n it it' v - hn e ⟨g1, g2⟩
      have hn : n.val < sets.length := by rw [← la]; simpa using hn
      simp only [rests.places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with asked_at h asked sets ha hs n hn as ⟨u, _, eu⟩
      step with size_spec as ⟨z, ez⟩
      step with place z (by rw [ez, eu]; exact (hs _ (Pingo.Sto.bang_mem hn)).2.2) as ⟨y, r, er, ey⟩
      simp only [er, Pingo.branch_ok, bind_tc_ok]
      step as ⟨v', ev⟩
      refine .inl ⟨_, rfl, by simp [ev, g1], fun x hx => ?_⟩
      rw [ev]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with c | rfl
      · rw [getElem!_pos (v.val ++ _) x (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val x (by omega)]; exact g2 x c
      · rw [getElem!_pos (v.val ++ _) _ (by simp; omega), List.getElem_append_right (by omega)]
        simpa [g1, ez, eu] using ey
    · rintro it it' v e g
      simp only [rests.places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [max_eq_right (by simp)] at g
      exact (spec_ok _).2 ⟨_, rfl, _, rfl, by simpa [la] using g⟩
  unfold rests.Asked.new rests.Asked.new_loop0 rests.Asked.new_loop1
  step with IsClass.n h.cls as ⟨i, ei⟩
  step as ⟨n, en⟩
  simp only [deref_eq, space_eq, Pingo.branch_ok, bind_tc_ok]
  step with places as ⟨v, r, er, v1, v2⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  refine spec_bind (index_loop _ (fun j (u : Vec U32) => nats u.val = (sets.take j).map k.idle) (fun u => nats u.val = sets.map k.idle) _ _ _ (by simp) rfl ?_ ?_) fun u hu => ?_
  · rintro j it it' u hj e g
    have hj : j.val < sets.length := by rw [← la]; simpa using hj
    have lu : u.val.length ≤ 2 ^ 31 := by have := congrArg List.length g; simp [nats] at this; omega
    simp only [rests.Asked.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with asked_at h asked sets ha hs j hj as ⟨z, ez, _⟩
    have one : (1#u32 <<< n : Result U32) ⦃ y => y.val = 2 ^ (k.c.N - 1) ⦄ := by
      step as ⟨y, ey⟩
      rw [ey, en, ei, Nat.shiftLeft_eq]
      exact (Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; exact (Nat.pow_lt_pow_right (by norm_num) (by omega : _ < 32)))).trans (by simp)
    obtain ⟨a, ea, va⟩ := spec_imp_exists one
    have pos : 1 ≤ a.val := va ▸ Nat.one_le_two_pow
    obtain ⟨b, eb, vb⟩ := spec_imp_exists (show (a - 1#u32 : Result U32) ⦃ y => y.val = 2 ^ (k.c.N - 1) - 1 ⦄ by step as ⟨y, ey⟩; omega)
    simp only [ea, eb, bind_tc_ok]
    step with without_spec N.2.2.1 h.i.2 s.i h.i.1 (hs _ (Pingo.Sto.bang_mem hj)).1 z b ez vb as ⟨c, ec⟩
    step as ⟨u', eu⟩
    refine ⟨_, rfl, ?_⟩
    rw [eu, List.take_succ_eq_append_getElem hj, List.map_append, ← g, ← getElem!_pos sets _ hj]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, ec]
  · rintro it it' u e g
    simp only [rests.Asked.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [la])] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  let T (z : ℕ) := (range k.c.m).map fun a => (range (min a (k.c.N - z) + 1)).map (k.c.W z a)
  refine spec_bind (index_loop _ (fun j (t : Vec (Vec (Vec I64))) => t.val.map (·.val.map (ints ·.val)) = (k.c.sizes.take j).map T)
    (fun t => t.val.map (·.val.map (ints ·.val)) = k.c.sizes.map T) _ _ _ (by simp) rfl ?_ ?_) fun t ht => ?_
  · rintro j it it' t hj e g
    have hj : j.val < k.c.sizes.length := by rw [← lz]; simpa using hj
    have lt : t.val.length ≤ 9 := by have := congrArg List.length g; have := F.listed.2.2.1; simp at *; omega
    simp only [rests.Asked.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Pingo.Sto.uget s.class.sizes j (lz ▸ hj) as ⟨z, ez⟩
    have ez : z.val = k.c.sizes[j.val] := ez ▸ Pingo.Sto.nats_at h.cls.rows.2 _ hj
    step with IsClass.table h.cls z (ez ▸ List.getElem_mem hj) as ⟨a, ea⟩
    step as ⟨t', et⟩
    exact ⟨_, rfl, by rw [et, List.take_succ_eq_append_getElem hj, List.map_append, List.map_append, g, ← ez]; simp [ea, T]⟩
  · rintro it it' t e g
    simp only [rests.Asked.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lz])] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine (spec_ok _).2 ⟨_, rfl, hu, v1, fun x hx => ?_⟩
  have := congrArg (·[(v.val[x]!).val]?) ht
  simp only [List.getElem?_map, v2 x hx, Option.map_some] at this
  exact Option.map_eq_some_iff.1 this
include hw h hI ha hs hl2 in
theorem summed_spec (seeds : Slice U8) (hd : Seeded seeds.val k) : rests.summed I s seeds asked w ⦃ r => if k.Good then
    ∃ z n, r = .Ok z ∧ n ≤ 2 ^ 20 ∧ Outs z.1.val.val k sets (fun _ => k.levels) ∧ Summed z.2 k k.levels n else r = .Err .Own ⦄ := by
  have F := h.cls.facts
  unfold rests.summed rests.summed_loop
  refine spec_bind hI fun i _ => ?_
  step with pass_count_spec h.cls i as ⟨n, n1, n2⟩
  step with plan_new hw h n ⟨n1, n2⟩ as ⟨p, hp, ep⟩
  step with asked_spec hw h asked sets ha hs hl2 as ⟨y, r, er, hy⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  step with numbers_spec as ⟨items, ei⟩
  obtain ⟨li, gi⟩ := item_eq ei
  let U (w : ℕ) := k.upTo p.parts.val w k.c.m
  refine spec_bind (each_loop _ (rests.direct_part s seeds p y) core.default.DefaultUsize _ rfl items
    (fun w z => Outs z.1.val.val k sets (fun _ => U w) ∧ Summed z.2 k (U w) 1) (fun w => ¬ k.Fine (U w)) .Own
    (fun _ _ _ _ _ _ e => by simp only [rests.summed_loop.body, e, bind_tc_ok, uncurry_apply_pair])
    (fun _ _ _ _ _ e => by simp only [rests.summed_loop.body, e, bind_tc_ok, uncurry_apply_pair]) fun w hw' => ?_) ?_
  · have := part_done hw h hp seeds hd hy hl2 hs items.val[w] (by rw [gi]; omega)
    rw [gi] at this
    exact spec_mono this fun r g => by convert g
  rintro ⟨all, refused⟩ g
  simp only [uncurry_apply_pair, li, fine_parts F h.i.2 hp.parts.1, U] at g ⊢
  by_cases c : k.Good
  swap
  · rw [if_pos c] at g
    simp only [g, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  rw [if_neg (not_not.2 c)] at g
  simp only [g.1, c, if_true, bind_tc_ok, Pingo.branch_ok]
  have cv := cover k hp.parts.1
  exact spec_mono (joined_spec all _ hp.parts _ g.2) fun r ⟨z, er, o1, o2⟩ => ⟨z, _, er, hp.parts.2, o1.congr fun _ _ => cv, o2.perm cv⟩
include hw h hs hl2 in
theorem ended_spec (count : Usize) (hc : count.val = sets.length) (v : Z (Vec Ints)) (t : rests.Totals) {n} (hn : n ≤ 2 ^ 20)
    (o1 : Outs v.val.val k sets fun _ => k.levels) (sm : Summed t k k.levels n) : rests.ended s count v t ⦃ d => IsDirect d k sets ⦄ := by
  obtain ⟨p1, p2, m1, m2⟩ := Blk.polys_le h.cls.facts
  unfold rests.ended
  step with IsClass.polys h.cls as ⟨polys, epol⟩
  simp only [bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  let R (n t e : ℕ) (y : I64) := if t % 2 = 1 ∧ t / 2 < n then y.val = k.rest sets[t / 2]! e else
    y.val ≡ tot k sets[t / 2]!.card (k.idle sets[t / 2]!) (t % 2) k.levels e [ZMOD 2 ^ 64]
  have : rests.ended_loop ⟨0#usize, count⟩ v polys ⦃ u => Blocks (R sets.length) u.val.val k.c.polys (2 * sets.length) ⦄ := by
    unfold rests.ended_loop
    refine index_loop _ (fun n (u : Z (Vec Ints)) => Blocks (R n) u.val.val k.c.polys (2 * sets.length)) _ _ _ _ (by simp)
      (o1.imp fun _ _ _ _ _ g => (if_neg (by simp)).mpr g) ?_ ?_
    · rintro x it it' u hx e B
      have hx : x.val < sets.length := by rw [← hc]; simpa using hx
      simp only [rests.ended_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with mul_ok hw 2#usize x (2 * x.val) rfl (by omega) as ⟨i, ei⟩
      step with add_ok hw i 1#usize (2 * x.val + 1) (by rw [ei]; rfl) (by omega) as ⟨i1, e1⟩
      step with mul_ok hw i1 polys ((2 * x.val + 1) * k.c.polys) (by rw [e1, epol]) (small (by omega) (by omega)) as ⟨i2, e2⟩
      step with mul_ok hw 2#usize x (2 * x.val) rfl (by omega) as ⟨i3, e3⟩
      step with add_ok hw i3 2#usize (2 * x.val + 1 + 1) (by rw [e3]; rfl) (by omega) as ⟨i4, e4⟩
      step with mul_ok hw i4 polys ((2 * x.val + 1 + 1) * k.c.polys) (by rw [e4, epol]) (small (by omega) (by omega)) as ⟨i5, e5⟩
      have f := B.fits (a := 2 * x.val + 1) (c := 1) (by omega)
      have ab : i2.val ≤ i5.val := by rw [e2, e5]; exact Nat.mul_le_mul_right _ (by omega)
      step as ⟨a, back, a1, _, a3⟩
      have one := one_iff.1 (B.sub _ 1 (by omega) e2 e5 a1)
      have q1 : (2 * x.val + 1) / 2 = x.val := by omega
      have q2 : (2 * x.val + 1) % 2 = 1 := by omega
      simp only [R, add_zero, q1, q2, lt_irrefl, and_false, if_false] at one
      have ly : a.length = k.c.polys := one.1
      obtain ⟨s1, s2, s3⟩ := hs _ (Pingo.Sto.bang_mem hx)
      step with round_spec a (fun e => k.under sets[x.val]!.card (k.idle sets[x.val]!) (k.val · e) k.levels) (fun e he =>
        ⟨one.2 e (ly ▸ he), (under_lt h.cls.listed h.i.2 s1 s2 s3 e).trans (by norm_num)⟩) as ⟨b, lb, vb⟩
      refine ⟨_, rfl, ?_⟩
      dsimp only
      rw [a3, put_val]
      refine B.put (S := fun _ e (y : I64) => y.val = k.rest sets[x.val]! e) _ 1 (by omega) (one_iff.2 ⟨lb.trans ly, fun e he => ?_⟩) e2
        (fun y hy e _ z g => ?_) fun y _ o e _ z g => (if_congr (by omega) Iff.rfl.eq Iff.rfl.eq).mp g
      · rw [vb e (ly ▸ he), rest_eq h.cls.listed h.i.2 s1 s2 s3]
      · obtain rfl : y = 0 := by omega
        simpa only [R, add_zero, q1, q2, Nat.lt_succ_self, and_self, if_true] using g
    · rintro it it' u e B
      simp only [rests.ended_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa only [hc] using B⟩
  step with this as ⟨u, hu⟩
  have lc : t.carried.val.length = 2 * k.c.polys := sm.carried.1
  step as ⟨a, back, a1, _, a3⟩
  step with settle_totals h.cls h.i.2 sm (by omega) a (epol ▸ a1) as ⟨b, hb⟩
  refine ⟨hb _ (epol ▸ a3 b), epol, holds_iff.2 (hu.imp fun x hx e he z g => ?_)⟩
  obtain ⟨s1, s2, s3⟩ := hs _ (Pingo.Sto.bang_mem (show x / 2 < sets.length by omega))
  split
  · rename_i c
    have g := (if_neg (by omega)).mp g
    rw [c, tot_share h.cls.listed h.i.2 s1 s2 s3] at g
    exact exact64 g ((share_lt h.cls.listed h.i.2 s1 s2 s3 e).trans (by norm_num))
  · exact (if_pos (by omega)).mp g
include hw h hI ha hs hl2 in
theorem once_spec (seeds : Slice U8) (hd : Seeded seeds.val k) : rests.once I s seeds asked w ⦃ r =>
    if k.Good then ∃ d, r = .Ok d ∧ IsDirect d k sets else r = .Err .Own ⦄ := by
  have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length ha
  unfold rests.once
  refine spec_bind (summed_spec hw h hI asked sets ha hs hl2 seeds hd) fun r hr => ?_
  by_cases c : k.Good
  swap
  · rw [if_neg c] at hr
    simp only [hr, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  rw [if_pos c] at hr
  obtain ⟨⟨v, t⟩, n, rfl, hn, o1, o2⟩ := hr
  simp only [c, if_true, Pingo.branch_ok, bind_tc_ok]
  step with ended_spec hw h sets hs hl2 asked.len (by simp [la]) v t hn o1 o2 as ⟨d, hd⟩
  exact ⟨_, rfl, hd⟩
omit [pingo.Keys] in
theorem holds_inj {v u : List Ints} {n f} (a : Holds v n f) (b : Holds u n f) : v = u := by
  refine List.ext_getElem (a.1.trans b.1.symm) fun j h1 h2 => Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun c c1 c2 => ?_)
  have c3 : c < 256 := by simpa using c1
  have lt : 256 * j + c < 256 * n := by have := a.1; omega
  have := (a.2 _ lt).trans (b.2 _ lt).symm
  rw [at', at', show (256 * j + c) / 256 = j by omega, show (256 * j + c) % 256 = c by omega, getElem!_pos v j h1, getElem!_pos u j h2,
    getElem!_pos _ c c1, getElem!_pos _ c c2] at this
  exact IScalar.eq_of_val_eq this
theorem equal_spec (a b : Slice Ints) (l : a.length = b.length) : rests.equal a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  have u (p q : I64) : p = q ↔ p.bv = q.bv := ⟨congrArg _, fun e => by cases p; cases q; cases e; rfl⟩
  unfold rests.equal rests.equal_loop0
  have : loop (fun (x : Span × I64) => rests.equal_loop0.body a b x.1 x.2) (⟨0#usize, a.len⟩, 0#i64) ⦃ d => (d = 0#i64 ↔ a.val = b.val) ⦄ := by
    refine index_loop _ (fun n d => (d = 0#i64 ↔ ∀ j < n, a.val[j]? = b.val[j]?)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' d hj e q
      have ja : j.val < a.val.length := by simpa using hj
      have jb : j.val < b.val.length := by simp at l; omega
      simp only [rests.equal_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      have : rests.equal_loop0_loop0 ⟨0#usize, 256#usize⟩ a b d j ⦃ d' => (d' = 0#i64 ↔ d = 0#i64 ∧ a.val[j.val] = b.val[j.val]) ⦄ := by
        unfold rests.equal_loop0_loop0
        refine index_loop _ (fun n d' => (d' = 0#i64 ↔ d = 0#i64 ∧ ∀ c < n, (a.val[j.val]).val[c]? = (b.val[j.val]).val[c]?)) _ _ _ _ (by simp) (by simp) ?_ ?_
        · rintro c it it' d' hc e q
          have hc : c.val < 256 := by simpa using hc
          simp only [rests.equal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
          step as ⟨x, ex⟩
          step as ⟨x', ex'⟩
          step as ⟨y, ey⟩
          step as ⟨y', ey'⟩
          subst ex ey
          refine ⟨_, rfl, ?_⟩
          rw [Nat.forall_lt_succ_right, ← and_assoc, ← q, List.getElem?_eq_getElem (by simpa using hc), List.getElem?_eq_getElem (by simpa using hc),
            ← ex', ← ey', Option.some_inj, u, u d', u x']
          exact BitVec.or_eq_zero_iff.trans (and_congr_right' BitVec.xor_eq_zero_iff)
        · rintro it it' d' e q
          simp only [rests.equal_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
          refine ⟨_, rfl, q.trans (and_congr_right' ⟨fun g => Aeneas.Std.Array.ext _ _ (List.ext_getElem? fun c => ?_), fun g c _ => by rw [g]⟩)⟩
          by_cases o : c < 256
          · exact g c (by simpa using o)
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      step with this as ⟨d', hd'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hd', Nat.forall_lt_succ_right, ← q, List.getElem?_eq_getElem ja, List.getElem?_eq_getElem jb, Option.some_inj]
    · rintro it it' d e q
      simp only [rests.equal_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, q.trans ⟨fun g => List.ext_getElem? fun j => ?_, fun g j _ => by rw [g]⟩⟩
      by_cases o : j < a.val.length
      · exact g j (by simpa using o)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp at l; omega)]
  step with this as ⟨d, hd⟩
  simp [ct.open, core.hint.black_box, hd]
include hw h hI ha hl hs
/-- Both halves hold the same values, before the rounding and after it, so both tests pass. -/
theorem direct_spec (seeds : Slice U8) (hd : Seeded seeds.val k) : rests.direct I s seeds asked w ⦃ r =>
    if k.Good then ∃ d, r = .Ok d ∧ IsDirect d k sets else r = .Err .Own ⦄ := by
  have := Pingo.Words64.max hw
  have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length ha
  unfold rests.direct
  step with mul_ok hw 2#usize asked.len (2 * sets.length) (by simp [la]) (by omega) as ⟨i, ei⟩
  simp only [space_eq, Pingo.branch_ok, bind_tc_ok]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ asked (by simp)) fun v1 e1 => ?_
  refine spec_bind (extend_spec' _ (fun _ => rfl) v1 asked (by rw [e1]; simp [la]; omega)) fun v2 e2 => ?_
  have ev : nats v2.deref.val = (sets ++ sets).map word := by rw [deref_val, e2, e1, List.map_append, ← ha]; simp [nats]
  have hs2 : ∀ S ∈ sets ++ sets, S ⊆ Finset.range k.c.N ∧ k.i ∈ S ∧ S.card ∈ k.c.sizes := fun S m => hs S (by simpa using m)
  refine spec_bind (summed_spec hw h hI v2.deref (sets ++ sets) ev hs2 (by simp; omega) seeds hd) fun r hr => ?_
  by_cases c : k.Good
  swap
  · rw [if_neg c] at hr
    simp only [hr, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  rw [if_pos c] at hr
  obtain ⟨⟨y, t⟩, n, rfl, hn, o1, o2⟩ := hr
  have wrap (a : I64) {z : ℤ} (g : a.val ≡ z [ZMOD 2 ^ 64]) : a.val = (z + 2 ^ 63) % 2 ^ 64 - 2 ^ 63 := by
    have b : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := a.hBounds
    unfold Int.ModEq at g
    omega
  have A : Blocks (fun x e (a : I64) => a.val ≡ tot k (sets ++ sets)[x / 2]!.card (k.idle (sets ++ sets)[x / 2]!) (x % 2) k.levels e [ZMOD 2 ^ 64])
    y.val.val k.c.polys (2 * (sets ++ sets).length) := o1
  rw [List.length_append] at A
  have ly : y.val.val.length = 2 * (2 * sets.length * k.c.polys) := A.1.trans (by ring)
  let G (x e : ℕ) : ℤ := (tot k sets[x / 2]!.card (k.idle sets[x / 2]!) (x % 2) k.levels e + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
  have low : Holds (y.val.val.take (2 * sets.length * k.c.polys)) (2 * sets.length * k.c.polys) (stack k.c.polys G) := by
    refine holds_iff.2 ((A.sub 0 (2 * sets.length) (by omega) (i := 0) (j := 2 * sets.length * k.c.polys) (by simp) (by simp)
      (by simp [List.slice])).imp fun x hx e _ a g => wrap a ?_)
    rwa [zero_add, getElem!_pos (sets ++ sets) _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos sets _ (by omega)] at g
  have high : Holds (y.val.val.drop (2 * sets.length * k.c.polys)) (2 * sets.length * k.c.polys) (stack k.c.polys G) := by
    refine holds_iff.2 ((A.sub (2 * sets.length) (2 * sets.length) (by omega) (i := 2 * sets.length * k.c.polys)
      (j := 2 * (2 * sets.length * k.c.polys)) rfl (by ring) (by rw [List.slice, List.take_of_length_le (by simp; omega)])).imp fun x hx e _ a g => wrap a ?_)
    rwa [show (2 * sets.length + x) % 2 = x % 2 by omega, show (2 * sets.length + x) / 2 = sets.length + x / 2 by omega,
      getElem!_pos (sets ++ sets) _ (by simp; omega), List.getElem_append_right (by omega), ← getElem!_pos sets _ (by omega),
      Nat.add_sub_cancel_left] at g
  simp only [c, if_true, Pingo.branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  step as ⟨half, eh⟩
  have eh : half.val = 2 * sets.length * k.c.polys := by rw [eh]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ly]; omega
  step as ⟨s1, e3, _⟩
  step as ⟨s2, e4, _⟩
  have e3 : s1.val = y.val.val.take (2 * sets.length * k.c.polys) := by rw [e3, eh]; simp [List.slice]
  rw [eh] at e4
  step with equal_spec s1 s2 (by simp only [Slice.length, e3, e4, low.1, high.1]) as ⟨b, hb⟩
  rw [if_pos (hb.2 (by rw [e3, e4]; exact holds_inj low high))]
  step with ended_spec hw h (sets ++ sets) hs2 (by simp; omega) v2.len (by simp [e2, e1, la]) y t hn o1 o2 as ⟨d, hd⟩
  have B := holds_iff.1 hd.sums
  rw [List.length_append] at B
  have lv : d.sums.val.val.length = 2 * (2 * sets.length * k.c.polys) := B.1.trans (by ring)
  let F (x : ℕ) := if x % 2 = 0 then k.share sets[x / 2]! else k.rest sets[x / 2]!
  have one : Holds (d.sums.val.val.take (2 * sets.length * k.c.polys)) (2 * sets.length * k.c.polys) (stack k.c.polys F) := by
    refine holds_iff.2 ((B.sub 0 (2 * sets.length) (by omega) (i := 0) (j := 2 * sets.length * k.c.polys) (by simp) (by simp)
      (by simp [List.slice])).imp fun x hx e _ t g => ?_)
    rwa [zero_add, getElem!_pos (sets ++ sets) _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos sets _ (by omega)] at g
  have two : Holds (d.sums.val.val.drop (2 * sets.length * k.c.polys)) (2 * sets.length * k.c.polys) (stack k.c.polys F) := by
    refine holds_iff.2 ((B.sub (2 * sets.length) (2 * sets.length) (by omega) (i := 2 * sets.length * k.c.polys)
      (j := 2 * (2 * sets.length * k.c.polys)) rfl (by ring) (by rw [List.slice, List.take_of_length_le (by simp; omega)])).imp fun x hx e _ t g => ?_)
    rwa [show (2 * sets.length + x) % 2 = x % 2 by omega, show (2 * sets.length + x) / 2 = sets.length + x / 2 by omega,
      getElem!_pos (sets ++ sets) _ (by simp; omega), List.getElem_append_right (by omega), ← getElem!_pos sets _ (by omega),
      Nat.add_sub_cancel_left] at g
  step as ⟨s1, e3, _⟩
  step as ⟨s2, e4, _⟩
  have e3 : s1.val = d.sums.val.val.take (2 * sets.length * k.c.polys) := by rw [e3, eh]; simp [List.slice]
  rw [eh] at e4
  step with equal_spec s1 s2 (by simp only [Slice.length, e3, e4, one.1, two.1]) as ⟨b, hb⟩
  rw [if_pos (hb.2 (by rw [e3, e4]; exact holds_inj one two))]
  step as ⟨v, ev⟩
  exact ⟨_, rfl, hd.totals, hd.polys, by dsimp only; rw [ev, eh]; exact one⟩
theorem check_spec {d} (hd : IsDirect d k sets) : rests.check I s.class asked d w ⦃ r =>
    r = if ∀ S ∈ sets, k.c.Passes S.card (k.rest S) then .Ok () else .Err .Own ⦄ := by
  have F := h.cls.facts
  have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length ha
  let B (x : ℕ) := ¬ k.c.Passes sets[x]!.card (k.rest sets[x]!)
  have part (a b : Usize) (hb : b.val ≤ sets.length) : rests.check_part s.class asked d (a, b) ⦃ r =>
      if ∃ x, a.val ≤ x ∧ x < b.val ∧ B x then r = .Err .Own else r = .Ok () ⦄ := by
    unfold rests.check_part rests.check_part_loop
    refine span_scan stepsSize _ (fun n => ∀ x, a.val ≤ x → x < n → ¬ B x) _ _ _ (fun _ _ _ => by omega) ?_ ?_
    · rintro n it it' h1 h2 e g
      simp only [rests.check_part_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with asked_at h asked sets ha hs n (by omega) as ⟨u, _, eu⟩
      step with size_spec as ⟨z, ez⟩
      step with (IsDirect.get hw sets hl hd (Blk.polys_le F).2.1 n (by omega)).2 as ⟨y, hy⟩
      step with passes_spec h.cls z y hy as ⟨c, hc⟩
      rw [ez, eu] at hc
      split
      · rename_i t
        exact (spec_ok _).2 (.inl ⟨rfl, fun x x1 x2 => (Nat.lt_succ_iff_lt_or_eq.1 x2).elim (g x x1) fun e => e ▸ not_not.2 (hc.1 t)⟩)
      · rename_i t
        exact (spec_ok _).2 (.inr ⟨_, rfl, (if_pos ⟨_, h1, h2, mt hc.2 t⟩).mpr rfl⟩)
    · rintro it it' e g
      simp only [rests.check_part_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, (if_neg fun ⟨x, x1, x2, b⟩ => g x x1 (by omega) b).mpr rfl⟩
  unfold rests.check rests.check_loop
  refine spec_bind hI fun i _ => ?_
  step with parts_spec i as ⟨n, n1, n2⟩
  step with numbers_spec as ⟨items, ei⟩
  obtain ⟨li, gi⟩ := item_eq ei
  refine spec_bind (each_loop _ (fun w => do let p ← rests.part asked.len w n; rests.check_part s.class asked d p) core.default.DefaultUsize _ rfl items
    (fun _ _ => True) (fun w => ∃ x, sets.length * w / n.val ≤ x ∧ x < sets.length * (w + 1) / n.val ∧ B x) .Own
    (fun _ _ _ _ _ _ e => by simp only [rests.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, bind_assoc])
    (fun _ _ _ _ _ e => by simp only [rests.check_loop.body, e, bind_tc_ok, uncurry_apply_pair]) fun w hw' => ?_) ?_
  · have ln : asked.len.val = sets.length := by simpa using la
    refine spec_bind (part_spec hw asked.len items.val[w] n (by omega) (by rw [gi]; omega) n2) ?_
    rintro ⟨a, b⟩ ⟨ea, eb, -, hb⟩
    rw [gi, ln] at ea eb
    refine spec_mono (part a b (ln ▸ hb)) fun r hr => ?_
    rw [ea, eb] at hr
    split <;> rename_i c
    · rwa [if_pos c] at hr
    · exact ⟨_, by rwa [if_neg c] at hr, trivial⟩
  rintro ⟨all, refused⟩ g
  have : (∃ x < sets.length, B x) ↔ ¬ ∀ S ∈ sets, k.c.Passes S.card (k.rest S) := by
    rw [List.forall_mem_iff_forall_getElem]
    push Not
    exact ⟨fun ⟨x, hx, b⟩ => ⟨x, hx, by rwa [← getElem!_pos sets x hx]⟩, fun ⟨x, hx, b⟩ => ⟨x, hx, by rwa [← getElem!_pos sets x hx] at b⟩⟩
  simp only [uncurry_apply_pair, li, some_part n1, this] at g ⊢
  split at g <;> rename_i c
  · simp only [g, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  · simp only [g.1, bind_tc_ok, Pingo.branch_ok, spec_ok]
    rw [if_pos (not_not.1 c)]

end Refine.GlazeKeygen

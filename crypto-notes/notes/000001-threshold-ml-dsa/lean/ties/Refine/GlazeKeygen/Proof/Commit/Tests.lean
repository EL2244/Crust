import Refine.GlazeKeygen.Proof.Begin
/-! # The tests on coins and roots, and the values agree -/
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
open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_done run_ends run_map branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Refine.Pingo.Kg (cut_slice same_list hashed_length digest64_spec finish_spec)
open Refine.Pingo.Nm (full_index)
open ControlFlow

/-- The run holds its class, its party and the roots of its pairs. -/
structure Rooted (x : run.KeyGen) (r : Run) : Prop where
  setup : IsSetup x.s r.s ∧ r.k.c = r.s.c
  i : x.i.val = r.k.i ∧ r.k.i < r.k.c.N
  roots : strs x.roots.val.val = r.k.others.map r.pairRoot
namespace Rooted
variable {x r} (h : Rooted x r)
include h
theorem cls : IsClass x.s.class r.k.c := h.setup.2 ▸ h.setup.1.cls
theorem facts : Facts r.k.c := h.cls.facts
theorem size : 5 < r.k.c.N ∧ r.k.c.N ≤ 25 := by have := h.facts.sizes; omega
theorem others : r.k.others = (range (r.k.c.N - 1)).map (other r.k.i) := others_eq h.size.2 h.i.2
theorem count : r.k.others.length = r.k.c.N - 1 := by simp [h.others]
theorem «at» {a : ℕ} (ha : a < r.k.c.N - 1) : r.k.others[a]'(h.count ▸ ha) = other r.k.i a := by simp [h.others]
theorem root {a : ℕ} (ha : a < r.k.c.N - 1) : (strs x.roots.val.val)[a]? = some (r.pairRoot (other r.k.i a)) := by
  rw [h.roots, List.getElem?_map, List.getElem?_eq_getElem (h.count ▸ ha), h.at ha]; rfl
theorem upTo {a : ℕ} (ha : a < r.k.c.N - 1) : r.k.others.take (a + 1) = r.k.others.take a ++ [other r.k.i a] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (h.count ▸ ha), h.at ha]; rfl
end Rooted
theorem root_at {v : Vec Digest} {a : Usize} {b} (h : (strs v.val)[a.val]? = some b) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Digest) v a ⦃ y => bytes y.val = b ⦄ := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
  have l' : a.val < v.val.length := by simpa [strs] using l
  step as ⟨y, hy⟩
  rw [hy, ← e]; simp [strs]
variable [pingo.Keys]

theorem coins_open_spec {x r} (h : Rooted x r) (ll : text x.listed = r.listed ∧ r.listed.length = 64 * r.k.c.N) (coins : Slice U8)
    (lc : coins.val.length = 64 * r.k.c.N) : x.coins_open coins ⦃ b => (b = true ↔ ∀ j < r.k.c.N,
      hashed "glaze/key-coin" (r.s.did ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice r.listed 64 j) ⦄ := by
  have n := h.size
  have l : x.listed.val.length = 64 * r.k.c.N := by rw [← bytes_length, ← ll.2, ← ll.1, text]
  unfold run.KeyGen.coins_open run.KeyGen.coins_open_loop
  refine spec_bind h.cls.n fun N hN => ?_
  refine span_scan stepsSize _ (fun n => ∀ j < n, hashed "glaze/key-coin" (r.s.did ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice r.listed 64 j)
    _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [hN] at hj
    simp only [run.KeyGen.coins_open_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with number_spec j as ⟨w, ew⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, _⟩
    refine spec_bind (hash_spec "glaze/key-coin" _ (labels _ (by decide)) _) fun y hy => ?_
    step with digest64_spec hy as ⟨d, hd⟩
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    step as ⟨c', hc'⟩
    step as ⟨u, hu, _⟩
    have ed : bytes d.val = hashed "glaze/key-coin" (r.s.did ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 := by
      rw [hd, ← cut_slice _ 64 j.val _ _ ha (by omega : c.val = _), ← ht]; simp [h.setup.1.did, ew]
    rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_list, ed, hu, cut_slice _ 64 j.val _ _ ha' (by omega), show bytes x.listed.val = r.listed from ll.1]
    by_cases g : hashed "glaze/key-coin" (r.s.did ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 = slice r.listed 64 j.val
    · rw [decide_eq_true g]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, g⟩⟩)
    · rw [decide_eq_false g]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
      exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false Bool.false_ne_true fun c => g (c _ hj)⟩)
  · rintro it it' e p
    simp only [run.KeyGen.coins_open_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hN] using p⟩
theorem roots_agree_spec {x r} (h : Rooted x r) (hs : bytes x.sid.val = r.k.sid) (hl : links x.sent.val = r.sent ∧ r.sent.length = r.k.c.N - 1)
    (m : Slice U8) (lm : m.val.length = 32 * r.k.others.length) : x.roots_agree m ⦃ b =>
      (b = true ↔ bytes m.val = (r.k.others.zip r.sent).flatMap fun y => r.same y.1 r.k.i y.1 y.2) ⦄ := by
  have n := h.size
  have lo := h.count
  have l2 : x.sent.val.length = r.k.c.N - 1 := by rw [← hl.2, ← hl.1]; simp [links]
  rw [Pingo.Kg.flat_slice _ (fun y : ℕ × Bytes × Bytes => r.same y.1 r.k.i y.1 y.2) (fun _ => hashed_length ..) _ (by simp [lm, hl.2, lo])]
  unfold run.KeyGen.roots_agree run.KeyGen.roots_agree_loop
  refine spec_bind h.cls.n fun N hN => ?_
  step as ⟨M, hM⟩
  refine span_scan stepsSize _ (fun n => ∀ a (h : a < (r.k.others.zip r.sent).length), a < n → r.same (r.k.others.zip r.sent)[a].1 r.k.i
    (r.k.others.zip r.sent)[a].1 (r.k.others.zip r.sent)[a].2 = slice (bytes m.val) 32 a) _ _ _ (by simp) ?_ ?_
  · rintro a it it' - hn e p
    have hn : a.val < r.k.c.N - 1 := by omega
    simp only [run.KeyGen.roots_agree_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_index]
    step with other_spec x a (by omega) as ⟨j, hj⟩
    rw [h.i.1] at hj
    step as ⟨y, hy⟩
    refine spec_bind (same_of_spec (x := x) hs _ j.val r.k.i j.val (by simp [nats, h.i.1]) a (hj ▸ h.root hn) y) fun u hu => ?_
    step with secret_spec hu 32#usize as ⟨z, hz⟩
    step as ⟨c0, h0⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, lt⟩
    step with same_spec z.val.to_slice t (by simp [lt]; omega) as ⟨s, hs⟩
    have zl : a.val < (r.k.others.zip r.sent).length := by simp [hl.2]; omega
    have ez : (r.k.others.zip r.sent)[a.val] = (j.val, text y.1, bytes y.2.val.val) := by
      rw [List.getElem_zip, h.at hn, hj]; simp [← hl.1, links, hy, text]
    rw [to_slice_val, hz, ht, cut_slice _ 32 a.val _ _ h0 (by omega)] at hs
    by_cases g : s = true
    · rw [if_pos g]
      refine (spec_ok _).2 (.inl ⟨rfl, fun k hk hl => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with g' | rfl
      · exact p k hk g'
      · rw [ez]; exact hs.1 g
    · rw [if_neg g]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun c => g (hs.2 (by have := c _ zl; rwa [ez] at this))⟩)
  · rintro it it' e p
    simp only [run.KeyGen.roots_agree_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simp only [true_iff]; exact fun a ha => p a ha (by simp [hl.2] at ha ⊢; omega)⟩
theorem agree_spec (x : run.KeyGen) (r : Run) (hs : bytes x.salt.val = r.k.salt) (u v : Usize) (j : ℕ) (n : Usize)
    (hr : (strs x.roots.val.val)[n.val]? = some (r.pairRoot j)) (sums : Slice Short)
    (hw : Glaze.Listed.signed 4 (sums.val.flatMap (ints ·.val)) = r.k.c.words (r.k.common j)) :
    x.agree (Array.make 2#usize [u, v]) n sums ⦃ z => bytes z.val.val = r.agree u.val v.val j ⦄ := by
  unfold run.KeyGen.agree
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨a, ha⟩
  step with number_spec a as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with number_spec c as ⟨d, hd⟩
  refine spec_bind (by simpa only [alloc.vec.Vec.index_slice_index] using root_at hr) fun y hy => ?_
  refine spec_bind (hash_spec "glaze/key-agree" _ (labels _ (by decide)) _) fun s hs' => ?_
  step with absorb_sums_spec hs' sums as ⟨t, ht⟩
  refine spec_mono (secret_spec ht _) fun z hz => ?_
  rw [hz, hw, Run.agree]
  simp [hs, hb, hd, hy, ha, hc, Array.make]
theorem waiting_spec (x : run.KeyGen) (hl : x.roots.val.val.length ≤ 25) : x.waiting ⦃ z =>
    bytes z.val.val = hashed "glaze/key-guard" ((strs x.roots.val.val).flatten ++ text x.seeds.val ++ text x.entries.val) 32 ⦄ := by
  unfold run.KeyGen.waiting core.slice.SliceArray.as_flattened
  have l : (x.roots.val.deref.val.flatMap (·.val)).length ≤ Usize.max := by
    rw [Pingo.Sto.flat_len _ _ 64 (by simp), deref_val]; have := usize_big; omega
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, dif_pos l]
  refine spec_bind (hash_spec "glaze/key-guard" _ (labels _ (by decide)) _) fun s hs => ?_
  refine spec_mono (secret_spec hs _) fun z hz => ?_
  rw [hz]
  simp [text, strs, bytes, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem commit_loop_spec (hw : Words64) {x r} (h : Rooted x r) (hs : bytes x.salt.val = r.k.salt) (he : x.expected.val.val = []) {t} (ht : IsTotals t r.k)
    (n polys : Usize) (hn : n.val = r.k.c.N - 1) (hp : polys.val = r.k.c.polys) (out : Vec U8) (lo : out.val.length = 64) :
    run.KeyGen.commit_loop ⟨0#usize, n⟩ x.s.class.list x.s.class.rows x.s.class.sizes x.s.class.levels x.s.class.centre x.s.did x.s.few x.s.proof
      x.s.keys x.i x.round x.kem x.run x.signer x.held x.seeds x.sent x.roots x.own x.listed x.sid x.salt x.rho x.expected x.entries x.opening x.guard
      t.common out polys ⦃ z o => text z.val = (r.k.others.flatMap fun j => r.agree j r.k.i j) ∧
        text o = text out ++ r.k.others.flatMap fun j => r.agree r.k.i j j ⦄ := by
  have sz := h.size
  have mx := Pingo.Words64.max hw
  have pl : r.k.c.polys ≤ 15 := by have := h.facts.sizes; unfold Class.polys; omega
  obtain ⟨lc, tw⟩ := totals_words ht h.i.2
  have lc : t.common.val.val.length = r.k.c.N * r.k.c.polys := lc
  unfold run.KeyGen.commit_loop
  refine index_loop _ (fun a (s : Z (Vec U8) × Vec U8) => text s.1.val = ((r.k.others.take a).flatMap fun j => r.agree j r.k.i j) ∧
    text s.2 = text out ++ (r.k.others.take a).flatMap (fun j => r.agree r.k.i j j) ∧ s.1.val.val.length = 32 * a ∧ s.2.val.length = 64 + 32 * a)
    _ _ _ _ (by simp) ⟨by simp [text, he, bytes], by simp, by simp [he], by simp [lo]⟩ ?_ ?_
  · rintro a it it' ⟨z, o⟩ ha e ⟨p1, p2, p3, p4⟩
    rw [hn] at ha
    dsimp only at p1 p2 p3 p4
    simp only [run.KeyGen.commit_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_index,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with other_spec { x with expected := z } a (by omega) as ⟨j, hj⟩
    rw [show ({ x with expected := z } : run.KeyGen).i = x.i from rfl, h.i.1] at hj
    have b1 : (a.val + 1) * polys.val ≤ r.k.c.N * r.k.c.polys := hp ▸ Nat.mul_le_mul_right _ (by omega)
    have b2 : r.k.c.N * r.k.c.polys ≤ 25 * 15 := Nat.mul_le_mul sz.2 pl
    have b3 : (a.val + 1) * polys.val = a.val * polys.val + polys.val := by ring
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e4] at e5
    step as ⟨sums, es, _⟩
    have ws : Glaze.Listed.signed 4 (sums.val.flatMap (ints ·.val)) = r.k.c.words (r.k.common j.val) := by
      have := tw a.val (by omega)
      rw [getElem!_pos _ _ (by rw [others_length h.i.2]; omega), List.getElem_append_left (h.count ▸ ha), h.at ha, ← hj] at this
      rw [← this, es, List.slice, e3, e5, b3, hp, Nat.add_sub_cancel_left]
    step with agree_spec { x with expected := z } r hs x.i j j.val a (hj ▸ h.root ha) sums ws as ⟨u, hu⟩
    step as ⟨o1, eo⟩
    step with agree_spec { x with expected := z } r hs j x.i j.val a (hj ▸ h.root ha) sums ws as ⟨v, hv⟩
    step as ⟨z1, ez⟩
    refine ⟨_, rfl, ?_, ?_, by simp [ez, p3]; omega, by simp [eo, p4]; omega⟩
    · rw [h.upTo ha, List.flatMap_append, ← p1, ← hj]; simp [text, ez, hv, h.i.1]
    · rw [h.upTo ha, List.flatMap_append, ← List.append_assoc, ← p2, ← hj]; simp [text, eo, hu, h.i.1]
  · rintro it it' ⟨z, o⟩ e ⟨p1, p2, -⟩
    simp only [run.KeyGen.commit_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by rw [h.count]; omega)] at p1 p2
    exact ⟨_, rfl, p1, p2⟩

end Refine.GlazeKeygen

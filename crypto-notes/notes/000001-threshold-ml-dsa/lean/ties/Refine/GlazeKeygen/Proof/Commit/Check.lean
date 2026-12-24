import Refine.GlazeKeygen.Proof.Commit.Part
import Refine.GlazeKeygen.Proof.All
/-! # (G5) and the second draw -/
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

theorem flat_holds {ty} {v : List (Std.Array (IScalar ty) 256#usize)} {n f} (h : Holds v n f) : v.flatMap (ints ·.val) = (range (256 * n)).map f := by
  have e (a : Std.Array (IScalar ty) 256#usize) : (ints a.val).length = 256 := by simp
  have l : (v.flatMap (ints ·.val)).length = 256 * n := by rw [Pingo.Sto.flat_len _ _ 256 e, h.1, mul_comm]
  refine List.ext_getElem (by simp only [l, List.length_map, List.length_range]) fun i h1 _ => ?_
  have hi : i < 256 * n := l ▸ h1
  have m : i % 256 < 256 := Nat.mod_lt _ (by decide)
  have lj : i / 256 < v.length := by rw [h.1]; omega
  have := congrArg (·[i % 256]?) (slice_flat (fun a : Std.Array (IScalar ty) 256#usize => ints a.val) 256 v (i / 256) lj fun a _ => e a)
  simp only [List.getElem?_take_of_lt m, List.getElem?_drop, Nat.div_add_mod] at this
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by rw [e]; exact m), Option.some_inj] at this
  rw [this, List.getElem_map, List.getElem_range, ← h.2 i hi, at', list_at _ _ lj, list_at _ _ (by simpa using m)]
  simp [ints]
theorem serves_mine {c : Class} (h : Facts c) (hn : c.sets ≠ []) (i : ℕ) (S : Finset ℕ) :
    c.Serves S ∧ i ∈ S ↔ S ∈ (c.mine i).map (Run.members c.N) ∧ i < c.N := by
  simp only [Class.Serves, if_neg hn, Class.mine, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, d⟩
    exact ⟨⟨_, ⟨b, (testBit_word ..).2 d⟩, (members_word a).1⟩, Finset.mem_range.1 (a d)⟩
  · rintro ⟨⟨w, ⟨a, b⟩, rfl⟩, d⟩
    exact ⟨⟨Finset.filter_subset .., by rwa [word_members (h.listed.2.2.2.2 w a).1]⟩, mem_members.2 ⟨d, b⟩⟩
variable [pingo.Keys]

theorem empty_spec {x c} (h : IsClass x c) : ∃ s b, glaze.list.List.impl.sets x.list = ok s ∧ core.slice.Slice.is_empty s = ok b ∧ (b = true ↔ c.sets = []) :=
  ⟨_, _, rfl, rfl, by rw [← h.names.2]; simp [nats]⟩
theorem drawn_any (salt : Digest) (i : Usize) (s : Slice Short) : glaze_keygen.drawn salt i s ⦃ r => bytes r.val.val =
    hashed "glaze/key-drawn" (bytes salt.val ++ two i.val ++ Glaze.Listed.signed 4 (s.val.flatMap (ints ·.val))) 32 ⦄ := by
  unfold glaze_keygen.drawn
  simp only [lift, bind_tc_ok]
  step with number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "glaze/key-drawn" _ (labels _ (by decide)) _) fun x hx => ?_
  step with absorb_sums_spec hx s as ⟨y, hy⟩
  refine spec_mono (secret_spec hy _) fun r hr => ?_
  rw [hr]; simp [ha]
theorem digest_of_spec {x r} (h : Rooted x r) (hs : bytes x.salt.val = r.k.salt) {t} (ht : IsTotals t r.k) : x.digest_of t ⦃ z => text z.val = r.k.drawn ⦄ := by
  unfold run.KeyGen.digest_of
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  step with drawn_spec ht h.i.2 x.salt hs x.i h.i.1 _ (deref_val _) as ⟨z, hz⟩
  step as ⟨v, hv⟩
  simp [text, hv, hz]
section
variable (hw : Words64) {x r} (h : Rooted x r) (hd : bytes x.sid.val = r.k.sid) (hs : bytes x.salt.val = r.k.salt) (he : Seeded x.seeds.val.val r.k)
include hw h hd hs he
theorem again_spec (hg : r.k.Good) {t} (ht : IsTotals t r.k) (common : Slice Short) (hc : common.val = t.common.val.val) : x.again common ⦃ o => o = .Ok () ⦄ := by
  have sz := h.size
  have F := h.facts
  obtain ⟨lc, tw⟩ := totals_words ht h.i.2
  have lc : common.val.length = r.k.c.N * r.k.c.polys := hc ▸ lc
  have b : r.k.c.N * r.k.c.polys = (r.k.c.N - 1) * r.k.c.polys + r.k.c.polys := by rw [← Nat.succ_mul]; congr 1; omega
  unfold run.KeyGen.again
  refine spec_bind (source_spec h.cls x.sid x.salt x.i hd hs h.i.1 h.i.2) fun src ⟨h1, _⟩ => ?_
  refine spec_bind h.cls.polys fun p hp => ?_
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 (Array.repeat 256#usize 0#i32) fun _ _ => rfl)
  refine spec_bind (room_spec _ _ p _ e) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (scratch_spec h1) ?_
  rintro _ ⟨y, rfl, hy⟩
  simp only [branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    uncurry_apply_pair, alloc.vec.Vec.deref_mut, full_index]
  have m : 0 < r.k.c.m := by unfold Class.m; omega
  have lv : v.val.slice.length = r.k.c.polys := by show v.val.val.length = _; rw [hv, List.length_replicate, hp]
  refine spec_bind (draw_spec hw h1 _ (by rwa [deref_val]) 0#usize m (Array.make 1#usize [0#u32]).to_slice (by simp [nats, Held.level, lex, Array.make])
    (by simp) y hy v.val.slice (by simp [lv])) ?_
  rintro ⟨good, _, out⟩ ⟨-, lo, g1, g2⟩
  have z : nats (Array.make 1#usize [0#u32]).to_slice.val = [0] := by simp [nats, Array.make]
  rw [z] at g1 g2
  have own := (grp_pair sz.2 h.i.2 (p := 0) (by omega)).2
  obtain rfl : good = true := g1.2 fun w hw' => by
    rw [List.mem_singleton.1 hw', own]
    exact hg _ (by simp only [Held.groups, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, Finset.mem_range, Finset.mem_singleton,
      Finset.card_singleton, true_and]; exact ⟨h.i.2, m⟩)
  have ho : Holds out.val r.k.c.polys (r.k.value {r.k.i}) := ⟨lo.trans lv, fun e he => by simpa [Held.val, own] using g2 rfl 0 (by simp) e he⟩
  simp only [uncurry_apply_pair]
  have l1 : out.val.length = r.k.c.polys := ho.1
  refine spec_bind (Usize.sub_spec (x := common.len) (by show out.val.length ≤ common.val.length; omega)) fun i3 e3 => ?_
  have e3 : i3.val = (r.k.c.N - 1) * r.k.c.polys := by
    have : i3.val = common.val.length - out.val.length := e3.1
    omega
  step as ⟨last, el, _⟩
  refine spec_bind (drawn_any _ _ _) fun u hu => ?_
  refine spec_bind (drawn_any _ _ _) fun w hw' => ?_
  step with same_spec u.val.to_slice w.val.to_slice (by simp) as ⟨q', hq⟩
  have := tw (r.k.c.N - 1) (by omega)
  rw [list_at _ _ (by rw [others_length h.i.2]; omega), List.getElem_append_right (by rw [h.count]), ← hc, List.take_of_length_le (by simp; omega)] at this
  rw [if_pos (hq.2 ?_)]
  · exact (spec_ok _).2 rfl
  · rw [to_slice_val, to_slice_val, hu, hw', el, e3, this, deref_val]
    show hashed _ (_ ++ Glaze.Listed.signed 4 (out.val.flatMap _)) _ = _
    rw [flat_holds ho]; simp [Class.words, Held.common]
theorem check_does {W} {I : Workers W} {w} (hI : Returns I w) : x.check I w ⦃ o =>
    if r.k.Checked then ∃ e t, o = .Ok (e, t) ∧ text e.val = r.entries ∧ IsTotals t r.k else o = .Err .Own ⦄ := by
  have mx := Pingo.Words64.max hw
  have F := h.facts
  have pl := polys_within F
  have sd : Seeded x.seeds.val.deref.val r.k := by rwa [deref_val]
  obtain ⟨s, b, e1, e2, hb⟩ := empty_spec h.cls
  unfold run.KeyGen.check
  refine spec_bind (source_spec h.cls x.sid x.salt x.i hd hs h.i.1 h.i.2) fun src ⟨h1, h2⟩ => ?_
  simp only [e1, e2, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  by_cases em : r.k.c.sets = []
  · rw [if_neg (not_not.2 (hb.2 em))]
    have ck : r.k.Checked ↔ r.k.Good ∧ ∀ S ⊆ Finset.range r.k.c.N, r.k.i ∈ S → S.card ∈ r.k.c.sizes → r.k.c.Passes S.card (r.k.rest S) := by
      simp only [Held.Checked, Class.Serves, if_pos em]
      exact and_congr_right' ⟨fun a S b c d => a S ⟨b, d⟩ c, fun a S b c => a S b.1 c b.2⟩
    have en : r.entries = r.k.drawn := if_pos em
    refine spec_bind h.cls.own_count fun n _ => ?_
    split
    · refine spec_bind (all_spec hw h1 hI _ sd) fun o ho => ?_
      by_cases g : r.k.Good
      swap
      · rw [if_neg g] at ho; subst ho
        simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by rw [if_neg fun c => g c.1])
      rw [if_pos g] at ho
      obtain ⟨a, rfl, ha⟩ := ho
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (h2 ▸ all_check hw h1 hI ha) ?_
      rintro _ rfl
      split
      · rename_i c
        simp only [branch_ok, bind_tc_ok]
        step with digest_of_spec h hs ha.totals as ⟨z, hz⟩
        rw [if_pos (ck.2 ⟨g, c⟩)]; exact ⟨_, _, rfl, hz.trans en.symm, ha.totals⟩
      · rename_i c
        simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by rw [if_neg fun d => c (ck.1 d).2])
    · refine spec_bind (h.cls.all_sets hw x.i (h.i.1 ▸ h.i.2)) ?_
      rintro asked ⟨sets, s1, s2, s3⟩
      rw [h.i.1] at s3
      have s1' : nats asked.deref.val = sets.map word := by rwa [deref_val]
      refine spec_bind (once_spec hw h1 hI _ sets s1' (fun S => (s3 S).1) (by omega) _ sd) fun o ho => ?_
      by_cases g : r.k.Good
      swap
      · rw [if_neg g] at ho; subst ho
        simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by rw [if_neg fun c => g c.1])
      rw [if_pos g] at ho
      obtain ⟨a, rfl, ha⟩ := ho
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (h2 ▸ check_spec hw h1 hI _ sets s1' s2 (fun S => (s3 S).1) ha) ?_
      rintro _ rfl
      split
      · rename_i c
        simp only [branch_ok, bind_tc_ok]
        step with digest_of_spec h hs ha.totals as ⟨z, hz⟩
        rw [if_pos (ck.2 ⟨g, fun S a b d => c S ((s3 S).2 ⟨a, b, d⟩)⟩)]; exact ⟨_, _, rfl, hz.trans en.symm, ha.totals⟩
      · rename_i c
        simp only [branch_err, bind_tc_ok, residual_err]
        exact (spec_ok _).2 (by rw [if_neg fun d => c fun S m => (ck.1 d).2 S ((s3 S).1 m).1 ((s3 S).1 m).2.1 ((s3 S).1 m).2.2])
  · rw [if_pos fun c => em (hb.1 c)]
    refine spec_bind (h.cls.own_sets x.i (h.i.1 ▸ h.i.2)) fun asked s0 => ?_
    rw [h.i.1] at s0
    obtain ⟨sets, es⟩ : ∃ s, s = (r.k.c.mine r.k.i).map (Run.members r.k.c.N) := ⟨_, rfl⟩
    have sv (S) : S ∈ sets ↔ r.k.c.Serves S ∧ r.k.i ∈ S := by rw [serves_mine F em, es]; simp [h.i.2]
    have s1 : nats asked.deref.val = sets.map word := by
      rw [deref_val, s0, es, List.map_map]
      exact (List.map_id _).symm.trans (List.map_congr_left fun a ha => (word_members (F.listed.2.2.2.2 a (List.mem_filter.1 ha).1).1).symm)
    have ls : sets.length ≤ 2 ^ 25 := by rw [es, List.length_map]; exact (List.length_filter_le ..).trans F.counts.2.2.1
    have la : asked.val.length = sets.length := by simpa [nats] using congrArg List.length s1
    have s3 (S) (m : S ∈ sets) : S ⊆ Finset.range r.k.c.N ∧ r.k.i ∈ S ∧ S.card ∈ r.k.c.sizes := by
      refine ⟨((sv S).1 m).1.1, ((sv S).1 m).2, ?_⟩
      rw [es] at m
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      exact (F.listed.2.2.2.2 a (List.mem_filter.1 ha).1).2
    refine spec_bind (direct_spec hw h1 hI _ sets s1 (by omega) s3 _ sd) fun o ho => ?_
    by_cases g : r.k.Good
    swap
    · rw [if_neg g] at ho; subst ho
      simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by rw [if_neg fun c => g c.1])
    rw [if_pos g] at ho
    obtain ⟨a, rfl, ha⟩ := ho
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (h2 ▸ check_spec hw h1 hI _ sets s1 (by omega) s3 ha) ?_
    rintro _ rfl
    split
    swap
    · rename_i c
      simp only [branch_err, bind_tc_ok, residual_err]
      exact (spec_ok _).2 (by rw [if_neg fun d => c fun S m => d.2 S ((sv S).1 m).1 ((sv S).1 m).2])
    rename_i c
    have ck : r.k.Checked := ⟨g, fun S a b => c S ((sv S).2 ⟨a, b⟩)⟩
    simp only [branch_ok, bind_tc_ok, if_pos ck]
    have pk : store.PACKED.val = 736 := by simp [store.PACKED]
    step as ⟨i0, e0⟩
    refine spec_bind h.cls.polys fun p hp => ?_
    have b0 : i0.val * p.val ≤ 1472 * 15 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i2, e2'⟩
    have b1 : i2.val * asked.val.length ≤ 1472 * 15 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i4, e4⟩
    refine spec_bind (space_spec U8 i4) ?_
    rintro _ ⟨v, rfl, hv⟩
    simp only [branch_ok, bind_tc_ok]
    let part (S : Finset ℕ) := pack r.k.c.polys (r.k.share S ·) ++ pack r.k.c.polys (r.k.rest S ·)
    have : run.KeyGen.check_loop ⟨0#usize, asked.len⟩ a ⟨v⟩ ⦃ z => text z.val = sets.flatMap part ⦄ := by
      unfold run.KeyGen.check_loop
      refine index_loop _ (fun n (z : Z (Vec U8)) => text z.val = (sets.take n).flatMap part ∧ z.val.val.length ≤ 1472 * 15 * n) _ _ _ _ (by simp)
        ⟨by simp [text, hv, bytes], by simp [hv]⟩ ?_ ?_
      · rintro n it it' z hn e ⟨p1, p2⟩
        have hn : n.val < sets.length := by simpa [la] using hn
        obtain ⟨g1, g2⟩ := ha.get hw sets (by omega) pl.2.1 n hn
        obtain ⟨a1, a2, a3⟩ := s3 _ (Pingo.Sto.bang_mem hn)
        have bd := (bounds _ _ r.k h.cls.listed h.i.2).2.2 _ a1 a2 a3
        simp only [run.KeyGen.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        step with g1 as ⟨y1, hy1⟩
        step with pack_long_spec hw y1 hy1 (fun e _ => (bd e).1.trans (by norm_num)) z.val (by simp; omega) as ⟨o1, eo1⟩
        have l1 : o1.val.length = z.val.val.length + 736 * r.k.c.polys := by simpa [text, pack_length] using congrArg List.length eo1
        step with g2 as ⟨y2, hy2⟩
        step with pack_long_spec hw y2 hy2 (fun e _ => (bd e).2.1.trans (by norm_num)) o1 (by simp; omega) as ⟨o2, eo2⟩
        have l2 : o2.val.length = o1.val.length + 736 * r.k.c.polys := by simpa [text, pack_length] using congrArg List.length eo2
        refine ⟨_, rfl, ?_, by dsimp only; omega⟩
        rw [eo2, eo1, p1, List.take_add_one, List.getElem?_eq_getElem hn, ← list_at _ _ hn]; simp [part]
      · rintro it it' z e ⟨p1, -⟩
        simp only [run.KeyGen.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at p1⟩
    step with this as ⟨z, hz⟩
    exact ⟨_, _, rfl, by rw [hz, es, Run.entries, if_neg em, List.flatMap_map]; rfl, ha.totals⟩
end

end Refine.GlazeKeygen

import Refine.FrazilRobust.Proof.Rows.Base
import Refine.FrazilRobust.Proof.List.Tale
/-! # The public parts of the rows of a dispute -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open Refine.SeedEngine.Large (P plusSix minusSix scaleSix mulP subP embedSix_spec)
open Refine.SeedEngineFirm.Proof (list_loop)
open Refine.SeedEngine.Proof (decodeK_spec plusK_spec)
variable {g : Group} {h : ℕ} {s : story.Story}

/-- The positions that a group of open elements names are there. -/
theorem sheaf_facts {y : Tale} {p : Profile} {b} (m : b ∈ y.sheaves p h) : (b.kind = 1 → 0 < y.released) ∧ (b.kind = 2 → b.stop ≤ y.released) ∧
    (b.kind = 3 → b.position < y.released) ∧ (b.kind = 4 → b.position < y.masked ∧ b.count = 1) := by
  rw [sheaves_eq, List.mem_cons, List.mem_flatMap] at m
  rcases m with rfl | ⟨⟨x, k⟩, hk, m⟩
  · simp
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hk)
  have := Tale.releasedIn_succ y lt
  have := Tale.maskedIn_succ y lt
  have := Tale.releasedIn_le y (k + 1)
  have := Tale.maskedIn_le y (k + 1)
  simp only [sheavesOf, List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_singleton, List.mem_range'_1] at m
  rcases m with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩ <;> simp <;> omega
/-- The words hold the public parts of all masked positions. -/
def Tells (y : Tale) (v : List U64) : Prop := v.length = y.masked ∧ ∀ i (hi : i < v.length), IsP v[i] (y.told i)
theorem numbers_told_spec [Ext] {aes} (S : Sound aes) (hy : (tale s).Public g h) : case.numbers_told s ⦃ r => Tells (tale s) r.val ⦄ := by
  have l1 : s.hashes.val.length = (tale s).masked := by simpa [tale_eq] using hy.hashes.1
  have l2 : (tale s).masked ≤ s.positions.val.length := by simpa [tale_eq] using hy.seats.1
  unfold case.numbers_told case.numbers_told_loop
  refine spec_mono (list_loop _ resP (tale s).told (·.val < P) _ _ rfl ?_ ?_) fun r ⟨e, q⟩ => ?_
  · intro i it it' x hi e lx
    have hi : i.val < s.hashes.val.length := by simpa using hi
    have hi' : i.val < s.positions.val.length := by omega
    have := s.hashes.property
    obtain ⟨⟨t1, t2⟩, t3⟩ := hy.terms _ (List.mem_map_of_mem (List.getElem_mem hi'))
    simp only [case.numbers_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, vat _ i hi']
    refine spec_bind (number_told_spec S _ _ _ ⟨by simpa using t1, fun a ha => t2 _ (List.mem_map_of_mem (by simpa using ha))⟩ t3) fun y hy => ?_
    step as ⟨x', hx⟩
    exact ⟨_, _, rfl, hx, by rw [hy.2]; simp [Tale.told, tale_eq, hi, hi', seatOf, toldIn], hy.1⟩
  · intro it it' x e
    simp [case.numbers_told_loop.body, e]
  · have l : r.val.length = s.hashes.val.length := by simpa using congrArg List.length e
    exact ⟨l.trans l1, fun i hi => ⟨q _ (List.getElem_mem hi), by simpa [hi, l ▸ hi] using congrArg (·[i]?) e⟩⟩

/-- The state holds these right factors in both rings and this linear part. -/
structure IsShadow (x : case.Shadow) (k : List K) (a : List Six) (p : Six) : Prop where
  right : elsK x.right.val = k
  red : RedSix x.gaps.val
  gaps : elsSix x.gaps.val = a
  rest : IsSix x.p p
def gap (y : Tale) (i : ℕ) : Six := inSix (y.told i - y.numbers[i]!)
theorem gaps_spec (W : Words64) (hy : (tale s).Told g h) (told : Slice U64) (ht : Tells (tale s) told.val) (a b : Usize) (hb : b.val ≤ (tale s).released)
    {x k u p} (hx : IsShadow x k u p) (lu : u.length < 2 ^ 32) :
    case.Shadow.add_loop ⟨a, b⟩ x s told ⦃ r => IsShadow r k (u ++ (List.range' a.val (b.val - a.val)).map (gap (tale s))) p ⦄ := by
  have := huge W
  have z := Lists.small_counts hy.toSized
  have ln : s.numbers.val.length = (tale s).released := by simpa [tale_eq] using hy.numbers.1
  unfold case.Shadow.add_loop
  refine span_loop stepsSize _ (fun n (y : case.Shadow) => IsShadow y k (u ++ (List.range' a.val (n - a.val)).map (gap (tale s))) p) _ _ _ _ (by simpa using hx) ?_ ?_
  · intro i it it' y h1 h2 e hy'
    have t1 : i.val < told.val.length := by have := ht.1; omega
    have t2 : i.val < s.numbers.val.length := by omega
    have ly : y.gaps.val.length < 2 ^ 33 := by have := congrArg List.length hy'.gaps; simp [Large.elsSix] at this; omega
    simp only [case.Shadow.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, sat _ i t1, vat _ i t2]
    refine spec_bind (subP _ _ (ht.2 _ t1) ⟨hy.numbers.2 _ (List.mem_map_of_mem (List.getElem_mem t2)), rfl⟩) fun c hc => spec_bind (embedSix_spec c hc.1) fun d hd => ?_
    step as ⟨v, hv⟩
    refine .inl ⟨_, rfl, hy'.right, fun w hw => ?_, ?_, hy'.rest⟩
    · rcases List.mem_append.1 (hv ▸ hw) with m | m
      exacts [hy'.red w m, List.mem_singleton.1 m ▸ hd.1]
    · rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.map_append, ← List.append_assoc, ← hy'.gaps]
      simp [hv, Large.elsSix, hd.2, hc.2, gap, h1, show (tale s).numbers = nats s.numbers.val from rfl, t2, nats]
      rfl
  · intro it it' y e hy'
    simp only [case.Shadow.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [show max a.val b.val - a.val = b.val - a.val by omega] at hy'⟩
theorem add_spec (W : Words64) (hp : Robust g.profile) (hy : (tale s).Public g h) (told : Slice U64) (ht : Tells (tale s) told.val) (b : story.Bunch)
    (hb : sheaf b ∈ (tale s).sheaves g.profile h) (w : Slice seed_engine.large.Six) (hw : RedSix w.val) (lw : b.kind.val = 4 → w.val ≠ []) (c : U64) {L} (hc : IsP c L)
    {x k u p} (hx : IsShadow x k u p) (lk : k.length < 2 ^ 32) (lu : u.length < 2 ^ 32) :
    case.Shadow.add x (g.profile, s) b w (told, c) ⦃ r => IsShadow r (k ++ (tale s).rightsTold g.profile (sheaf b)) (u ++ (Tale.guarded (sheaf b)).map (gap (tale s)))
      (p + if b.kind.val = 4 then (elsSix w.val).getD 0 0 * inSix (L * (tale s).told b.position.val) else 0) ⦄ := by
  have := huge W
  have z := Lists.small_counts hy.toSized
  obtain ⟨f1, f2, f3, f4⟩ := sheaf_facts hb
  have lx : x.right.val.length = k.length := by simp [← hx.right, elsK]
  generalize ek : k ++ _ = k'
  generalize ep : p + _ = p'
  simp only [case.Shadow.add, uncurry_apply_pair, Tale.rightsTold, Tale.guarded, sheaf, UScalar.eq_equiv, story.KEYS, story.BODY, story.MASK, story.KEEPERS,
    UScalar.ofNatCore_val_eq] at f1 f2 f3 f4 ek ⊢
  refine spec_bind (Pₘ := fun y => y.2 = s ∧ IsShadow y.1 k' u p') ?_ fun ⟨y, _⟩ ⟨e, hy'⟩ => ?_
  rotate_left
  · cases e
    by_cases c2 : b.kind.val = 2 <;> simp only [c2, if_true, if_false, bind_tc_ok, uncurry_apply_pair]
    · exact gaps_spec W hy.toTold told ht _ _ (f2 c2) hy' lu
    · simpa using gaps_spec W hy.toTold told ht b.position 0#usize (by simp) hy' lu
  subst ek ep
  by_cases c1 : b.kind.val = 1
  · have l : s.shown.val.length = 64 := by simpa [tale_eq] using hy.shown (f1 c1)
    simp only [c1, if_true, OfNat.one_ne_ofNat, if_false, add_zero, alloc.vec.Vec.index, lift, bind_tc_ok]
    refine spec_bind (Parts.upto_spec _ _ (show _ ≤ s.shown.val.length by simp [l])) fun a (ha : _ = s.shown.val.take 32) =>
      spec_bind (decodeK_spec _ (by simp [ha, l])) fun k1 h1 => spec_bind (from_spec _ _ (show _ ≤ s.shown.val.length by simp [l])) fun a' (ha' : _ = s.shown.val.drop 32) =>
      spec_bind (decodeK_spec _ (by simp [ha', l])) fun k2 h2 =>
      spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun v hv => (spec_ok _).2 ⟨rfl, ?_, hx.red, hx.gaps, hx.rest⟩
    rw [List.take_of_length_le (by simp [ha])] at h1
    rw [List.take_of_length_le (by simp [ha', l])] at h2
    simp [hv, elsK, ← hx.right, h1, h2, ha, ha', bytes_take, bytes_drop, tale_eq]
  by_cases c3 : b.kind.val = 3
  · have l1 : b.position.val < s.numbers.val.length := by have := hy.numbers.1; have := f3 c3; simp only [tale_eq, nats_length] at *; omega
    have l2 : b.position.val < s.positions.val.length := by have := hy.seats.1; have := f3 c3; simp only [tale_eq, List.length_map] at *; omega
    simp only [c3, if_true, OfNat.ofNat_ne_one, show ¬ 3 = 4 by decide, if_false, add_zero, vix, vat _ _ l1, vat _ _ l2, bind_tc_ok, lift]
    refine spec_bind (Proof.first_cell_on _ hp.tabled (hy.numbers.2 _ (List.mem_map_of_mem (List.getElem_mem l1)))) fun i ⟨i1, i2⟩ => ?_
    rw [hp.cells] at i2
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    refine ⟨?_, hx.red, hx.gaps, hx.rest⟩
    rw [hv, elsK, List.map_append, ← elsK, hx.right, List.map_singleton, elK_low _ (s.positions.val[b.position.val].told.kept.val.testBit i.val) ?_, i1]
    · simp [Tale.cell, tale_eq, l1, l2, seatOf, toldIn, nats]
    · rw [UScalar.val_and, UScalar.cast_val_eq, ha, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact (Nat.and_one_is_mod _).trans (Nat.mod_mod_of_dvd _ (by decide))
  simp only [c1, c3, if_false, List.append_nil]
  split
  · obtain ⟨p1, -⟩ := f4 ‹_›
    have l0 : (0#usize).val < w.val.length := List.length_pos_iff.2 (lw ‹_›)
    simp only [sat w _ l0, sat told _ (ht.1 ▸ p1), bind_tc_ok, bind_assoc_eq]
    refine spec_bind (mulP _ _ hc (ht.2 _ _)) fun a ha => spec_bind (scaleSix _ _ ⟨hw _ (List.getElem_mem l0), rfl⟩ ha) fun d hd =>
      spec_bind (plusSix _ _ hx.rest hd) fun e he => (spec_ok _).2 ⟨rfl, hx.right, hx.red, hx.gaps, ?_⟩
    simpa [Large.elsSix, show 0 < w.val.length from l0] using he
  · simpa using hx

end Refine.FrazilRobust.Proof.Shadow

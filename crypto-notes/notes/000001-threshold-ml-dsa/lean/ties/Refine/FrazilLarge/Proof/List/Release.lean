import Refine.FrazilLarge.Proof.List.Bodies
import Refine.FrazilLarge.Proof.List.Tests
/-! # The steps Release and Next, and a shown key -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

variable [G : Given]
theorem traces_spec (v : alloc.vec.Vec U8) (n each : Usize) (values : Slice U8) {k : ℕ} (hv : v.val = []) (hn : n.val ≤ 16) (he : each.val = 64 * k)
    (k1 : 1 ≤ k) (hk : k ≤ 100) (h : values.val.length = 64 * k * n.val) : list.List.release_on_loop0 ⟨0#usize, n⟩ v each values ⦃ r =>
      bytes r.val = (List.range n.val).flatMap fun i => le 8 (traceOf (pointNo (bytes values.val) (k * i))) ⦄ := by
  have := umax
  unfold list.List.release_on_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = (List.range j).flatMap fun i => le 8 (traceOf (pointNo (bytes values.val) (k * i))))
    _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro i it it' r hi e hr
    have lr := congrArg List.length hr
    rw [flat_length (n := 8) fun _ _ => le_length .., bytes_length, List.length_range] at lr
    have room : 64 * k * (i.val + 1) ≤ 64 * k * n.val := Nat.mul_le_mul_left _ hi
    have top : 64 * k * n.val ≤ 64 * 100 * 16 := Nat.mul_le_mul (by omega) hn
    rw [Nat.mul_succ] at room
    simp only [list.List.release_on_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Usize.mul_spec (by rw [he]; omega)) fun a ea => ?_
    rw [he] at ea
    refine spec_bind (from_spec values a (by omega)) fun u eu => spec_bind (take_point_spec u (by rw [eu, List.length_drop]; omega)) fun y hy =>
      spec_bind ((G.points G.words).2.2.1 y).2.1 fun t ht => spec_bind (extend_spec _ _ (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hw, bytes_append, hr, to_slice_val, u64_to_le, ht, hy, eu, bytes_drop, ea, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      pointNo, Nat.mul_assoc]
  · intro it it' r e hr
    simp only [list.List.release_on_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem first_byte (b : Slice U8) (h : (0#usize).val < b.val.length) :
    (UScalar.cast .Usize b.val[(0#usize).val]).val = byteAt (bytes b.val) 0 :=
  (UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp only [UScalarTy.numBits]; rw [G.words]; omega)).trans (bytes_getD h).symm

/-- The bodies that follow the tests, with the count from the first byte in a chain. -/
theorem counted_spec (s : Signer) (hs : FitSigner s) (l : list.List) (b read : Slice U8) (v out : alloc.vec.Vec U8)
    (hl : FitList s.share.group.profile s.share.me.val (opened l)) (picked : (opened l).picks ≠ []) (told : (opened l).told = [])
    (hv : v.val.length = 8 * l.positions.val.length) (hb : s.share.group.profile.chain.toNat ≤ b.val.length) (ho : out.val.length < 2 ^ 40) :
    Answers s out (if s.share.group.profile.chain then do
        let i ← Slice.index_usize b 0#usize
        list.List.bodies { l with told := v } s (UScalar.cast .Usize i) read out
      else list.List.bodies { l with told := v } s 1#usize read out)
      (Opened.bodies s { opened l with told := bytes v.val } (if s.share.group.profile.chain then byteAt (bytes b.val) 0 else 1) (bytes read.val)) := by
  have keys : (opened l).keys = [] := (hl.told.resolve_right fun h => by have := hl.positions.1; have := h.2.1; simp_all).2
  have fit : Told s l.keys.val.length (opened { l with told := v }) :=
    ⟨⟨hl.signers, hl.positions, hl.picks, .inr ⟨picked, by simpa [opened] using hv, by show (opened l).keys.length ≤ _; simp [keys]⟩⟩, picked,
      by simpa [opened] using hv, by simp [opened, keyList]⟩
  split <;> rename_i c
  · have lt : (0#usize).val < b.val.length := by simp [c] at hb ⊢; omega
    have e := first_byte b lt
    rw [slice_index_eq b _ lt, bind_tc_ok, ← e]
    exact bodies_spec s hs { l with told := v } _ read out fit (by rw [e]; exact Fin.isLt _) ho
  · exact bodies_spec s hs { l with told := v } 1#usize read out fit (by simp) ho

theorem release_spec (s : Signer) (hs : FitSigner s) (l : list.List) (b : Slice U8) (out : alloc.vec.Vec U8)
    (hl : FitList s.share.group.profile s.share.me.val (opened l)) (ho : out.val.length < 2 ^ 40) :
    Answers s out (list.List.release l s b out) ((opened l).release s (bytes b.val)) := by
  intro z e
  have := umax
  have sz := hs.sizes
  obtain ⟨n1, n16, -⟩ : 1 ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧ _ := hl.positions
  have chain := s.share.group.profile.chain.toNat_le
  have head : (UScalar.cast_fromBool .Usize s.share.group.profile.chain).val = s.share.group.profile.chain.toNat := by simp
  have points (h : (opened l).picks ≠ []) : l.points.val.length = 64 * l.positions.val.length := by
    have := hl.picks.2.2
    rw [hl.picks.1.resolve_left h] at this
    simpa [opened] using this
  have p0 : (opened l).picks = [] ↔ l.picks.val.isEmpty = true := by simp [opened]
  have t0 : (opened l).told = [] ↔ l.told.val.isEmpty = true := by simp [opened, bytes]
  have top1 : 64 * (s.share.group.profile.terms.f.val + 1) * l.positions.val.length ≤ 64 * 34 * 16 := Nat.mul_le_mul (by omega) n16
  have top2 : 64 * l.positions.val.length * s.share.group.profile.terms.f.val ≤ 64 * 16 * 33 := Nat.mul_le_mul (by omega) (by omega)
  rw [ExceptT.run, Opened.release] at e
  simp only [show (opened l).positions.length = l.positions.val.length from rfl, show (opened l).rank = l.rank.val from rfl, bytes_length] at e
  have bad {c : Prop} {k f} (e : (need c k >>= f : Try (Opened × Bytes)) = some z) (h : ¬ c) : (ok (.Err k, l, out) :
      Result (core.result.Result Unit Abort × list.List × alloc.vec.Vec U8)) ⦃ r l' v =>
        Same out (fun y => y.2.length < 2 ^ 20 ∧ FitList s.share.group.profile s.share.me.val y.1) z r l' v ⦄ := by
    rw [need_neg h] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  unfold list.List.release
  simp only [rules, holds_eq, bind_tc_ok, lift, point_eq, if_true, alloc.vec.Vec.is_empty]
  generalize eh : UScalar.cast_fromBool .Usize s.share.group.profile.chain = hd at head
  split <;> rename_i absent
  · unfold list.List.release_on
    simp only [rules, holds_eq, bind_tc_ok, lift, point_eq, if_true, alloc.vec.Vec.is_empty, absent, eh] at e ⊢
    step as ⟨f1, ef⟩
    step as ⟨each, he⟩
    rw [ef] at he
    split <;> rename_i c1
    · exact bad e fun h => h.1 (p0.2 c1)
    split <;> rename_i c2
    swap
    · exact bad e fun h => c2 (t0.1 h.2.1)
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (by rw [he, vec_len_val]; omega)) fun i3 e3 => ?_
    rw [he, vec_len_val] at e3
    step as ⟨i4, e4⟩
    split <;> rename_i c3
    · exact bad e fun h => by scalar_tac
    have c3 : b.val.length = i4.val := by scalar_tac
    rw [need_pos ⟨mt p0.1 c1, t0.2 c2, by scalar_tac⟩] at e
    refine spec_bind (from_spec b hd (by omega)) fun u eu => ?_
    refine spec_bind (core.slice.Slice.split_at.spec u 32#usize (by simp [eu]; omega)) ?_
    rintro ⟨key, values⟩ ⟨lk, lv, ek, ev⟩
    have lv : values.val.length = 64 * (s.share.group.profile.terms.f.val + 1) * l.positions.val.length := by simp [ev, eu]; scalar_tac
    rw [← head, ← bytes_drop, ← eu, ← bytes_take, ← bytes_drop, ← show key.val = u.val.take 32 from ek, ← show values.val = u.val.drop 32 from ev] at e
    refine spec_bind (meets_spec s hs l key values hl (points (mt p0.1 c1)) lk lv) fun m hm => ?_
    split <;> rename_i c4
    swap
    · exact bad e fun h => c4 (hm.2 h)
    rw [need_pos (hm.1 c4)] at e
    refine spec_bind (traces_spec l.told l.positions.len each values (by simpa using c2) (by simpa using n16) he (by omega) (by omega)
      (by simpa using lv)) fun v hv => ?_
    have len := congrArg List.length hv
    rw [flat_length (n := 8) fun _ _ => le_length .., bytes_length, List.length_range] at len
    exact counted_spec s hs l b values v out hl (mt p0.1 c1) (t0.2 c2) (by simpa using len) (by omega) ho z (by rw [hv, vec_len_val]; exact e)
  simp only [absent, Bool.false_eq_true, if_false] at e
  refine spec_bind (Pₘ := fun x => (x.1 = true ↔ l.rank.val ≤ s.share.group.profile.terms.f.val) ∧ x.2.val =
    if l.rank.val ≤ s.share.group.profile.terms.f.val then 64 * l.positions.val.length * s.share.group.profile.terms.f.val + 32 else 0) ?_ ?_
  · split <;> rename_i c
    · step as ⟨i1, e1⟩
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i2 e2 => ?_
      have e1 : i1.val = 64 * l.positions.val.length := by simpa using e1
      have e2 : i2.val = s.share.group.profile.terms.f.val := by simpa using e2
      refine spec_bind (Usize.mul_spec (by rw [e1, e2]; omega)) fun i3 e3 => ?_
      rw [e1, e2] at e3
      step as ⟨i4, e4⟩
      exact ⟨by scalar_tac, by rw [if_pos (by scalar_tac), e4, e3]⟩
    · exact (spec_ok _).2 ⟨by simpa using c, by rw [if_neg (by scalar_tac)]; rfl⟩
  rintro ⟨keeper, tail⟩ ⟨hk, ht⟩
  dsimp only at hk ht
  rw [← ht] at e
  have : tail.val ≤ 64 * 16 * 33 + 32 := by rw [ht]; split <;> omega
  simp only [uncurry_apply_pair]
  split <;> rename_i c1
  · exact bad e fun h => h.1 (p0.2 c1)
  split <;> rename_i c2
  swap
  · exact bad e fun h => c2 (t0.1 h.2.1)
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  split <;> rename_i c3
  · exact bad e fun h => by scalar_tac
  have c3 : b.val.length = hd.val + 8 * l.positions.val.length + tail.val := by scalar_tac
  rw [need_pos ⟨mt p0.1 c1, t0.2 c2, by omega⟩] at e
  refine spec_bind (from_spec b hd (by omega)) fun u eu => ?_
  step as ⟨i5, e5⟩
  have e5 : i5.val = 8 * l.positions.val.length := by simpa using e5
  refine spec_bind (core.slice.Slice.split_at.spec u i5 (by simp [eu]; omega)) ?_
  rintro ⟨told, rest⟩ ⟨lt, -, et, er⟩
  rw [← head, ← bytes_drop, ← eu, ← bytes_take, ← bytes_drop, ← e5, ← show told.val = u.val.take i5.val from et,
    ← show rest.val = u.val.drop i5.val from er] at e
  have lt : told.val.length = 8 * l.positions.val.length := lt.trans e5
  have last (h : l.rank.val ≤ s.share.group.profile.terms.f.val → (opened l).Agrees s (bytes told.val) (bytes rest.val)) :=
    counted_spec s hs l b told ⟨told⟩ out hl (mt p0.1 c1) (t0.2 c2) lt (by omega) ho z (by rw [need_pos h] at e; exact e)
  simp only [uncurry_apply_pair, to_vec_eq, bind_tc_ok]
  split <;> rename_i c4
  · refine spec_bind (agrees_spec s hs l told rest hl (hk.1 c4) (points (mt p0.1 c1)) lt
      (by rw [if_pos (hk.1 c4)] at ht; simp [show rest.val = _ from er, eu]; omega)) fun a ha => ?_
    split <;> rename_i c5
    · exact last fun _ => ha.1 c5
    · exact bad e fun h => c5 (ha.2 (h (hk.1 c4)))
  · exact last fun h => absurd (hk.2 h) c4

theorem next_spec (s : Signer) (hs : FitSigner s) (l : list.List) (b : Slice U8) (out : alloc.vec.Vec U8)
    (hl : FitList s.share.group.profile s.share.me.val (opened l)) (ho : out.val.length < 2 ^ 40) :
    Answers s out (list.List.next l s b out) ((opened l).next s (bytes b.val)) := by
  intro z e
  have t0 : (opened l).told = [] ↔ l.told.val.isEmpty = true := by simp [opened, bytes]
  rw [ExceptT.run, Opened.next, bytes_length] at e
  unfold list.List.next
  simp only [bind_tc_ok, lift, alloc.vec.Vec.is_empty]
  split <;> rename_i c1
  · rw [need_neg (fun h => by scalar_tac)] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  split <;> rename_i c2
  · rw [need_neg (fun h => h.2 (t0.2 c2))] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  rw [need_pos ⟨by scalar_tac, mt t0.1 c2⟩] at e
  have lt : (0#usize).val < b.val.length := by scalar_tac
  have ec := first_byte b lt
  obtain ⟨picked, told, -⟩ := hl.told.resolve_left fun h => c2 (t0.1 h.1)
  rw [slice_index_eq b _ lt, bind_tc_ok]
  exact bodies_spec s hs l _ _ out ⟨hl, picked, told, by simp [opened, keyList]⟩ (by rw [ec]; exact Fin.isLt _) ho z (by rw [ec]; exact e)

omit G in
theorem shown_spec (s : Signer) (l : list.List) (i : Usize) (b : Slice U8) :
    list.List.shown l s i b ⦃ r => (r = true ↔ (opened l).keys[i.val]? = some (bytes b.val)) ⦄ := by
  unfold list.List.shown
  simp only [rules, holds_eq, bind_tc_ok, lift]
  split <;> rename_i c
  · have c : i.val < l.keys.val.length := by scalar_tac
    rw [index_eq _ i c, bind_tc_ok]
    refine spec_bind (same_spec _ b) fun r hr => ?_
    cases r <;> simpa [opened, keyList, c] using hr
  · have c : l.keys.val.length ≤ i.val := by scalar_tac
    simp [opened, keyList, c]

end Refine.FrazilLarge.Lists

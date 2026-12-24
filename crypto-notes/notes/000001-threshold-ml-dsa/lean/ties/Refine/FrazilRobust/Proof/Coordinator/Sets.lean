import Refine.FrazilRobust.Statement.Coordinator
import Refine.FrazilRobust.Proof.Basics
import Refine.Frazil.Proof.Profile.Facts
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Sets of holders, and loops on lists -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

export Refine.Frazil.Proof (mem_rising rising_sorted rising_nodup rising_length rising_le rising_lt)
variable {α β σ : Type} {U V j n : ℕ} {l : List ℕ}

/-! ## Sets as numbers -/
@[simp] theorem setOf_nil : setOf [] = 0 := rfl
theorem setOf_concat (l : List ℕ) (j : ℕ) : setOf (l ++ [j]) = setOf l ||| 2 ^ j := by simp [setOf]
theorem testBit_setOf (l : List ℕ) (j : ℕ) : (setOf l).testBit j = decide (j ∈ l) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih => simp [setOf_concat, ih, Nat.testBit_two_pow, eq_comm]
theorem bits_ext {a b : ℕ} (h : ∀ j, a.testBit j ↔ b.testBit j) : a = b := Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 (h j)
theorem setOf_append (l k : List ℕ) : setOf (l ++ k) = setOf l ||| setOf k := bits_ext fun j => by simp [testBit_setOf]
theorem lt_of_bits (h : ∀ j, U.testBit j → j < n) : U < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun c => by have := h j c; omega
theorem bit_lt (h : U < 2 ^ n) (c : U.testBit j) : j < n := by
  by_contra k
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at c
  cases c
theorem setOf_lt (h : ∀ j ∈ l, j < n) : setOf l < 2 ^ n := lt_of_bits fun j c => h j (by simpa [testBit_setOf] using c)
theorem testBit_those (l : List ℕ) (f : ℕ → Prop) (j : ℕ) : (those l f).testBit j ↔ j ∈ l ∧ f j := by simp [those, testBit_setOf]
theorem those_lt {f : ℕ → Prop} (h : ∀ j ∈ l, j < n) : those l f < 2 ^ n := lt_of_bits fun j c => h j ((testBit_those ..).1 c).1
@[simp] theorem those_nil (f : ℕ → Prop) : those [] f = 0 := rfl
theorem those_concat (l : List ℕ) (f : ℕ → Prop) (j : ℕ) : those (l ++ [j]) f = those l f ||| if f j then 2 ^ j else 0 := by
  by_cases c : f j <;> simp [those, List.filter_append, c, setOf_concat]
theorem those_congr {f f' : ℕ → Prop} (h : ∀ j ∈ l, f j ↔ f' j) : those l f = those l f' :=
  bits_ext fun j => by rw [testBit_those, testBit_those]; exact and_congr_right (h j)
theorem sub_iff : U &&& V = U ↔ ∀ j, U.testBit j → V.testBit j :=
  ⟨fun h j c => by rw [← h, Nat.testBit_and, Bool.and_eq_true] at c; exact c.2, fun h => bits_ext fun j => by simpa using h j⟩
theorem lt_of_sub (h : U &&& V = U) (k : V < 2 ^ n) : U < 2 ^ n := lt_of_bits fun j c => bit_lt k (sub_iff.1 h j c)
theorem ldiff_lt (k : U < 2 ^ n) (V : ℕ) : U.ldiff V < 2 ^ n := lt_of_bits fun j c => bit_lt k (by simp_all)
theorem ldiff_sub (U V : ℕ) : U.ldiff V &&& U = U.ldiff V := sub_iff.2 fun j c => by simp_all
theorem or_lt_iff : U ||| V < 2 ^ n ↔ U < 2 ^ n ∧ V < 2 ^ n :=
  ⟨fun h => ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩
theorem ldiff_zero : U.ldiff V = 0 ↔ U &&& V = U := by
  rw [sub_iff]
  exact ⟨fun h j c => by simpa [c] using congrArg (·.testBit j) h, fun h => bits_ext fun j => by simpa using h j⟩
theorem testBit_everyone (p : Profile) (j : ℕ) : (everyone p).testBit j = decide (j < p.n.val) := by simp [everyone]
theorem everyone_lt (p : Profile) : everyone p < 2 ^ p.n.val := Nat.sub_lt (Nat.two_pow_pos _) one_pos
theorem setOf_rising (h : U < 2 ^ 32) : setOf (rising U) = U :=
  bits_ext fun j => by simpa [testBit_setOf, mem_rising] using bit_lt h
theorem sorted_ext {k : List ℕ} (h : l.Pairwise (· < ·)) (h' : k.Pairwise (· < ·)) (e : ∀ j, j ∈ l ↔ j ∈ k) : l = k :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => by omega) h h'
    ((List.perm_ext_iff_of_nodup (h.imp Nat.ne_of_lt) (h'.imp Nat.ne_of_lt)).2 e)
theorem rising_setOf (h : l.Pairwise (· < ·)) (k : ∀ j ∈ l, j < 32) : rising (setOf l) = l :=
  sorted_ext (rising_sorted _) h fun j => by simpa [mem_rising, testBit_setOf] using k j
theorem rising_those (U : ℕ) (f : ℕ → Prop) : rising (those (rising U) f) = (rising U).filter (f ·) :=
  rising_setOf ((rising_sorted U).filter _) fun _ c => (mem_rising.1 (List.mem_filter.1 c).1).1
theorem card_setOf (h : l.Nodup) (k : ∀ j ∈ l, j < 32) : card (setOf l) = l.length :=
  ((List.perm_ext_iff_of_nodup (rising_nodup _) h).2 fun j => by simpa [mem_rising, testBit_setOf] using k j).length_eq
theorem card_le (h : U < 2 ^ n) : card U ≤ n := by
  simpa [card] using (List.subperm_of_subset (rising_nodup U) fun j c => List.mem_range.2 (rising_lt h c)).length_le
theorem card_mono (h : U &&& V = U) : card U ≤ card V :=
  (List.subperm_of_subset (rising_nodup U) fun j c => mem_rising.2 ⟨(mem_rising.1 c).1, sub_iff.1 h j (mem_rising.1 c).2⟩).length_le
@[simp] theorem rising_zero : rising 0 = [] := by simp [rising]
@[simp] theorem card_zero : card 0 = 0 := by simp [card]
theorem rankIn_get (U i : ℕ) (h : i < (rising U).length) : rankIn U (rising U)[i] = i := (rising_nodup U).idxOf_getElem ..
theorem rankIn_lt (h : j ∈ rising U) : rankIn U j < card U := List.idxOf_lt_length_of_mem h
theorem get_rankIn (h : j ∈ rising U) : (rising U)[rankIn U j]'(rankIn_lt h) = j := List.getElem_idxOf ..
theorem idxOf_sorted (h : l.Pairwise (· < ·)) (m : j ∈ l) : l.idxOf j = (l.filter (· < j)).length := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases c : a = j
    · subst c
      rw [List.idxOf_cons_self, List.filter_eq_nil_iff.2]; · rfl
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simpa using (h.1 x hx).le
    · have m := (List.mem_cons.1 m).resolve_left (Ne.symm c)
      rw [List.idxOf_cons_ne _ c, ih h.2 m, List.filter_cons_of_pos (by simpa using h.1 j m)]; rfl
theorem rankIn_eq (h : j ∈ rising U) : rankIn U j = card (U &&& (2 ^ j - 1)) := by
  rw [rankIn, idxOf_sorted (rising_sorted U) h, card]
  congr 1
  exact sorted_ext ((rising_sorted U).filter _) (rising_sorted _) fun i => by simp [mem_rising, and_assoc, and_comm]

/-! ## Sets in the code -/
theorem members_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = rising U.val ⦄ := Refine.SeedEngine.Batch.Proof.members_spec U
theorem ones_spec (U : U32) : core.num.U32.count_ones U ⦃ r => r.val = card U.val ∧ r.val ≤ 32 ⦄ :=
  spec_mono (SeedEngine.Proof.count_members_spec U) fun r h => by rw [h, ← rising_length]; exact ⟨rfl, rising_le _⟩
theorem not_bit (a : U32) (h : j < 32) : (~~~a).val.testBit j = !a.val.testBit j := by
  rw [show (~~~a).val = 2 ^ 32 - (a.val + 1) from (show (~~~a.bv).toNat = _ from BitVec.toNat_not).trans (by change 2 ^ 32 - 1 - a.val = _; omega),
    Nat.testBit_two_pow_sub_succ (n := 32) a.hBounds]
  simp [h]
theorem and_not (a b : U32) : (a &&& ~~~b).val = a.val.ldiff b.val := Nat.eq_of_testBit_eq fun i => by
  rw [UScalar.val_and, Nat.testBit_and, Nat.testBit_ldiff]
  by_cases c : i < 32
  · rw [not_bit b c]
  · rw [Nat.testBit_lt_two_pow (a.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))]; rfl
/-- The set of one holder, and that set under a flag. -/
theorem bit_spec (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  step as ⟨r, hr, _⟩
  exact SeedEngineFirm.Proof.one_shl h hr
theorem flag_spec (b : Bool) (j : Usize) (h : j.val < 32) :
    (UScalar.cast_fromBool .U32 b <<< j : Result U32) ⦃ r => r.val = if b then 2 ^ j.val else 0 ⦄ := by
  step as ⟨r, hr, _⟩
  cases b
  · simpa using hr
  · exact SeedEngineFirm.Proof.one_shl h hr
/-- The test of one bit. -/
theorem has_spec (U : U32) (j : Usize) (h : j.val < 32) :
    (U >>> j : Result U32) ⦃ r => ((r &&& 1#u32) = 1#u32 ↔ U.val.testBit j.val) ∧ ((r &&& 1#u32) = 0#u32 ↔ ¬ U.val.testBit j.val) ⦄ := by
  step as ⟨r, hr, _⟩
  have k := SeedEngineFirm.Proof.has_bit (b := r &&& 1#u32) hr rfl
  refine ⟨k, ?_⟩
  rw [← k, UScalar.eq_equiv, UScalar.eq_equiv, UScalar.val_and]
  have : r.val &&& (1#u32).val = r.val % 2 := Nat.and_one_is_mod _
  rw [this]; simp
theorem set_val (h : U < 2 ^ 32) : (Script.set U).val = U := u32_mk_val U h
@[simp] theorem set_self (U : U32) : Script.set U.val = U := UScalar.eq_of_val_eq (set_val U.hBounds)

/-! ## Lists and loops -/
theorem deref_val (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
/-- An entry of a list, as the code and the specification read it. -/
theorem map_at {f : α → β} {a : List α} {b : List β} (h : a.map f = b) (i : ℕ) (hi : i < a.length) :
    f a[i] = b[i]'(by simpa [← h] using hi) := by subst h; simp
theorem map_at! [Inhabited β] {f : α → β} {a : List α} {b : List β} (h : a.map f = b) (i : ℕ) (hi : i < a.length) : f a[i] = b[i]! := by
  subst h; simp [hi]
theorem take_step (l : List α) {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
/-- A loop on 0..n over the items of l. I k s holds after the items k. -/
theorem over_loop (l : List α) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List α → σ → Prop) (post : β → Prop)
    (n : Usize) (s : σ) (hn : n.val = l.length) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' s (hi : i.val < l.length), nextOf it = ok (some i, it') → I (l.take i.val) s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (l.take i.val ++ [l[i.val]]) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I l s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ :=
  index_loop body (fun k s => I (l.take k) s) post _ n s (by simp) (by simpa using h0)
    (fun i it it' s hi e h => by rw [take_step l (hn ▸ hi)]; exact hs i it it' s (hn ▸ hi) e h)
    fun it it' s e h => hd it it' s e (by simpa [hn] using h)
theorem fresh_at (U : ℕ) {i} (h : i < (rising U).length) : (rising U)[i] ∉ (rising U).take i := fun m => by
  obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 m
  rw [List.getElem_take, (rising_nodup _).getElem_inj_iff] at ek
  simp at hk; omega
/-- The member at place i of a set, in a list that holds the set. -/
theorem member_at {v : List Usize} (h : nats v = rising U) (k : U < 2 ^ n) (i : ℕ) (hi : i < v.length) :
    ∃ hi' : i < (rising U).length, v[i].val = (rising U)[i] ∧ v[i].val < n ∧ v[i].val < 32 ∧ v[i].val ∈ rising U := by
  have hi' : i < (rising U).length := by simpa [← h] using hi
  have e : v[i].val = (rising U)[i] := map_at h i hi
  have m : v[i].val ∈ rising U := e ▸ List.getElem_mem _
  exact ⟨hi', e, rising_lt k m, (mem_rising.1 m).1, m⟩

end Refine.FrazilRobust.Proof.Bureau

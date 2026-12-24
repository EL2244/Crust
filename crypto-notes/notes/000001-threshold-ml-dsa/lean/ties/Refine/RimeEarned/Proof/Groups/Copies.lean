import Refine.RimeEarned.Proof.Groups.Copies.Root
import Refine.RimeEarned.Proof.Groups.Copies.Loops
/-! # The calls of copies.rs -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Signed
variable {x : groups.copies.Source} {i : Usize} {s : groups.copies.Seeds} {k : Seeds}
theorem source_new {c} (h : IsClass c ρ) (sid salt) : groups.copies.Source.new c sid salt ⦃ x => IsSource x ρ (bytes sid.val) (bytes salt.val) ⦄ :=
  source_new' h sid salt
theorem sample_spec (h3 : Three ρ) {shape v} (hs : Gauss.IsShape shape (v.1, 1) (v.2, 1) ρ.l ρ.k) (l : Usize) (hl : l.val = 7) {d f}
    (hd : Mldsa.Gives d f 0) (out : Slice SignedPoly) (ho : out.length = 15) : groups.copies.sample shape l d out
      ⦃ good r => r.length = 15 ∧ (good = true ↔ (sample ρ v f).isSome) ∧ ∀ y ∈ sample ρ v f, Holds 15 r.val y ⦄ :=
  sample_spec' h3 hs l hl hd out ho
theorem root_spec (h : Knows x i s k) (G : U32) (hG : G.val < 2 ^ k.ρ.N ∧ G.val.testBit k.i = true ∧ size G.val ≤ k.ρ.h) :
    groups.copies.Source.root x i s G ⦃ r => bytes r.val = k.root G.val ⦄ := root_spec' h G hG
theorem copy_spec (h : Knows x i s k) (Z H : U32) (hZ : 1 ≤ size Z.val ∧ size Z.val ≤ m k.ρ)
    (hH : H.val < 2 ^ k.ρ.N ∧ H.val.testBit k.i = true ∧ size H.val ≤ k.ρ.h) (out : Slice SignedPoly) (ho : out.length = 15) :
    groups.copies.Source.copy x i s Z H out ⦃ good r => r.length = 15 ∧ (good = true ↔ (k.copy Z.val H.val).isSome) ∧
      ∀ y ∈ k.copy Z.val H.val, Holds 15 r.val y ⦄ := copy_spec' h Z H hZ hH out ho
theorem add_spec (sum y : Slice SignedPoly) (h1 : sum.length = 15) (h2 : y.length = 15) : groups.copies.add sum y
    ⦃ r => r.length = 15 ∧ ∀ A B, Wraps 32 15 sum.val A → Wraps 32 15 y.val B → Wraps 32 15 r.val (A + B) ⦄ := by
  have h1 : sum.val.length = 15 := h1
  have h2 : y.val.length = 15 := h2
  unfold groups.copies.add groups.copies.add_loop
  step as ⟨e, he⟩
  refine spec_mono (flat_loop (·.val) _ (fun p (u : I32) => u.val ≡ ((sum.val[p / 256]!).val[p % 256]!).val +
    ((y.val[p / 256]!).val[p % 256]!).val [ZMOD 2 ^ 32]) e sum (by simpa using he) ?_ ?_) ?_
  · intro p it it' z hp en hl hz
    have hp : p.val < 3840 := by simp at he; omega
    simp only [groups.copies.add_loop.body, en, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_read z a (by omega)) fun c hc => spec_bind (array_index c b (by simp; omega)) fun d hd => ?_
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    refine spec_bind (slice_read y a' (by omega)) fun c' hc' => spec_bind (array_index c' b' (by simp; omega)) fun d' hd' => ?_
    step as ⟨a2, ha2⟩
    step as ⟨b2, hb2⟩
    step as ⟨w, back, hw, hback⟩
    step as ⟨w', hw'⟩
    refine ⟨_, core.num.I32.wrapping_add d d', w', ?_, ?_, by rw [hback, Slice.set_val_eq, ha2], rfl⟩
    · rw [core.num.I32.wrapping_add_val_eq, hd, hc, hd', hc', ha, hb, ha', hb', hz]
      exact Int.bmod_emod
    · rw [hw', Array.set_val_eq, hw, hb2, getElem!_pos z.val _ (by omega)]; simp only [ha2]
  · intro it it' z en
    simp only [groups.copies.add_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨r1, r2⟩
    exact ⟨r1.trans h1, fun A B hA hB => ⟨r1.trans h1, fun p hp =>
      (r2 p (by simp at he; omega)).trans ((hA.2 p hp).add (hB.2 p hp))⟩⟩
theorem put_words_spec (h3 : Three ρ) (y : Slice SignedPoly) {Y} (h : Wraps 32 15 y.val Y) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 20) :
    groups.copies.put_words y out ⦃ r => bytes r.val = bytes out.val ++ words ρ Y ∧ r.length = out.length + 15360 ⦄ := by
  have big := @usize_big
  obtain ⟨-, e7, e8, -⟩ := h3.nums
  have hy := h.1
  have ho : out.val.length ≤ 2 ^ 20 := ho
  unfold groups.copies.put_words groups.copies.put_words_loop
  step as ⟨e, he⟩
  have he : e.val = 3840 := by simp at he; omega
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++
    (List.range j).flatMap (fun p => le 4 (Y p % 2 ^ 32).toNat) ∧ r.val.length = out.val.length + 4 * j) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro p it it' r hp en ⟨r1, r2⟩
    simp only [groups.copies.put_words_loop.body, en, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_read y a (by omega)) fun c hc => spec_bind (array_index c b (by simp; omega)) fun d hd => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr]; simp; omega⟩
    rw [hr, bytes_append, r1, to_slice_val, low_word d (y := Y p.val) (by rw [hd, hc, ha, hb]; exact h.2 _ (by omega)), List.range_succ]
    simp
  · rintro it it' r en ⟨r1, r2⟩
    simp only [groups.copies.put_words_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [r1, he, words, e7, e8], by show r.val.length = out.val.length + _; omega⟩
theorem add_first_spec (h : Knows x i s k) (j z : Usize) (hj : j.val < k.ρ.N ∧ j.val ≠ k.i) (hz : 2 ≤ z.val ∧ z.val ≤ m k.ρ)
    (sum : Slice SignedPoly) (hs : sum.length = 15) : groups.copies.Source.add_first x i s j z sum ⦃ good r => r.length = 15 ∧
      let A := (firstWith k.ρ z.val k.i j.val).toList.mapM fun y => k.copy y.1 y.2
      (good = true ↔ A.isSome) ∧ ∀ l ∈ A, ∀ Y, Wraps 32 15 sum.val Y → Wraps 32 15 r.val (Y + l.sum) ⦄ := by
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -⟩ := h3.nums
  obtain ⟨hi, hN⟩ := h.party
  unfold groups.copies.Source.add_first
  refine spec_bind (class_n hc) fun n hn => spec_bind (class_h hc) fun hh e2 =>
    spec_bind (first_with_spec h3 n hh z i j hn e2 hz (by omega) hj.1 (by omega)) fun o ho => ?_
  rw [hi] at ho
  rcases o with _ | ⟨Z, H⟩
  · rw [← ho]
    exact (spec_ok _).2 ⟨hs, by simp, fun l hl Y hY => by obtain rfl : [] = l := by simpa using hl
                                                          simpa using hY⟩
  obtain ⟨f1, f2, f3, f4⟩ := firstWith_facts (Z := Z.val) (H := H.val) h3 ho.symm
  obtain ⟨w1, w2⟩ := mem_windows (by omega) Z.hBounds f3
  rw [← ho]
  dsimp only
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  simp only [wipe.Wiped.new, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (copy_spec h Z H (by omega) ⟨lt_of_bits fun u b => bit_lt f1 (sub_iff.1 w1 u b), f4, w2⟩ _ (by
    show v.val.length = 15; simpa [hv] using hs)) ?_
  rintro ⟨good, y⟩ ⟨y1, y2, y3⟩
  refine spec_bind (add_spec sum _ hs (by simpa using y1)) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨r1, ?_⟩
  simp only [Option.map_some, Option.toList_some, mapM_one, Option.isSome_map]
  refine ⟨y2, fun l hl Y hY => ?_⟩
  obtain ⟨c, c1, rfl⟩ := Option.map_eq_some_iff.1 hl
  simpa using r2 Y c hY (by simpa using (y3 c c1).wraps)
theorem sum_spec (h : Knows x i s k) (j : Usize) (hj : j.val < k.ρ.N) :
    groups.copies.Source.sum x i s j ⦃ (Option.Rel (fun r y => Wraps 32 15 r.val y) · (k.sum j.val)) ⦄ := by
  have big := @usize_big
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -, -, hm, -⟩ := h3.nums
  obtain ⟨hi, hN⟩ := h.party
  have m9 : 7 ≤ m k.ρ ∧ m k.ρ ≤ 9 ∧ k.ρ.N ≤ 25 ∧ 1 ≤ k.ρ.h := by omega
  clear nums hm
  unfold groups.copies.Source.sum Seeds.sum
  refine spec_bind (class_polys hc) fun n hn => spec_bind (zeros_spec _ (fun _ => rfl) _ rfl n) fun v hv => ?_
  rw [hn] at hv
  simp only [wipe.Wiped.new, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  split_ifs with c d d
  · refine spec_bind (one_shl i (by omega)) fun a ha => spec_bind (one_shl i (by omega)) fun b hb => ?_
    rw [hi, ← d] at ha hb
    have sz := size_pow (u := j.val) (by omega)
    refine spec_bind (copy_spec h a b (by rw [ha]; omega) ⟨by rw [hb]; exact Nat.pow_lt_pow_right (by norm_num) hj,
      by rw [hb, d, Nat.testBit_two_pow_self], by rw [hb]; omega⟩ _ hv.1) ?_
    rintro ⟨good, y⟩ ⟨y1, y2, y3⟩
    rw [ha, hb] at y2 y3
    exact rel_of (a := (⟨y⟩ : alloc.vec.Vec SignedPoly)) y2 fun w e => (y3 w e).wraps
  · exact absurd (by rw [← c, hi]) d
  · exact absurd (UScalar.eq_of_val_eq (by omega)) c
  refine spec_bind (class_m hc) fun a ha => ?_
  step as ⟨e, he⟩
  let L (z : ℕ) := ((List.range' 2 (z - 2)).filterMap (firstWith k.ρ · k.i j.val)).mapM fun y => k.copy y.1 y.2
  have main : groups.copies.Source.sum_loop ⟨2#usize, e⟩ x.class x.sid x.salt x.shapes i s j v true ⦃ r good =>
      (good = true ↔ (L e.val).isSome) ∧ ∀ l ∈ L e.val, Wraps 32 15 r.val l.sum ⦄ := by
    unfold groups.copies.Source.sum_loop
    refine index_loop _ (fun z (y : alloc.vec.Vec SignedPoly × Bool) => 2 ≤ z ∧ y.1.val.length = 15 ∧
      (y.2 = true ↔ (L z).isSome) ∧ ∀ l ∈ L z, Wraps 32 15 y.1.val l.sum) _ _ _ _ (by simp; omega)
      ⟨le_rfl, hv.1, by simp [L], fun l hl => by obtain rfl : [] = l := by simpa [L] using hl
                                                 exact hv.wraps⟩ ?_ ?_
    · rintro z it it' ⟨r, good⟩ hz en ⟨r0, r1, r2, r3⟩
      dsimp only at r1 r2 r3
      simp only [groups.copies.Source.sum_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (add_first_spec h j z ⟨hj, d⟩ ⟨r0, by omega⟩ _ r1) ?_
      rintro ⟨b, y⟩ ⟨y1, y2, y3⟩
      have eL : L (z.val + 1) = (L z.val).bind fun u =>
          ((firstWith k.ρ z.val k.i j.val).toList.mapM fun y => k.copy y.1 y.2).map (u ++ ·) := by
        simp only [L]
        rw [show z.val + 1 - 2 = z.val - 2 + 1 by omega, List.range'_concat, List.filterMap_append, mapM_app,
          show 2 + 1 * (z.val - 2) = z.val by omega]
        congr 2
      refine (spec_ok _).2 ⟨_, rfl, by omega, y1, ?_, fun l hl => ?_⟩
      · dsimp only at y2 ⊢
        rw [eL, Bool.and_eq_true, r2, y2]
        cases L z.val <;> simp
      · rw [eL] at hl
        obtain ⟨u, hu, hl⟩ := Option.bind_eq_some_iff.1 hl
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hl
        rw [List.sum_append]
        exact y3 w hw _ (r3 u hu)
    · rintro it it' ⟨r, good⟩ en ⟨-, -, r2, r3⟩
      simp only [groups.copies.Source.sum_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r2, r3⟩
  refine spec_bind main ?_
  rintro ⟨r, good⟩ ⟨r1, r2⟩
  have eL : L e.val = ((List.range' 2 (m k.ρ - 1)).filterMap (firstWith k.ρ · k.i j.val)).mapM fun y => k.copy y.1 y.2 := by
    simp only [L]; rw [show e.val - 2 = m k.ρ - 1 by omega]
  rw [← eL]
  refine rel_of (r1.trans (by cases L e.val <;> simp)) fun w q => ?_
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 q
  exact r2 l hl
theorem put_sums_spec (h : Knows x i s k) (all : alloc.vec.Vec U8) (ha : all.val = []) : groups.copies.Source.put_sums x i s all
    ⦃ good r => r.length ≤ 2 ^ 20 ∧ (good = true ↔ ((List.range k.ρ.N).mapM k.sum).isSome) ∧
      ∀ l ∈ (List.range k.ρ.N).mapM k.sum, bytes r.val = l.flatMap (words k.ρ) ⦄ := by
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -⟩ := h3.nums
  unfold groups.copies.Source.put_sums groups.copies.Source.put_sums_loop
  refine spec_bind (class_n hc) fun n hn => ?_
  refine index_loop _ (fun j (y : alloc.vec.Vec U8 × Bool) => y.1.val.length ≤ 15360 * j ∧
    (y.2 = true ↔ ((List.range j).mapM k.sum).isSome) ∧ ∀ l ∈ (List.range j).mapM k.sum, bytes y.1.val = l.flatMap (words k.ρ))
    _ _ _ _ (by simp) ⟨by simp [ha], by simp, fun l hl => by obtain rfl : [] = l := by simpa using hl
                                                             simp [ha]⟩ ?_ ?_
  · rintro j it it' ⟨r, good⟩ hj en ⟨r1, r2, r3⟩
    dsimp only at r1 r2 r3
    simp only [groups.copies.Source.put_sums_loop.body, en, bind_tc_ok, groups.copies.Source.put_sum, bind_assoc]
    refine spec_bind (sum_spec h j (by omega)) fun o ho => ?_
    rw [List.range_succ, mapM_app, mapM_one]
    generalize k.sum j.val = A at ho
    cases ho with
    | none =>
      simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by cases (List.range j.val).mapM k.sum <;> simp, fun l hl => by
        cases e : (List.range j.val).mapM k.sum <;> simp [e] at hl⟩
    | @some w Y hw =>
      simp only [bind_assoc]
      refine spec_bind (put_words_spec h3 _ (Y := Y) (by simpa using hw) r (by show r.val.length ≤ _; omega)) fun r' ⟨a1, a2⟩ => ?_
      simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by have : r'.val.length = r.val.length + 15360 := a2; dsimp only; omega, ?_, fun l hl => ?_⟩
      · dsimp only; rw [Bool.and_true, r2]
        cases (List.range j.val).mapM k.sum <;> simp
      · obtain ⟨u, hu, hl⟩ := Option.bind_eq_some_iff.1 hl
        obtain rfl := Option.some.inj hl
        dsimp only
        rw [a1, r3 u hu]; simp
  · rintro it it' ⟨r, good⟩ en ⟨r1, r2, r3⟩
    simp only [groups.copies.Source.put_sums_loop.body, en, bind_tc_ok]
    rw [hn] at r1 r2 r3
    exact (spec_ok _).2 ⟨_, rfl, by show r.val.length ≤ _; dsimp only at r1; omega, r2, r3⟩
end Refine.RimeEarned.Groups

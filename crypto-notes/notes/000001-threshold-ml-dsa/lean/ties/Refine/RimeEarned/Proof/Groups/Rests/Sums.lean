import Refine.RimeEarned.Proof.Groups.Rests.Small
/-! # The weighted sums of copies -/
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
theorem add_windows_spec (h : Knows x i s k) (Z : U32) (hZ : Z.val < 2 ^ k.ρ.N ∧ 1 ≤ size Z.val ∧ size Z.val ≤ m k.ρ)
    (sum : Slice Long) (h0 : sum.length = 15) : groups.rests.Source.add_windows x i s Z sum ⦃ good r => r.length = 15 ∧
      (good = true ↔ k.Good Z.val) ∧ (k.Good Z.val → ∀ A, Wraps 64 15 sum.val A →
        Wraps 64 15 r.val fun p => A p + k.term (W k.ρ k.ρ.T (size Z.val) 1) Z.val p) ⦄ := by
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -, -, hm, -⟩ := h3.nums
  obtain ⟨hi, hN⟩ := h.party
  have b : k.ρ.N ≤ 25 ∧ 3 ≤ k.ρ.h ∧ k.ρ.h ≤ 5 ∧ m k.ρ ≤ 9 := by omega
  clear nums hm
  unfold groups.rests.Source.add_windows
  refine spec_bind (class_h hc) fun hh e1 => spec_bind (windows_spec Z hh (by omega)) fun list hL => spec_bind (class_t hc) fun t et => ?_
  refine spec_bind (class_weights hc t (.inl et)) fun a ha => spec_bind (ones_spec Z) fun c ⟨_, ec⟩ => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i5, e5⟩
  refine spec_bind (array_index a i5 (by simp; omega)) fun a1 ha1 => spec_bind (array_index a1 0#usize (by simp)) fun w hw => ?_
  have ew : w.val = W k.ρ k.ρ.T (size Z.val) 1 := by
    rw [hw, ha1, show (0#usize).val = 0 from rfl, ha _ (by omega) 0 (by omega), et]; congr 1; omega
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  rw [e1] at hL
  let L (j : ℕ) := ((nats list.val).take j).filter (·.testBit k.i)
  unfold groups.rests.Source.add_windows_loop
  refine index_loop _ (fun j (y : Slice Long × Bool × alloc.vec.Vec SignedPoly) => y.1.length = 15 ∧ y.2.2.val.length = 15 ∧
    (y.2.1 = true ↔ ∀ H ∈ L j, (k.copy Z.val H).isSome) ∧ ((∀ H ∈ L j, (k.copy Z.val H).isSome) → ∀ A, Wraps 64 15 sum.val A →
      Wraps 64 15 y.1.val fun p => A p + ((L j).map fun H => w.val * (k.copy Z.val H).getD 0 p).sum)) _ _ _ _ (by simp)
    ⟨h0, by rw [hv]; simpa using h0, by simp [L], fun _ A hA => by simpa [L] using hA⟩ ?_ ?_
  · rintro j it it' ⟨r, good, y⟩ hj en ⟨r1, r2, r3, r4⟩
    have hj : j.val < list.val.length := by simpa using hj
    dsimp only at r1 r2 r3 r4
    simp only [groups.rests.Source.add_windows_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_read list j hj) fun H hH => spec_bind (bit_one H i (by omega)) fun o ho => ?_
    have eH : (nats list.val)[j.val]! = H.val := by rw [word_get, hH]
    have eL : L (j.val + 1) = L j.val ++ if H.val.testBit k.i then [H.val] else [] := by
      simp only [L]
      rw [take_succ_get _ _ (by simpa using hj), eH, List.filter_append]
      split_ifs with c <;> simp [c]
    rw [hi] at ho
    split_ifs with c
    · rw [if_pos (ho.1 c)] at eL
      refine spec_bind (vec_read list j hj) fun H' hH' => ?_
      obtain rfl : H = H' := hH.trans hH'.symm
      obtain ⟨w1, w2⟩ := mem_windows (by omega) Z.hBounds (hL ▸ eH ▸ get_mem (l := nats list.val) (by simpa using hj))
      refine spec_bind (copy_spec h Z H hZ.2 ⟨lt_of_bits fun u b => bit_lt hZ.1 (sub_iff.1 w1 u b), ho.1 c, w2⟩ _ r2) ?_
      rintro ⟨g, y'⟩ ⟨y1, y2, y3⟩
      refine spec_bind (add64_spec r w _ r1 (by simpa using y1)) fun r' ⟨q1, q2⟩ => ?_
      rw [eL]
      refine (spec_ok _).2 ⟨_, rfl, q1, y1, by
        dsimp only; rw [Bool.and_eq_true, r3, y2, List.forall_mem_append, List.forall_mem_singleton], fun G A hA => ?_⟩
      rw [List.forall_mem_append, List.forall_mem_singleton, Option.isSome_iff_exists] at G
      obtain ⟨G, B, hB⟩ := G
      have := q2 _ B (r4 G A hA) (by simpa using y3 B hB)
      simpa only [List.map_append, List.sum_append, add_assoc, hB, List.map_singleton, List.sum_singleton, Option.getD_some] using this
    · rw [if_neg (mt ho.2 c), List.append_nil] at eL
      rw [eL]
      exact (spec_ok _).2 ⟨_, rfl, r1, r2, r3, r4⟩
  · rintro it it' ⟨r, good, y⟩ en ⟨r1, -, r3, r4⟩
    simp only [groups.rests.Source.add_windows_loop.body, en, bind_tc_ok]
    have eL : L (alloc.vec.Vec.len list).val = k.mine Z.val := by simp only [L]; rw [List.take_of_length_le (by simp), hL]; rfl
    rw [eL, ew] at r4; rw [eL] at r3
    exact (spec_ok _).2 ⟨_, rfl, r1, r3, r4⟩
theorem add_large_spec (h : Knows x i s k) {S : ℕ} (hS : Serves k S) (Y : U32) (hY : Y.val = all k.ρ.N ^^^ S) (sum : Slice Long)
    (h0 : sum.length = 15) : groups.rests.Source.add_large x i s Y sum ⦃ good r => r.length = 15 ∧
      (good = true ↔ ∀ a ∈ parts Y.val 0, k.Good (a ||| 2 ^ k.i)) ∧ ((∀ a ∈ parts Y.val 0, k.Good (a ||| 2 ^ k.i)) → ∀ A, Wraps 64 15 sum.val A →
        Wraps 64 15 r.val fun p => A p + ∑ a ∈ parts Y.val 0, k.term (W k.ρ k.ρ.T (size a + 1) 1) (a ||| 2 ^ k.i) p) ⦄ := by
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨hi, hN⟩ := h.party
  have i32 : k.i < 32 := by have := h3.nums; omega
  unfold groups.rests.Source.add_large groups.rests.Source.add_large_loop
  refine loop.spec_decr_nat (fun y : Slice Long × U32 × Bool => y.2.1.val) (fun y => y.1.length = 15 ∧ y.2.1.val &&& Y.val = y.2.1.val ∧
    (y.2.2 = true ↔ ∀ a ∈ parts Y.val y.2.1.val, k.Good (a ||| 2 ^ k.i)) ∧ ((∀ a ∈ parts Y.val y.2.1.val, k.Good (a ||| 2 ^ k.i)) →
      ∀ A, Wraps 64 15 sum.val A → Wraps 64 15 y.1.val fun p => A p +
        ∑ a ∈ parts Y.val y.2.1.val, k.term (W k.ρ k.ρ.T (size a + 1) 1) (a ||| 2 ^ k.i) p)) _ _ _ ?_
    ⟨h0, Nat.and_self _, by simp [parts_top], fun _ A hA => by simpa [parts_top] using hA⟩
  rintro ⟨r, a, good⟩ ⟨r1, r2, r3, r4⟩
  dsimp only at r1 r2 r3 r4
  show groups.rests.Source.add_large_loop.body x i s Y r a good ⦃ _ ⦄
  unfold groups.rests.Source.add_large_loop.body
  by_cases z : a.val = 0
  · rw [if_neg (by simpa [UScalar.eq_equiv] using z)]
    rw [z] at r3 r4
    exact (spec_ok _).2 ⟨r1, r3, r4⟩
  rw [if_pos (by simpa [UScalar.eq_equiv] using z)]
  obtain ⟨n1, n2⟩ := parts_next r2 z
  have le : (a.val - 1) &&& Y.val ≤ a.val - 1 := Nat.and_le_left
  refine spec_bind (ones_spec a) fun c ⟨_, ec⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (class_small hc) fun t et => ?_
  have mid : (if UScalar.cast .Usize c ≥ t then do
      let i4 ← 1#u32 <<< i
      let (b, sum2) ← groups.rests.Source.add_windows x i s (a ||| i4) r
      ok (sum2, good && b) else ok (r, good)) ⦃ r' good' => r'.length = 15 ∧
      (good' = true ↔ ∀ u ∈ parts Y.val ((a.val - 1) &&& Y.val), k.Good (u ||| 2 ^ k.i)) ∧
      ((∀ u ∈ parts Y.val ((a.val - 1) &&& Y.val), k.Good (u ||| 2 ^ k.i)) → ∀ A, Wraps 64 15 sum.val A → Wraps 64 15 r'.val fun p => A p +
        ∑ u ∈ parts Y.val ((a.val - 1) &&& Y.val), k.term (W k.ρ k.ρ.T (size u + 1) 1) (u ||| 2 ^ k.i) p) ⦄ := by
    rw [n1]
    split_ifs with c1 c2 c2
    · obtain ⟨-, p2, p3, p4, -⟩ := part_facts h3 hN hS (hY ▸ r2) (by omega)
      refine spec_bind (one_shl i (by omega)) fun o ho => ?_
      have eZ : (a ||| o).val = a.val ||| 2 ^ k.i := by rw [UScalar.val_or, ho, hi]
      refine spec_bind (add_windows_spec h _ (by rw [eZ]; omega) r r1) ?_
      rintro ⟨g, r'⟩ ⟨y1, y2, y3⟩
      rw [eZ] at y2 y3
      refine (spec_ok _).2 ⟨y1, by rw [Bool.and_eq_true, r3, y2, forall_mem_insert, and_comm], fun G A hA => ?_⟩
      rw [forall_mem_insert] at G
      have := y3 G.1 _ (r4 G.2 A hA)
      simpa only [sum_insert n2, p3, add_assoc, add_comm, add_left_comm] using this
    · exact absurd (by have : t.val ≤ (UScalar.cast .Usize c).val := c1; omega) c2
    · exact absurd (show t.val ≤ (UScalar.cast .Usize c).val by omega) c1
    · exact (spec_ok _).2 ⟨r1, r3, r4⟩
  refine spec_bind mid ?_
  rintro ⟨r', good'⟩ ⟨q1, q2, q3⟩
  step as ⟨i4, e4⟩
  have e : (i4 &&& Y).val = (a.val - 1) &&& Y.val := by rw [UScalar.val_and, e4]
  rw [← e] at q2 q3
  exact ⟨q1, by rw [← UScalar.val_and, UScalar.val_and, e, Nat.and_assoc, Nat.and_self], q2, q3, by omega⟩
omit [rime_earned.Ext] in
theorem mapM_if {α β : Type} (f : α → Option β) (P : α → Prop) (g : α → β) : ∀ l : List α,
    (∀ a ∈ l, f a = if P a then some (g a) else none) → l.mapM f = if ∀ a ∈ l, P a then some (l.map g) else none
  | [], _ => by simp
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, mapM_if f P g l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    by_cases c : P a
    · by_cases d : ∀ a ∈ l, P a
      · rw [if_pos c, if_pos d, if_pos (List.forall_mem_cons.2 ⟨c, d⟩)]; rfl
      · rw [if_pos c, if_neg d, if_neg fun e => d (List.forall_mem_cons.1 e).2]; rfl
    · rw [if_neg c, if_neg (c := ∀ b ∈ a :: l, P b) fun e => c (List.forall_mem_cons.1 e).1]; rfl
theorem sums_spec (h : Knows x i s k) (sets : Slice U32) (hl : sets.length ≤ 8) (hs : ∀ S ∈ nats sets.val, Serves k S)
    (h1 : 1 ≤ sets.length := by simp) : groups.rests.Source.sums x i s sets ⦃ (Option.Rel (fun r (l : List (ℕ → ℤ)) =>
      Holds (15 * sets.length) r.val fun p => l[p / 3840]! (p % 3840)) · ((nats sets.val).mapM k.total)) ⦄ := by
  have big := @usize_big
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨hi, hN⟩ := h.party
  have N25 : k.ρ.N ≤ 25 := by have := h3.nums; omega
  simp only [Slice.length] at hl h1 ⊢
  let A (z : ℕ) := (List.range' 1 z).flatMap k.smalls
  let small (z S p : ℕ) := ((A z).map fun Z => k.term (W k.ρ (size S) (size Z) (size (Z &&& S))) Z p).sum
  let large (S p : ℕ) := ∑ a ∈ parts (all k.ρ.N ^^^ S) 0, k.term (W k.ρ k.ρ.T (size a + 1) 1) (a ||| 2 ^ k.i) p
  let B (S : ℕ) := ∀ a ∈ parts (all k.ρ.N ^^^ S) 0, k.Good (a ||| 2 ^ k.i)
  unfold groups.rests.Source.sums
  refine spec_bind (class_polys hc) fun q hq => spec_bind (class_n hc) fun n hn => spec_bind (all_spec n (by omega)) fun al ha => ?_
  have ls : (Slice.len sets).val = sets.val.length := by simp
  step as ⟨i3, e3⟩
  rw [hq, ls] at e3
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl i3) fun v hv => ?_
  rw [e3] at hv
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (class_small hc) fun t et => ?_
  step as ⟨i5, e5⟩
  have first : groups.rests.Source.sums_loop0 ⟨1#usize, i5⟩ x.class x.sid x.salt x.shapes i s sets v true ⦃ r good =>
      r.val.length = 15 * sets.val.length ∧ (good = true ↔ ∀ Z ∈ A 3, k.Good Z) ∧ ((∀ Z ∈ A 3, k.Good Z) →
        Blocks sets.val.length r.val fun a => small 3 (nats sets.val)[a]!) ⦄ := by
    unfold groups.rests.Source.sums_loop0
    refine index_loop _ (fun z (y : alloc.vec.Vec Long × Bool) => 1 ≤ z ∧ y.1.val.length = 15 * sets.val.length ∧
      (y.2 = true ↔ ∀ Z ∈ A (z - 1), k.Good Z) ∧ ((∀ Z ∈ A (z - 1), k.Good Z) →
        Blocks sets.val.length y.1.val fun a => small (z - 1) (nats sets.val)[a]!)) _ _ _ _ (by simp; omega)
      ⟨le_rfl, hv.1, by simp [A], fun _ => ⟨hv.1, fun a c p hp => by
        have := hv.2 (3840 * a + p) (by omega)
        rw [show (3840 * a + p) / 256 = 15 * a + p / 256 by omega, show (3840 * a + p) % 256 = p % 256 by omega] at this
        rw [this]; rfl⟩⟩ ?_ ?_
    · rintro z it it' ⟨r, good⟩ hz en ⟨r0, r1, r2, r3⟩
      dsimp only at r1 r2 r3
      simp only [groups.rests.Source.sums_loop0.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (add_small_spec h z ⟨r0, by omega⟩ sets hl hs _ r1) ?_
      rintro ⟨g, r'⟩ ⟨y1, y2, y3⟩
      have eA : A (z.val + 1 - 1) = A (z.val - 1) ++ k.smalls z.val := by
        simp only [A]
        rw [show z.val + 1 - 1 = z.val - 1 + 1 by omega, List.range'_concat, List.flatMap_append, show 1 + 1 * (z.val - 1) = z.val by omega]
        simp
      refine (spec_ok _).2 ⟨_, rfl, by omega, y1, by dsimp only; rw [eA, Bool.and_eq_true, r2, y2, List.forall_mem_append], fun G => ?_⟩
      rw [eA, List.forall_mem_append] at G
      exact (y3 G.2 _ (r3 G.1)).congr fun a _ p => by simp only [small, eA, List.map_append, List.sum_append]
    · rintro it it' ⟨r, good⟩ en ⟨-, r1, r2, r3⟩
      simp only [groups.rests.Source.sums_loop0.body, en, bind_tc_ok]
      rw [show i5.val - 1 = 3 by omega] at r2 r3
      exact (spec_ok _).2 ⟨_, rfl, r1, r2, r3⟩
  refine spec_bind first ?_
  rintro ⟨v1, g1⟩ ⟨a1, a2, a3⟩
  have second : groups.rests.Source.sums_loop1 ⟨0#usize, sets.len⟩ x.class x.sid x.salt x.shapes i s sets q al v1 g1 ⦃ r good =>
      (good = true ↔ (∀ Z ∈ A 3, k.Good Z) ∧ ∀ a < sets.val.length, B (nats sets.val)[a]!) ∧ (good = true →
        Blocks sets.val.length r.val fun a p => small 3 (nats sets.val)[a]! p + large (nats sets.val)[a]! p) ⦄ := by
    unfold groups.rests.Source.sums_loop1
    refine index_loop _ (fun j (y : alloc.vec.Vec Long × Bool) => y.1.val.length = 15 * sets.val.length ∧
      (y.2 = true ↔ (∀ Z ∈ A 3, k.Good Z) ∧ ∀ a < j, B (nats sets.val)[a]!) ∧ (y.2 = true → Blocks sets.val.length y.1.val fun a p =>
        small 3 (nats sets.val)[a]! p + if a < j then large (nats sets.val)[a]! p else 0)) _ _ _ _ (by simp)
      ⟨a1, by simpa using a2, fun G => (a3 (a2.1 G)).congr fun a _ p => by simp⟩ ?_ ?_
    · rintro a it it' ⟨r, good⟩ ha' en ⟨r1, r2, r3⟩
      have ha' : a.val < sets.val.length := by simpa using ha'
      dsimp only at r1 r2 r3
      simp only [groups.rests.Source.sums_loop1.body, en, bind_tc_ok, lift]
      refine spec_bind (slice_read sets a ha') fun S hS => ?_
      have eS : (nats sets.val)[a.val]! = S.val := by rw [word_get, hS]
      have sv : Serves k S.val := hs _ (eS ▸ get_mem (by simpa using ha'))
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      rw [hq] at e6 e8
      rw [e7] at e8
      simp only [alloc.vec.Vec.index_mut, bind_assoc]
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i6, i8⟩ r.slice (by show i6.val ≤ i8.val; omega)
        (by show i8.val ≤ r.val.length; omega)) ?_
      rintro ⟨u, back⟩ ⟨t1, t2, t3⟩
      dsimp only at t1 t2 t3
      have eY : (al ^^^ S).val = all k.ρ.N ^^^ S.val := by rw [UScalar.val_xor, ha, hn]
      have lift' {β : Type} (f : Slice Long × (Slice Long → alloc.vec.Vec Long) → Result β) (P : β → Prop) (y) (hf : f y ⦃ P ⦄) :
        (pure y >>= f) ⦃ P ⦄ := by simpa using hf
      refine lift' _ _ _ (spec_bind (add_large_spec h sv _ eY u (by omega)) ?_)
      rintro ⟨g, u'⟩ ⟨y1, y2, y3⟩
      rw [eY] at y2 y3
      have eb : (back u').val = r.val.setSlice! (15 * a.val) u'.val := by rw [t3, Slice.setSlice!_val, e6]; rfl
      refine (spec_ok _).2 ⟨_, rfl, (congrArg List.length eb).trans (set_len r1 ha' y1), by
        dsimp only; rw [Bool.and_eq_true, r2, y2, Nat.forall_lt_succ_right, eS, and_assoc], fun G => ?_⟩
      dsimp only at G
      rw [Bool.and_eq_true] at G
      have g := (r3 G.1).get ha'
      rw [← e6, ← e8, show List.slice i6.val i8.val r.val = u.val from t1.symm] at g
      show Blocks _ (back u').val _
      rw [eb]
      refine ((r3 G.1).set ha' (y3 (y2.1 G.2) _ g)).congr fun b _ p => ?_
      by_cases c : b = a.val
      · subst c; simp [eS, large]
      · rw [Function.update_of_ne c]; simp only [show b < a.val + 1 ↔ b < a.val by omega]
    · rintro it it' ⟨r, good⟩ en ⟨-, r2, r3⟩
      simp only [groups.rests.Source.sums_loop1.body, en, bind_tc_ok]
      rw [ls] at r2 r3
      exact (spec_ok _).2 ⟨_, rfl, r2, fun G => (r3 G).congr fun a c p => by rw [if_pos c]⟩
  refine spec_bind second ?_
  rintro ⟨v2, g2⟩ ⟨b1, b2⟩
  have e := mapM_if k.total (fun S => (∀ Z ∈ A 3, k.Good Z) ∧ B S) (fun S p => small 3 S p + large S p) (nats sets.val) fun S hS => by
    rw [total_eq h3 hN (hs S hS)]; congr
  have iff : g2 = true ↔ ∀ S ∈ nats sets.val, (∀ Z ∈ A 3, k.Good Z) ∧ B S := b1.trans
    ⟨fun G S hS => ⟨G.1, by
      obtain ⟨a, c, rfl⟩ := List.getElem_of_mem hS
      rw [← getElem!_pos]; exact G.2 a (by simpa using c)⟩,
    fun G => ⟨(G _ (get_mem (j := 0) (by rw [nats_length]; omega))).1, fun a c => (G _ (get_mem (by simpa using c))).2⟩⟩
  refine rel_of (by rw [e, iff]; split_ifs with c; exacts [iff_of_true c rfl, iff_of_false c (by simp)]) fun l hl' => ?_
  rw [e] at hl'
  split_ifs at hl' with c
  · obtain rfl := Option.some.inj hl'
    obtain ⟨d1, d2⟩ := b2 (iff.2 c)
    refine ⟨d1, fun p hp => ?_⟩
    have lt : p / 3840 < sets.val.length := by omega
    have mem := get_mem (l := nats sets.val) (j := p / 3840) (by simpa using lt)
    have w := d2 (p / 3840) lt (p % 3840) (by omega)
    rw [show 15 * (p / 3840) + p % 3840 / 256 = p / 256 by omega, show p % 3840 % 256 = p % 256 by omega] at w
    have le := total_le h3 hN (hs _ mem) (y := fun p' => small 3 (nats sets.val)[p / 3840]! p' + large (nats sets.val)[p / 3840]! p')
      (by rw [total_eq h3 hN (hs _ mem), if_pos (c _ mem)]; rfl) (p % 3840)
    dsimp only at le w ⊢
    rw [getElem!_pos (List.map _ _) _ (by simpa using lt), List.getElem_map, ← getElem!_pos (nats sets.val) _ (by simpa using lt)]
    generalize small 3 _ _ + large _ _ = Y at le w ⊢
    generalize (v2.val[p / 256]!).val[p % 256]! = u at w ⊢
    have : -2 ^ 63 ≤ u.val ∧ u.val < 2 ^ 63 := by scalar_tac
    have := w.dvd
    rw [abs_le] at le
    omega
  · cases hl'
end Refine.RimeEarned.Groups

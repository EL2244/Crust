import Refine.RimeEarned.Proof.Groups.Copies
import Refine.RimeEarned.Proof.Groups.Rests.Counts
/-! # Blocks of sums, and the copies of small sets -/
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
abbrev Long := Array I64 256#usize
theorem add64_spec (sum : Slice Long) (w : I64) (y : Slice SignedPoly) (h1 : sum.length = 15) (h2 : y.length = 15) :
    groups.rests.add sum w y ⦃ r => r.length = 15 ∧
      ∀ A B, Wraps 64 15 sum.val A → Holds 15 y.val B → Wraps 64 15 r.val fun p => A p + w.val * B p ⦄ := by
  have h1 : sum.val.length = 15 := h1
  have h2 : y.val.length = 15 := h2
  unfold groups.rests.add groups.rests.add_loop0
  refine spec_mono (fill_list (·.val) _ (fun l (a : Long) => ∀ c < 256, (a.val[c]!).val ≡ ((sum.val[l]!).val[c]!).val +
    w.val * ((y.val[l]!).val[c]!).val [ZMOD 2 ^ 64]) _ _ sum (by simp) (by simp) ?_ ?_) ?_
  · intro l it it' z _ hl en lz _ hz
    have hl : l.val < 15 := by simpa [h1] using hl
    simp only [groups.rests.add_loop0.body, en, bind_tc_ok]
    unfold groups.rests.add_loop0_loop0
    refine spec_bind (row_loop (·.val) _ (fun c (u : I64) => u.val ≡ ((sum.val[l.val]!).val[c]!).val +
      w.val * ((y.val[l.val]!).val[c]!).val [ZMOD 2 ^ 64]) l.val z (by omega) ?_ ?_) fun r ⟨a, a1, a2⟩ => (spec_ok _).2 ⟨_, a, a1, a2, rfl⟩
    · intro c it it' t hc en lt ht
      rw [hz _ (.inr le_rfl)] at ht
      simp only [groups.rests.add_loop0_loop0.body, en, bind_tc_ok, lift]
      refine spec_bind (slice_read t l (by omega)) fun a ha => spec_bind (array_index a c (by simpa using hc)) fun d hd => ?_
      refine spec_bind (slice_read y l (by omega)) fun a' ha' => spec_bind (array_index a' c (by simpa using hc)) fun d' hd' => ?_
      step as ⟨v, back, hv, hback⟩
      step as ⟨v', hv'⟩
      refine ⟨_, _, v', ?_, by rw [hv', Array.set_val_eq, hv, getElem!_pos t.val _ (by omega)], by rw [hback, Slice.set_val_eq], rfl⟩
      rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, hd, ha, ht, ← ha', ← hd',
        show (core.convert.num.FromI64I32.from d').val = d'.val by simp]
      exact Int.ModEq.trans Int.bmod_emod (Int.ModEq.add_left _ Int.bmod_emod)
    · intro it it' t en
      simp only [groups.rests.add_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · intro it it' z en
    simp only [groups.rests.add_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨r1, r2, -⟩
    refine ⟨r1.trans h1, fun A B hA hB => ⟨r1.trans h1, fun p hp => ?_⟩⟩
    refine (r2 (p / 256) (by simp) (by simp [h1]; omega) _ (Nat.mod_lt _ (by norm_num))).trans ?_
    rw [hB.2 p hp]
    exact (hA.2 p hp).add_right _
/-- v holds n vectors, one after the other, modulo 2^64. -/
def Blocks (n : ℕ) (v : List Long) (F : ℕ → ℕ → ℤ) : Prop :=
  v.length = 15 * n ∧ ∀ a < n, ∀ p < 3840, ((v[15 * a + p / 256]!).val[p % 256]!).val ≡ F a p [ZMOD 2 ^ 64]
omit [rime_earned.Ext] in section
theorem Blocks.get {n v F} (h : Blocks n v F) {a : ℕ} (ha : a < n) : Wraps 64 15 (List.slice (15 * a) (15 * (a + 1)) v) (F a) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun p hp => ?_⟩
  rw [List.slice, List.getElem!_eq_getElem?_getD (l := List.take _ _), List.getElem?_take, if_pos (by omega), List.getElem?_drop,
    ← List.getElem!_eq_getElem?_getD]
  exact h.2 a ha p hp
theorem Blocks.set {n v F G u} (h : Blocks n v F) {a : ℕ} (ha : a < n) (hu : Wraps 64 15 u G) :
    Blocks n (v.setSlice! (15 * a) u) (Function.update F a G) := by
  have := h.1; have := hu.1
  rw [setSlice_fit _ _ _ (by omega)]
  refine ⟨by simp; omega, fun b hb p hp => ?_⟩
  rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.append_assoc]
  rcases lt_trichotomy b a with c | rfl | c
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos (by omega), ← List.getElem!_eq_getElem?_getD,
      Function.update_of_ne c.ne]
    exact h.2 b hb p hp
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega), List.length_take, min_eq_left (by omega),
      Nat.add_sub_cancel_left, ← List.getElem!_eq_getElem?_getD, Function.update_self]
    exact hu.2 p hp
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_take,
      min_eq_left (by omega), show 15 * a + u.length + (15 * b + p / 256 - 15 * a - u.length) = 15 * b + p / 256 by omega,
      ← List.getElem!_eq_getElem?_getD, Function.update_of_ne c.ne']
    exact h.2 b hb p hp
theorem Blocks.congr {n v F G} (h : Blocks n v F) (e : ∀ a < n, ∀ p, F a p = G a p) : Blocks n v G :=
  ⟨h.1, fun a ha p hp => e a ha p ▸ h.2 a ha p hp⟩
theorem set_len {v u : List Long} {n a : ℕ} (h : v.length = 15 * n) (ha : a < n) (hu : u.length = 15) :
    (v.setSlice! (15 * a) u).length = 15 * n := by rw [setSlice_fit _ _ _ (by omega)]; simp; omega
theorem word_get (l : List U32) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
end
theorem spread_spec (h : Knows x i s k) (Z : U32) (hZ : Z.val.testBit k.i = true ∧ size Z.val ≤ 3) (y : Slice SignedPoly) (hy : y.length = 15)
    (sets : Slice U32) (hl : sets.val.length ≤ 8) (hs : ∀ S ∈ nats sets.val, Serves k S) (sums : Slice Long) (h0 : sums.val.length = 15 * sets.val.length) :
    groups.rests.Source.spread x Z y sets sums ⦃ r => r.val.length = 15 * sets.val.length ∧ ∀ F B, Blocks sets.val.length sums.val F →
      Holds 15 y.val B → Blocks sets.val.length r.val fun a p =>
        F a p + W k.ρ (size (nats sets.val)[a]!) (size Z.val) (size (Z.val &&& (nats sets.val)[a]!)) * B p ⦄ := by
  have big := @usize_big
  have hc := h.source.cls
  have i32 : k.i < 32 := by have := hc.three.nums; have := h.party.2; omega
  have z1 := size_pos i32 hZ.1
  have ly : (Slice.len y).val = 15 := by simpa using hy
  unfold groups.rests.Source.spread
  refine spec_bind (ones_spec Z) fun c ⟨_, ec⟩ => ?_
  simp only [lift, bind_tc_ok]
  unfold groups.rests.Source.spread_loop
  refine index_loop _ (fun j (r : Slice Long) => r.val.length = 15 * sets.val.length ∧ ∀ F B, Blocks sets.val.length sums.val F →
    Holds 15 y.val B → Blocks sets.val.length r.val fun a p => if a < j then
      F a p + W k.ρ (size (nats sets.val)[a]!) (size Z.val) (size (Z.val &&& (nats sets.val)[a]!)) * B p else F a p) _ _ _ _ (by simp)
    ⟨h0, fun F B hF _ => hF.congr fun a _ p => by simp⟩ ?_ ?_
  · rintro a it it' r ha en ⟨r1, r2⟩
    have ha : a.val < sets.val.length := by simpa using ha
    simp only [groups.rests.Source.spread_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (slice_read sets a ha) fun S hS => spec_bind (ones_spec S) fun c1 ⟨_, e1⟩ => ?_
    have eS : (nats sets.val)[a.val]! = S.val := by rw [word_get, hS]
    have sv : Serves k S.val := hs _ (eS ▸ get_mem (by simpa using ha))
    refine spec_bind (class_weights hc _ (by rw [e1]; exact sv.2.2)) fun w hw => spec_bind (slice_read sets a ha) fun S' hS' => ?_
    obtain rfl : S = S' := hS.trans hS'.symm
    refine spec_bind (ones_spec _) fun c2 ⟨_, e2⟩ => ?_
    rw [UScalar.val_and] at e2
    have in1 : 1 ≤ size (Z.val &&& S.val) := size_pos i32 (by simp [hZ.1, sv.2.1])
    have in2 : size (Z.val &&& S.val) ≤ size Z.val := size_mono (by rw [Nat.and_comm Z.val, Nat.and_assoc, Nat.and_self])
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [ly] at e6 e8
    rw [e7] at e8
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i6, i8⟩ r (by show i6.val ≤ i8.val; omega)
      (by show i8.val ≤ r.val.length; omega)) ?_
    rintro ⟨t, back⟩ ⟨t1, t2, t3⟩
    dsimp only at t1 t2 t3
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    refine spec_bind (array_index w i9 (by simp; omega)) fun a1 ha1 => spec_bind (array_index a1 i10 (by simp; omega)) fun u hu => ?_
    have eu : u.val = W k.ρ (size S.val) (size Z.val) (size (Z.val &&& S.val)) := by
      rw [hu, ha1, hw _ (by omega) _ (by omega), e1]; congr 1 <;> omega
    refine spec_bind (add64_spec t u y (by omega) hy) fun t' ⟨q1, q2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun F B hF hB => ?_⟩
    · rw [t3, Slice.setSlice!_val, e6]; exact set_len r1 ha q1
    · rw [t3, Slice.setSlice!_val, e6]
      have g := (r2 F B hF hB).get ha
      rw [← e6, ← e8, ← t1] at g
      refine ((r2 F B hF hB).set ha (q2 _ B g hB)).congr fun b _ p => ?_
      by_cases c : b = a.val
      · subst c; simp [eS, eu]
      · rw [Function.update_of_ne c]; simp only [show b < a.val + 1 ↔ b < a.val by omega]
  · rintro it it' r en ⟨r1, r2⟩
    simp only [groups.rests.Source.spread_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r1, fun F B hF hB => (r2 F B hF hB).congr fun a ha p => if_pos (by simpa using ha)⟩
theorem add_small_spec (h : Knows x i s k) (z : Usize) (hz : 1 ≤ z.val ∧ z.val ≤ 3)
    (sets : Slice U32) (hl : sets.val.length ≤ 8) (hs : ∀ S ∈ nats sets.val, Serves k S) (sums : Slice Long) (h0 : sums.val.length = 15 * sets.val.length) :
    groups.rests.Source.add_small x i s z sets sums ⦃ good r => r.val.length = 15 * sets.val.length ∧
      (good = true ↔ ∀ Z ∈ k.smalls z.val, k.Good Z) ∧ ((∀ Z ∈ k.smalls z.val, k.Good Z) → ∀ F, Blocks sets.val.length sums.val F →
        Blocks sets.val.length r.val fun a p => F a p + ((k.smalls z.val).map fun Z =>
          k.term (W k.ρ (size (nats sets.val)[a]!) (size Z) (size (Z &&& (nats sets.val)[a]!))) Z p).sum) ⦄ := by
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -, -, hm, -⟩ := h3.nums
  obtain ⟨hi, hN⟩ := h.party
  have b : k.ρ.N ≤ 25 ∧ 3 ≤ k.ρ.h ∧ 3 ≤ m k.ρ := by omega
  clear nums hm
  unfold groups.rests.Source.add_small
  refine spec_bind (class_n hc) fun n hn => spec_bind (all_spec n (by omega)) fun a ha => spec_bind (one_shl i (by omega)) fun o ho => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i5, e5⟩
  have eO : (a ^^^ o).val = all k.ρ.N ^^^ 2 ^ k.i := by rw [UScalar.val_xor, ha, ho, hn, hi]
  refine spec_bind (subsets_spec _ i5 (by rw [eO]; exact (holding_one h3 hN).2)) fun more hm => ?_
  have eL : k.smalls z.val = (nats more.val).map (· ||| 2 ^ k.i) := by rw [hm, eO, e5]; rfl
  have lL : (k.smalls z.val).length = more.val.length := by rw [eL]; simp
  refine spec_bind (class_polys hc) fun q hq => spec_bind (rows_spec _ (fun _ => rfl) _ q) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold groups.rests.Source.add_small_loop
  refine index_loop _ (fun j (y : Slice Long × alloc.vec.Vec SignedPoly × Bool) => y.1.val.length = 15 * sets.val.length ∧
    y.2.1.val.length = 15 ∧ (y.2.2 = true ↔ ∀ Z ∈ (k.smalls z.val).take j, k.Good Z) ∧ ((∀ Z ∈ (k.smalls z.val).take j, k.Good Z) →
      ∀ F, Blocks sets.val.length sums.val F → Blocks sets.val.length y.1.val fun a p => F a p + (((k.smalls z.val).take j).map fun Z =>
        k.term (W k.ρ (size (nats sets.val)[a]!) (size Z) (size (Z &&& (nats sets.val)[a]!))) Z p).sum)) _ _ _ _ (by simp)
    ⟨h0, hv.trans hq, by simp, fun _ F hF => hF.congr fun a _ p => by simp⟩ ?_ ?_
  · rintro j it it' ⟨r, y, good⟩ hj en ⟨r1, r2, r3, r4⟩
    have hj : j.val < more.val.length := by simpa using hj
    dsimp only at r1 r2 r3 r4
    simp only [groups.rests.Source.add_small_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_read more j hj) fun u hu => spec_bind (one_shl i (by omega)) fun o' ho' => ?_
    have eZ : (k.smalls z.val)[j.val]! = (u ||| o').val := by
      rw [UScalar.val_or, ho', hi, hu, ← word_get, eL, getElem!_pos _ _ (by simpa using hj), getElem!_pos _ _ (by simpa using hj),
        List.getElem_map]
    obtain ⟨z1, z2, z3⟩ := (mem_smalls b.1 hN hz.1).1 (eZ ▸ get_mem (l := k.smalls z.val) (by omega))
    have mine : k.mine (u ||| o').val = [(u ||| o').val] := by rw [Seeds.mine, windows_small (by omega)]; simp [← UScalar.val_or, z2]
    refine spec_bind (copy_spec h _ _ (by omega) ⟨z1, z2, by omega⟩ _ r2) ?_
    rintro ⟨g, y'⟩ ⟨y1, y2, y3⟩
    have eG : k.Good (u ||| o').val ↔ (k.copy (u ||| o').val (u ||| o').val).isSome := by rw [Seeds.Good, mine]; simp
    refine spec_bind (spread_spec h _ ⟨z2, by omega⟩ _ (by simpa using y1) sets hl hs r r1) fun r' ⟨q1, q2⟩ => ?_
    rw [take_succ_get _ _ (by omega), eZ]
    refine (spec_ok _).2 ⟨_, rfl, q1, y1, by
      dsimp only; rw [Bool.and_eq_true, r3, y2, ← eG, List.forall_mem_append, List.forall_mem_singleton], fun G F hF => ?_⟩
    rw [List.forall_mem_append, List.forall_mem_singleton, eG, Option.isSome_iff_exists] at G
    obtain ⟨G, B, hB⟩ := G
    refine (q2 _ B (r4 G F hF) (by simpa using y3 B hB)).congr fun a _ p => ?_
    rw [List.map_append, List.sum_append, add_assoc]
    simp only [Seeds.term, mine, hB, List.map_singleton, List.sum_singleton, Option.getD_some]
  · rintro it it' ⟨r, y, good⟩ en ⟨r1, -, r3, r4⟩
    simp only [groups.rests.Source.add_small_loop.body, en, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lL])] at r3 r4
    exact (spec_ok _).2 ⟨_, rfl, r1, r3, r4⟩
end Refine.RimeEarned.Groups

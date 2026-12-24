import Refine.GlazeKeygen.Proof.Class
/-! # The root of a group -/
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

namespace Dw

/-- The seeds from place n on, of those sets of the list that hold A. -/
def pick (B : Bytes) (A : Finset ℕ) : List ℕ → ℕ → Bytes
  | [], _ => []
  | w :: L, n => (if ∀ u ∈ A, w.testBit u then slice B 32 n else []) ++ pick B A L (n + 1)
theorem pick_append (B A) (L L' : List ℕ) (n : ℕ) : pick B A (L ++ L') n = pick B A L n ++ pick B A L' (n + L.length) := by
  induction L generalizing n with
  | nil => simp [pick]
  | cons w L ih => simp only [List.cons_append, pick, ih, List.append_assoc, List.length_cons]; congr 3; omega
theorem pick_none {B A} {L : List ℕ} (h : ∀ w ∈ L, ¬ ∀ u ∈ A, w.testBit u) (n : ℕ) : pick B A L n = [] := by
  induction L generalizing n with
  | nil => rfl
  | cons w L ih => rw [pick, if_neg (h w (by simp)), ih fun x hx => h x (by simp [hx])]; rfl
theorem pick_map {B A A'} {L : List ℕ} (f : ℕ → ℕ) (h : ∀ w ∈ L, (∀ u ∈ A, (f w).testBit u) ↔ ∀ u ∈ A', w.testBit u) (n : ℕ) :
    pick B A (L.map f) n = pick B A' L n := by
  induction L generalizing n with
  | nil => rfl
  | cons w L ih => rw [List.map_cons, pick, pick, ih fun x hx => h x (by simp [hx]), if_congr (h w (by simp)) rfl rfl]
theorem pick_all (B) (L : List ℕ) (n : ℕ) : pick B ∅ L n = (B.drop (32 * n)).take (32 * L.length) := by
  induction L generalizing n with
  | nil => simp [pick]
  | cons w L ih =>
    rw [pick, if_pos (by simp), ih, slice, List.length_cons, show 32 * (L.length + 1) = 32 + 32 * L.length by omega, List.take_add, List.drop_drop]
    congr 3
theorem pick_flat (A) (f : ℕ → Bytes) (L : List ℕ) (hf : ∀ w ∈ L, (f w).length = 32) (pre : Bytes) (n : ℕ) (h : pre.length = 32 * n) :
    pick (pre ++ L.flatMap f) A L n = (L.filter fun w => ∀ u ∈ A, w.testBit u).flatMap f := by
  induction L generalizing pre n with
  | nil => rfl
  | cons w L ih =>
    have e := hf w (by simp)
    have := ih (fun x hx => hf x (by simp [hx])) (pre ++ f w) (n + 1) (by rw [List.length_append]; omega)
    rw [pick, List.flatMap_cons, ← List.append_assoc, this, slice, List.append_assoc, List.drop_left' h, List.take_left' e, List.filter_cons]
    split_ifs with c d d
    · rfl
    · exact absurd (decide_eq_true c) d
    · exact absurd (of_decide_eq_true d) c
    · rfl
theorem lex_len (l : List ℕ) (c : ℕ) : (lex l c).length = l.length.choose c := by
  induction l generalizing c with
  | nil => cases c <;> simp [lex]
  | cons p l ih => cases c <;> simp [lex, ih, Nat.choose_succ_succ]
theorem mem_run {p r c w : ℕ} (h : w ∈ lex (List.range' p r) c) : ∃ U : Finset ℕ, (∀ u ∈ U, p ≤ u ∧ u < p + r) ∧ U.card = c ∧ w = word U := by
  obtain ⟨U, h1, h2, h3⟩ := (Pingo.Rp.mem_lex' _ (List.nodup_range' ..) c w).1 h
  exact ⟨U, fun u hu => by simpa [List.mem_range'_1] using h1 hu, h2, h3.symm⟩
theorem add_word {p : ℕ} {U : Finset ℕ} (h : p ∉ U) : 2 ^ p + word U = word (insert p U) := by rw [word, word, Finset.sum_insert h]
theorem xor_word {p : ℕ} {A : Finset ℕ} (h : p ∈ A) : word A ^^^ 2 ^ p = word (A.erase p) := Nat.eq_of_testBit_eq fun u => by
  rw [Nat.testBit_xor, Bool.eq_iff_iff, testBit_word, Finset.mem_erase, Nat.testBit_two_pow]
  have := testBit_word A u
  by_cases c : p = u
  · subst c; simp [this.2 h]
  · simp [c, this, Ne.symm c]

variable [pingo.Keys]
theorem feed_spec {l} (seeds : Slice U8) (n : Usize) (hn : n.val ≤ 24) (r : ℕ) : ∀ (x M) (p left : Usize) (must : U32) (a : Usize) (A : Finset ℕ),
    Hx x l M → p.val + r = n.val → left.val ≤ 25 → must.val = word A → (∀ u ∈ A, p.val ≤ u ∧ u < n.val) → A.card ≤ left.val →
    32 * (a.val + r.choose left.val) ≤ seeds.val.length →
    draws.feed x seeds n p left must a ⦃ y => Hx y l (M ++ pick (bytes seeds.val) A (lex (List.range' p.val r) left.val) a.val) ⦄ := by
  have big := seeds.property
  have empty (r : ℕ) (x M) (p left : Usize) (must : U32) (a : Usize) (hx : Hx x l M) (hp : p.val + r = n.val) (hl : left.val ≤ 25) (hm : must = 0#u32)
      (hs : 32 * (a.val + r.choose left.val) ≤ seeds.val.length) : draws.feed x seeds n p left must a ⦃ y =>
      Hx y l (M ++ pick (bytes seeds.val) ∅ (lex (List.range' p.val r) left.val) a.val) ⦄ := by
    rw [draws.feed]
    step as ⟨after, ea⟩
    rw [if_pos hm]
    step as ⟨i, e0⟩
    step with choose_spec after left (by omega) hl as ⟨i1, e1⟩
    rw [show after.val = r by omega] at e1
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, es, _⟩
    refine spec_mono (Mldsa.absorb_spec x s hx.2) fun y hy => ⟨hx.1, ?_⟩
    rw [pick_all, lex_len, List.length_range', ← List.append_assoc]
    convert hy using 2
    rw [es, List.slice, e0, show i3.val - 32 * a.val = 32 * r.choose left.val by omega]; simp [bytes, List.map_take, List.map_drop]
  have zero {must : U32} {A : Finset ℕ} (hm : must.val = word A) : must = 0#u32 ↔ A = ∅ := by
    refine ⟨fun e => Finset.eq_empty_of_forall_notMem fun u hu => ?_, fun e => by subst e; simp [word] at hm; scalar_tac⟩
    have := (testBit_word A u).2 hu
    rw [← hm, e] at this; simp at this
  induction r with
  | zero =>
    intro x M p left must a A hx hp hl hm hA hc hs
    have : A = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by have := hA u hu; omega
    subst this
    exact empty 0 x M p left must a hx hp hl ((zero hm).2 rfl) hs
  | succ r ih =>
    intro x M p left must a A hx hp hl hm hA hc hs
    by_cases z : must = 0#u32
    · obtain rfl := (zero hm).1 z
      exact empty _ x M p left must a hx hp hl z hs
    have ne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => z ((zero hm).2 e)
    obtain ⟨c, ec⟩ : ∃ c, left.val = c + 1 := ⟨left.val - 1, by have := ne.card_pos; omega⟩
    rw [ec, Nat.choose_succ_succ'] at hs
    have split : lex (List.range' p.val (r + 1)) left.val = (lex (List.range' (p.val + 1) r) c).map (2 ^ p.val + ·) ++ lex (List.range' (p.val + 1) r) left.val := by
      rw [ec]; rfl
    have len : ((lex (List.range' (p.val + 1) r) c).map (2 ^ p.val + ·)).length = r.choose c := by rw [List.length_map, lex_len, List.length_range']
    have first (A' : Finset ℕ) (e : ∀ u, u ≠ p.val → (u ∈ A ↔ u ∈ A')) (h' : p.val ∉ A') (n : ℕ) :
        pick (bytes seeds.val) A ((lex (List.range' (p.val + 1) r) c).map (2 ^ p.val + ·)) n = pick (bytes seeds.val) A' (lex (List.range' (p.val + 1) r) c) n := by
      refine pick_map _ (fun w hw => ?_) n
      obtain ⟨U, h1, -, rfl⟩ := mem_run hw
      rw [add_word fun h => by have := h1 _ h; omega]
      simp only [testBit_word, Finset.mem_insert]
      refine ⟨fun h u hu => (h u ((e u fun q => h' (q ▸ hu)).2 hu)).resolve_left fun q => h' (q ▸ hu), fun h u hu => ?_⟩
      by_cases q : u = p.val
      · exact .inl q
      · exact .inr (h u ((e u q).1 hu))
    have skip (y N) (hy : Hx y l N) (hp' : p.val ∉ A) : draws.skip y seeds n p left must a ⦃ z =>
        Hx z l (N ++ pick (bytes seeds.val) A (lex (List.range' (p.val + 1) r) left.val) (a.val + r.choose c)) ⦄ := by
      rw [draws.skip]
      step as ⟨i, e0⟩
      split_ifs with g
      · step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step with choose_spec i3 i4 (by omega) (by omega) as ⟨i5, e5⟩
        rw [show i3.val = r by omega, show i4.val = c by omega] at e5
        step as ⟨i6, e6⟩
        have := ih y N i1 left must i6 A hy (by omega) hl hm (fun u hu => by
          have := hA u hu; have : u ≠ p.val := fun q => hp' (q ▸ hu); omega) hc (by rw [ec]; omega)
        rwa [e1, e6, e5] at this
      · have : lex (List.range' (p.val + 1) r) left.val = [] := List.length_eq_zero_iff.1 (by
          rw [lex_len, List.length_range']; exact Nat.choose_eq_zero_of_lt (by scalar_tac))
        rw [this]; simpa [pick] using hy
    rw [draws.feed, split, pick_append, len]
    step as ⟨after, ea⟩
    rw [if_neg z]
    step as ⟨i, e0⟩
    have bit : i &&& 1#u32 = 1#u32 ↔ p.val ∈ A := by
      rw [← testBit_word, ← hm, UScalar.eq_equiv, UScalar.val_and, e0, Nat.testBit]; simp [Nat.and_comm]
    simp only [lift, bind_tc_ok]
    by_cases b : p.val ∈ A
    · rw [if_pos (bit.2 b)]
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have v4 : i4.val = 2 ^ p.val := by
        have : 2 ^ p.val ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [e4, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      have := ih x M i2 i3 (must ^^^ i4) a (A.erase p.val) hx (by omega) (by omega) (by rw [UScalar.val_xor, hm, v4, xor_word b])
        (fun u hu => by have := Finset.mem_erase.1 hu; have := hA u this.2; omega) (by rw [Finset.card_erase_of_mem b]; omega)
        (by rw [show i3.val = c by omega]; omega)
      rw [first (A.erase p.val) (fun u hu => by simp [hu]) (by simp), pick_none (A := A) fun w hw h => ?_, List.append_nil]
      · rwa [e2, show i3.val = c by omega] at this
      · obtain ⟨U, h1, -, rfl⟩ := mem_run hw
        have := h1 _ ((testBit_word ..).1 (h _ b)); omega
    · rw [if_neg fun q => b (bit.1 q), first A (fun _ _ => Iff.rfl) b]
      step with size_spec must as ⟨i2, e2⟩
      rw [hm, pop_word fun u hu => by have := hA u hu; simp; omega] at e2
      split_ifs with g
      · step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        have := ih x M i3 i4 must a A hx (by omega) (by omega) hm (fun u hu => by
          have := hA u hu; have : u ≠ p.val := fun q => b (q ▸ hu); omega) (by scalar_tac) (by rw [show i4.val = c by omega]; omega)
        step with this as ⟨y, hy⟩
        rw [e3, show i4.val = c by omega] at hy
        rw [← List.append_assoc]; exact skip y _ hy b
      · rw [pick_none (L := lex _ c) fun w hw h => ?_]
        · exact skip x M hx b
        · obtain ⟨U, -, h2, rfl⟩ := mem_run hw
          have := Finset.card_le_card fun u hu => (testBit_word ..).1 (h u hu)
          scalar_tac
end Dw
open Dw in
theorem root_spec [pingo.Keys] (_ : Words64) {k : Held} (h : Facts k.c) (hi : k.i < k.c.N) (sid : Digest) (hs : bytes sid.val = k.sid) (i n a : Usize) (e : i.val = k.i)
    (hn : n.val = k.c.N - 1) (ha : a.val = k.c.m - 1) (seeds : Slice U8) (hd : Seeded seeds.val k) (w : U32) (h1 : w.val < 2 ^ (k.c.N - 1))
    (h2 : pop w.val < k.c.m) : draws.root sid i (n, a) seeds w ⦃ r => bytes r.val.val = k.root (k.grp w.val) ⦄ := by
  obtain ⟨-, hT, hN, hm, -⟩ := h.sizes
  have m1 : 1 ≤ k.c.m := by omega
  have lt : w.val < 2 ^ 24 := h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have held := held_eq hN hi m1
  obtain ⟨g1, -, g3, g4⟩ := grp_facts hN hi h1
  have fl : bytes seeds.val = (k.level (k.c.m - 1)).flatMap fun v => k.seed (up k.i v) := by rw [hd.1, Held.seeds, held, List.flatMap_map]
  have l32 : ∀ v ∈ k.level (k.c.m - 1), (k.seed (up k.i v)).length = 32 := fun v hv => hd.2 _ (held ▸ List.mem_map_of_mem hv)
  have ls : seeds.val.length = 32 * (k.c.N - 1).choose (k.c.m - 1) := by
    rw [← bytes_length, fl, List.length_flatMap, List.map_congr_left l32, ← lex_length]; simp [Held.level, mul_comm]
  unfold draws.root
  simp only [lift, bind_tc_ok]
  step with with_spec i w (by omega) lt as ⟨u, eu⟩
  step with named_spec u as ⟨b, eb⟩
  step with hash_spec "glaze/key-root" _ (labels _ (by simp)) _ as ⟨x, hx⟩
  have mem : word (Run.members (k.c.N - 1) w.val) = w.val := word_members h1
  have := feed_spec seeds n (by omega) (k.c.N - 1) x _ 0#usize a w 0#usize (Run.members (k.c.N - 1) w.val) hx (by simp [hn]) (by omega) mem.symm
    (fun u hu => ⟨by simp, by rw [hn]; exact (mem_members.1 hu).1⟩)
    (by rw [← pop_word fun u hu => by have := (mem_members.1 hu).1; simp; omega, mem]; omega) (by simp [ha, ls])
  step with this as ⟨y, hy⟩
  refine spec_mono (secret_spec hy _) fun r hr => ?_
  have p := pick_flat (Run.members (k.c.N - 1) w.val) _ _ l32 [] 0 rfl
  rw [List.nil_append, ← fl] at p
  have q : (k.c.ordered.filter fun H => ∀ u ∈ k.grp w.val, H.testBit u) = k.held.filter fun H => ∀ u ∈ k.grp w.val, H.testBit u := by
    rw [Held.held, List.filter_filter]
    exact List.filter_congr fun H _ => by
      by_cases c : ∀ u ∈ k.grp w.val, H.testBit u
      · rw [decide_eq_true c, c _ g3]; rfl
      · rw [decide_eq_false c]; simp
  rw [hr, Held.root, q, held, List.filter_map, List.flatMap_map, g1]
  congr 1
  simp only [show (0#usize).val = 0 from rfl, ← List.range_eq_range', ha]
  erw [p]
  congr 1
  · simp [hs, eb, eu, e]
  · congr 1
    refine List.filter_congr fun v hv => ?_
    have lv : v < 2 ^ (k.c.N - 1) := ((mem_lex_range (by omega)).1 hv).1
    obtain ⟨-, -, -, v4⟩ := grp_facts hN hi lv
    simp only [Function.comp, decide_eq_decide]
    refine ⟨fun c u hu => ?_, fun c u hu => ?_⟩
    · rcases (testBit_up ..).1 (mem_members.1 hu).2 with rfl | ⟨p, rfl, hp⟩
      · exact (testBit_up ..).2 (.inl rfl)
      · refine (testBit_up ..).2 (.inr ⟨p, rfl, c p (mem_members.2 ⟨?_, hp⟩)⟩)
        by_contra q
        have := Nat.ge_two_pow_of_testBit hp
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 q)
        omega
    · obtain ⟨u1, u2⟩ := mem_members.1 hu
      exact (v4 u u1).1 (mem_members.2 ⟨(mem_members.1 ((g4 u u1).2 u2)).1, c _ ((g4 u u1).2 u2)⟩)

end Refine.GlazeKeygen

import Refine.MoulinHelped.Proof.Batch.Sets
import Refine.MoulinHelped.Proof.Compare
open Refine.Moulin Moulin
/-! # The coins of a batch on a party's points -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp}

/-- The coins c hold the bits b of K coins, the comparisons L, and the products M of sets of top bits for m candidates. -/
structure CoinsIs (a : S → Fp) (c : coins.Coins) (K : ℕ) (b : ℕ → ℕ → S) (L : List (List (S × S))) (M : ℕ → ℕ → S) (m : ℕ) : Prop where
  small : K ≤ 1024
  bits : Fps (show alloc.vec.Vec U64 from c.bits).val (764 * K) fun n => a (b (n / 764) (n % 764))
  bounds : ∀ u < 13, c.bounds.val[u]!.val = th (.ofNat 13 u)
  tests : ComparesIs a c.tests L
  sets : Fps (show alloc.vec.Vec U64 from c.sets).val (128 * m) fun n => a (M (n / 128) (n % 128))
theorem coin_bits : coins.COIN_BITS.val = 764 := by unfold coins.COIN_BITS; rfl
theorem coin_pairs : coins.PAIRS.val = 320 := by unfold coins.PAIRS; rfl
theorem coin_tests : coins.TESTS.val = 15 := by unfold coins.TESTS; rfl
theorem coin_digits : coins.DIGITS.val = 23 := by unfold coins.DIGITS; rfl
theorem number_bits : dist.NUMBER_BITS.val = 46 := by unfold dist.NUMBER_BITS; rfl
theorem candidate_bits : dist.CANDIDATE_BITS.val = 44 := by unfold dist.CANDIDATE_BITS; rfl
@[step] theorem noise_spec : coins.NOISE ⦃ r => r.val = 552 ⦄ := by
  unfold coins.NOISE dist.NUMBERS dist.NUMBER_BITS; step*
@[step] theorem masks_spec : coins.MASKS ⦃ r => r.val = 676 ⦄ := by
  unfold coins.MASKS dist.NOISE_BITS; step*
@[step] theorem mask_pairs_spec : coins.MASK_PAIRS ⦃ r => r.val = 276 ⦄ := by
  unfold coins.MASK_PAIRS dist.NUMBERS dist.NUMBER_BITS; step*
theorem thresholds (u : ℕ) (hu : u < 13) : dist.THRESHOLDS.val[u]!.1.val = min u 11 ∧ dist.THRESHOLDS.val[u]!.2.1.val = th (.ofNat 13 u) ∧
    dist.THRESHOLDS.val[u]!.2.2.val = 31 + min u 11 := by
  unfold dist.THRESHOLDS
  interval_cases u <;> exact ⟨rfl, rfl, rfl⟩
theorem threshold_spec (u : Usize) (hu : u.val < 13) : Array.index_usize dist.THRESHOLDS u ⦃ x =>
    x.1.val = min u.val 11 ∧ x.2.1.val = th (.ofNat 13 u.val) ∧ x.2.2.val = 31 + min u.val 11 ⦄ := by
  step as ⟨x, e⟩
  have := thresholds u.val hu
  rwa [getElem!_pos _ _ (by simpa using hu), ← e] at this
variable {c : coins.Coins} {K : ℕ} {b : ℕ → ℕ → S} {L : List (List (S × S))} {M : ℕ → ℕ → S} {m : ℕ}
/-- The bits of coin i from place p on. -/
theorem CoinsIs.range (h : CoinsIs a c K b L M m) (x y : Usize) {i p k : ℕ} (hi : i < K) (hp : p + k ≤ 764) (ex : x.val = 764 * i + p)
    (ey : y.val = x.val + k) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) c.bits ⟨x, y⟩ ⦃ s =>
      Fps s.val k fun j => a (b i (p + j)) ⦄ :=
  spec_mono (fps_vec_range h.bits x y k ey (by nlinarith)) fun s hs => hs.congr fun j hj => by
    rw [show (x.val + j) / 764 = i by omega, show (x.val + j) % 764 = p + j by omega]

theorem coins_new (bits : alloc.vec.Vec U64) (hK : K ≤ 1024) (hb : Fps bits.val (764 * K) fun n => a (b (n / 764) (n % 764))) :
    coins.Coins.new bits ⦃ c => CoinsIs a c K b [] M 0 ⦄ := by
  unfold coins.Coins.new coins.Coins.new_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (span_loop _ (fun k (s : Array U64 13#usize) => ∀ u < k, s.val[u]!.val = th (.ofNat 13 u))
    (fun s => ∀ u < 13, s.val[u]!.val = th (.ofNat 13 u)) _ _ _ (by simp) (by simp) (fun u it it' s _ hu e I => ?_) fun it it' s e I => ?_) fun s hs => ?_
  · have hu : u.val < 13 := by simpa using hu
    unfold coins.Coins.new_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (threshold_spec u hu) fun ⟨x, y, z⟩ hx => ?_
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hs', Array.set_val_eq]
    by_cases c : j = u.val
    · subst c; rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hu, rfl⟩]; exact hx.2.1
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact I j (by omega)
  · unfold coins.Coins.new_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  · unfold coins.Coins.under
    refine spec_bind (compares_default (a := a)) fun t ht => ?_
    simp only [secret_new, bind_tc_ok]
    exact (spec_ok _).2 ⟨hK, hb, hs, ht, Fps.nil _⟩

variable {W : coins.Work → List (MoulinHelped.Relation S) → Prop} {cap : ℕ}
theorem pair_halves (i : ℕ) : claimList (some false) 320 [(fun j => pairBits b i (2 * j + 1), fun j => pairBits b i (2 * j))] 0 =
    claimList (some false) 276 [(fun j => b i (0 + (2 * j + 1)), fun j => b i (0 + 2 * j))] 0 ++
      claimList (some false) 44 [(fun j => b i (676 + (2 * j + 1)), fun j => b i (676 + 2 * j))] 0 := by
  rw [claimList, show 320 = 276 + 44 from rfl, List.range_add, List.map_append, List.map_map, claimList, claimList]
  refine congrArg₂ (· ++ ·) ?_ ?_ <;> refine List.map_congr_left fun j hj => ?_ <;> have := List.mem_range.1 hj
  · simp only [pairBits, List.map_cons, List.map_nil, if_pos (show 2 * j + 1 < 552 by omega), if_pos (show 2 * j < 552 by omega), Nat.zero_add]
  · simp only [pairBits, Function.comp, List.map_cons, List.map_nil, if_neg (show ¬ 2 * (276 + j) + 1 < 552 by omega),
      if_neg (show ¬ 2 * (276 + j) < 552 by omega), show 2 * (276 + j) + 1 + 124 = 676 + (2 * j + 1) by omega,
      show 2 * (276 + j) + 124 = 676 + 2 * j by omega, Pi.zero_apply]
theorem open_pairs (T : Timing a W cap) (h : CoinsIs a c K b L M m) (n : Usize) (hn : n.val ≤ K) {w l} (hw : W w l)
    (room : l.length + 320 * n.val ≤ cap) : coins.Coins.open_loop0 ⟨0#usize, n⟩ c w ⦃ z => z.1 = c ∧ W z.2 (l ++ coinPairClaims n.val b) ⦄ := by
  have := h.small
  unfold coins.Coins.open_loop0
  refine span_loop _ (fun k s => W s (l ++ coinPairClaims k b)) _ _ _ _ (by simp) (by simpa [coinPairClaims] using hw)
    (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · have cb := coin_bits
    have len := coinPairClaims_length i.val b
    unfold coins.Coins.open_loop0.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    refine spec_bind (h.range i1 i4 (i := i.val) (p := 0) (k := 2 * 276) (by omega) (by omega) (by rw [h1, cb]; rfl) (by omega)) fun s1 hs1 => ?_
    refine spec_bind (pairs_spec T I s1 (b := fun j => b i.val (0 + j)) hs1 (by simp [len]; omega)) fun w1 hw1 => ?_
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    refine spec_bind (h.range i7 i9 (i := i.val) (p := 676) (k := 2 * 44) (by omega) (by omega) (by rw [h7, h5, h6, cb])
      (by rw [h9, h8, h7, h5, h6, cb]; ring)) fun s2 hs2 => ?_
    refine spec_bind (pairs_spec T hw1 s2 (b := fun j => b i.val (676 + j)) hs2 (by simp [len]; omega)) fun w2 hw2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [coinPairClaims, List.range_succ, List.flatMap_append, ← coinPairClaims, List.flatMap_singleton, pair_halves, ← List.append_assoc, ← List.append_assoc]
    exact hw2
  · unfold coins.Coins.open_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I⟩
theorem pair_at {joins : alloc.vec.Vec (Array Usize 2#usize)} {sets : List (ℕ × ℕ)} (hj : pairsIn joins.val = sets) (j : Usize)
    (h : j.val < sets.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Usize 2#usize)) joins j ⦃ x =>
      Array.index_usize x 0#usize ⦃ y => y.val = sets[j.val].1 ⦄ ∧ Array.index_usize x 1#usize ⦃ y => y.val = sets[j.val].2 ⦄ ⦄ := by
  subst hj
  have : j.val < joins.val.length := by simpa [pairsIn] using h
  step as ⟨x, e⟩
  have hx := x.property
  constructor <;> step as ⟨y, ey⟩ <;> simp [pairsIn, ← e, ey, List.getD_eq_getElem?_getD]
theorem open_sets (T : Timing a W cap) (h : CoinsIs a c K b L M m) (hm : m ≤ 2048) {s : ℕ} {joins : alloc.vec.Vec (Array Usize 2#usize)}
    (hj : pairsIn joins.val = stageSets s) (n : Usize) (hn : n.val = m) {w l} (hw : W w l)
    (room : l.length + (stageSets s).length * m ≤ cap) : coins.Coins.open_loop1 ⟨0#usize, n⟩ c.sets w joins ⦃ w' =>
      W w' (l ++ (List.range m).flatMap fun k => joinClaims (stageSets s) (M k)) ⦄ := by
  have lj : joins.val.length = (stageSets s).length := by rw [← hj]; simp [pairsIn]
  obtain ⟨-, sf⟩ := stage_facts s
  unfold coins.Coins.open_loop1
  refine span_loop _ (fun k w' => W w' (l ++ (List.range k).flatMap fun k => joinClaims (stageSets s) (M k))) _ _ _ _ (by simp)
    (by simpa using hw) (fun k it it' w1 _ hk e I => ?_) fun it it' w1 e I => ?_
  · have len : ((List.range k.val).flatMap fun k => joinClaims (stageSets s) (M k)).length = (stageSets s).length * k.val :=
      length_flatMap_same fun _ _ => by simp [joinClaims]
    have hle : (stageSets s).length * (k.val + 1) ≤ (stageSets s).length * m := Nat.mul_le_mul_left _ (by omega)
    unfold coins.Coins.open_loop1.body coins.Coins.open_loop1_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (span_loop _ (fun j w' => W w' (l ++ ((List.range k.val).flatMap fun k => joinClaims (stageSets s) (M k)) ++
        joinClaims ((stageSets s).take j) (M k.val)))
      (fun w' => W w' (l ++ ((List.range k.val).flatMap fun k => joinClaims (stageSets s) (M k)) ++ joinClaims (stageSets s) (M k.val)))
      _ _ _ (by simp) (by simpa [joinClaims] using I) (fun j it it' w2 _ hj' e' J => ?_) fun it it' w2 e' J => ?_) fun w2 hw2 => ?_
    · have hjl : j.val < (stageSets s).length := by simpa [lj] using hj'
      obtain ⟨f1, f2, -, -⟩ := sf j.val hjl
      unfold coins.Coins.open_loop1_loop0.body
      simp only [e', bind_tc_ok, secret_deref]
      step as ⟨i, hi⟩; step as ⟨i1, h1⟩
      refine spec_bind (pair_at hj j hjl) fun x hx => spec_bind hx.1 fun y hy => ?_
      step as ⟨i3, h3⟩
      rw [h1, hi, hy] at h3
      refine spec_bind (fps_vec h.sets i3 (by omega)) fun f hf => ?_
      step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
      refine spec_bind (pair_at hj j hjl) fun x' hx' => spec_bind hx'.2 fun y' hy' => ?_
      step as ⟨i7, h7⟩
      rw [h5, h4, hy'] at h7
      refine spec_bind (fps_vec h.sets i7 (by omega)) fun g hg => ?_
      rw [show i3.val / 128 = k.val by omega, show i3.val % 128 = (stageSets s)[j.val].1 by omega] at hf
      rw [show i7.val / 128 = k.val by omega, show i7.val % 128 = (stageSets s)[j.val].2 by omega] at hg
      refine spec_bind (T.times w2 _ f g _ _ J (by
        rw [List.length_append, List.length_append, len, joinClaims, List.length_map, List.length_take]; rw [Nat.mul_succ] at hle; omega) hf hg) fun w3 hw3 =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hjl, joinClaims, List.map_append, ← joinClaims, ← List.append_assoc]; exact hw3
    · unfold coins.Coins.open_loop1_loop0.body
      simp only [e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lj])] at J⟩
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]; exact hw2
  · unfold coins.Coins.open_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I⟩
/-- The products of the first step. -/
theorem coins_open_first (T : Timing a W cap) (h : CoinsIs a c K b [] M 0) {w l} (hw : W w l) (room : l.length + 320 * K ≤ cap) :
    coins.Coins.open c 0#usize w ⦃ w' => W w' (l ++ coinPairClaims K b) ⦄ := by
  have cb := coin_bits; have lb := h.bits.1; have ls := h.sets.1
  unfold coins.Coins.open
  simp only [if_true, secret_deref, bind_tc_ok, bind_assoc_eq]
  step as ⟨n, hn⟩
  have hn' : n.val = K := by rw [hn, cb]; simp [lb]
  refine spec_bind (open_pairs T h n hn'.le hw (by omega)) fun ⟨c', w1⟩ ⟨e, h1⟩ => ?_
  obtain rfl : c' = c := e
  refine spec_bind (open_spec T h.tests h1 (by simp [coinPairClaims_length]; omega)) fun w2 h2 => ?_
  refine spec_bind (joins_spec _) fun joins hj => ?_
  step as ⟨i2, h2'⟩; step as ⟨i3, h3⟩
  refine spec_mono (open_sets T h (by omega) hj i3 (by rw [h3]; simp [ls]) h2 (by simp [coinPairClaims_length]; omega)) fun w3 h3 => ?_
  simpa [hn'] using h3
/-- The products of a later step. -/
theorem coins_open_mid (T : Timing a W cap) (h : CoinsIs a c K b L M (2 * K)) (s : Usize) (hs : s.val ≠ 0) {w l} (hw : W w l)
    (room : l.length + (midClaims K s.val L M).length ≤ cap) :
    coins.Coins.open c s w ⦃ w' => W w' (l ++ midClaims K s.val L M) ⦄ := by
  have ls := h.sets.1; have := h.small
  have len : (midClaims K s.val L M).length = (L.flatMap roundClaims).length + (stageSets s.val).length * (2 * K) := by
    rw [midClaims, List.length_append, length_flatMap_same (m := (stageSets s.val).length) fun _ _ => by simp [joinClaims]]
  unfold coins.Coins.open
  rw [if_neg fun e => hs (by rw [e]; rfl)]
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (open_pairs T h 0#usize (by simp) hw (by simp; omega)) fun ⟨c', w1⟩ ⟨e, h1⟩ => ?_
  obtain rfl : c' = c := e
  have h1' : W w1 l := by simpa [coinPairClaims] using h1
  refine spec_bind (open_spec T h.tests h1' (by omega)) fun w2 h2 => ?_
  refine spec_bind (joins_spec _) fun joins hj => ?_
  step as ⟨i2, h2'⟩; step as ⟨i3, h3⟩
  refine spec_mono (open_sets T h (by omega) hj i3 (by rw [h3, h2']; simp [ls]) h2 (by rw [List.length_append]; omega)) fun w3 h3 => ?_
  rwa [List.append_assoc] at h3
end Refine.Helped

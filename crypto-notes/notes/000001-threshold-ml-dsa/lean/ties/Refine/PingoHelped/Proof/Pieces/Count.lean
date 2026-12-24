import Refine.PingoHelped.Proof.Pieces.Sums
import Pingo.Ramp.Proof.Rests
/-! # The weights that estimates put on pieces, and the sizes of the sums -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (HoldsPair)
open Refine.Pingo.Sto (cell co z Z64 bang_set cell_set sget aget vget uget vmut umut z_add z_mul z_sub z_val)
open Refine.Mldsa (Took cshakeHead)
open ControlFlow
namespace Pc
open Finset
open Refine.Pingo (mem_lex lex_nodup)

theorem sum_filter' {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem sum_swap {α β M : Type} [AddCommMonoid M] (l : List α) (m : List β) (f : α → β → M) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map (f · b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]
theorem sum_flat {α M : Type} [AddCommMonoid M] (l : List α) (f : α → List M) : (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem abs_sum {M : Type} [AddCommGroup M] (g : M →+ ℤ) (l : List M) (B : ℤ) (h : ∀ x ∈ l, |g x| ≤ B) : |g l.sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    rw [List.sum_cons, map_add, List.length_cons]; push_cast
    linarith [abs_add_le (g a) (g l.sum)]
theorem lex_length (l : List ℕ) (c : ℕ) : (lex l c).length = l.length.choose c := by
  induction l generalizing c with
  | nil => cases c <;> simp [lex]
  | cons p l ih => cases c <;> simp [lex, ih, Nat.choose_succ_succ]
theorem size_word {n : ℕ} (hn : n ≤ 64) (U : Finset (Fin n)) : size (word U) = #U := Refine.Pingo.Sto.pop_word hn U
theorem as_word {N G : ℕ} (h : G &&& (2 ^ N - 1) = G) : ∃ U : Finset (Fin N), word U = G :=
  ⟨_, Refine.Pingo.Sto.word_bits (by rw [← h, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity))⟩
theorem size_and (G A : ℕ) : size (G &&& A) ≤ size G :=
  (List.monotone_filter_right _ fun p h => by rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1).length_le
theorem size_pos {G A i : ℕ} (hi : i < 64) (h1 : G.testBit i) (h2 : A.testBit i) : 0 < size (G &&& A) :=
  List.length_pos_of_mem (a := i) (List.mem_filter.2 ⟨List.mem_range.2 hi, by rw [Nat.testBit_and, h1, h2]; rfl⟩)
theorem size_lex {N c G : ℕ} (hN : N ≤ 64) (h : G ∈ lex (range N) c) : size G = c := by
  obtain ⟨U, h1, rfl⟩ := (mem_lex ..).1 h
  rw [size_word hN, h1]

/-- The groups of e.1 parties with i inside H, counted by their members in A. -/
theorem count_groups {N i H A : ℕ} (hN : N ≤ 64) (hi : i < N) (hH : H &&& (2 ^ N - 1) = H) (hA : A &&& (2 ^ N - 1) = A) (iH : H.testBit i) (iA : A.testBit i)
    (e : ℕ × (ℕ × ℕ) × List ℕ) : (((lex (range N) e.1).filter (·.testBit i)).map fun G =>
      if H &&& G = G then e.2.2.getD (size (G &&& A) - 1) 0 else 0).sum = wtOf e (size H) (size (H &&& A)) := by
  obtain ⟨H, rfl⟩ := as_word hH
  obtain ⟨A, rfl⟩ := as_word hA
  have mH : (⟨i, hi⟩ : Fin N) ∈ H := (Refine.Pingo.Sd.testBit_word H ⟨i, hi⟩).1 iH
  have mA : (⟨i, hi⟩ : Fin N) ∈ A := (Refine.Pingo.Sd.testBit_word A ⟨i, hi⟩).1 iA
  rw [Refine.Pingo.Sto.sum_lex (e := e.1) ⟨i, hi⟩ Subtype.val Subtype.val_injective (fun U => ⟨fun h => ⟨⟨U, h⟩, rfl⟩, fun ⟨V, h⟩ => h ▸ V.2⟩),
    wtOf, Refine.Pingo.Sto.word_and, size_word hN, size_word hN, show #H - #(H ∩ A) = #(H \ A) by have := card_sdiff_add_card_inter H A; omega]
  simp_rw [mul_comm (e.2.2.getD _ 0), ← smul_eq_mul (_ * _)]
  rw [← Pingo.Ramp.Proof.sum_meet mH mA, ← sum_filter]
  refine sum_bij (fun V _ => V.1) (fun V hV => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun U hU => ?_) fun V _ => ?_
  · simp only [mem_filter, mem_univ, true_and, Nat.and_comm (word H), Refine.Pingo.Sto.within_iff] at hV
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨hV.2, V.2⟩, hV.1⟩
  · obtain ⟨a, b⟩ := mem_filter.1 hU
    obtain ⟨c, d⟩ := mem_powersetCard.1 a
    exact ⟨⟨U, d⟩, by simp only [mem_filter, mem_univ, true_and, Nat.and_comm (word H), Refine.Pingo.Sto.within_iff]; exact ⟨b, c⟩, rfl⟩
  · rw [Refine.Pingo.Sto.word_and, size_word hN]
theorem wt_list {l : Line} (h : l.estimates.length ≤ 3) (g c : ℕ) : wt l g c = (l.estimates.map (wtOf · g c)).sum := by
  unfold wt
  rcases e : l.estimates with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩ <;> simp [e, sum_range_succ, wtOf, add_assoc] at h ⊢

variable (k : Keyed)
def pc (G : ℕ) : Pair := (k.piece G).getD 0
def noises (A : ℕ) (e : ℕ × (ℕ × ℕ) × List ℕ) (l : List ℕ) : Pair :=
  ((l.filter (·.testBit k.i)).map fun G => ((e.2.2.getD (size (G &&& A) - 1) 0 : ℕ) : ℤ) • (k.noise e.2.1 G).getD 0).sum
/-- The estimates as weights on pieces and noises. -/
theorem known_eq (hs : k.x.Small) (hi : k.i < k.x.row.N) (h3 : k.x.line.estimates.length ≤ 3) {A} (hA : A &&& k.x.all = A) (iA : A.testBit k.i) :
    k.known A = (k.mine.map fun H => (wt k.x.line (size H) (size (H &&& A)) : ℤ) • pc k H).sum +
      (k.x.line.estimates.map fun e => noises k A e (lex (range k.x.row.N) e.1)).sum := by
  have one (e : ℕ × (ℕ × ℕ) × List ℕ) : ((k.groups e.1).map fun G => ((e.2.2.getD (size (G &&& A) - 1) 0 : ℕ) : ℤ) • k.estimate e.2.1 G).sum =
      (k.mine.map fun H => (wtOf e (size H) (size (H &&& A)) : ℤ) • pc k H).sum + noises k A e (lex (range k.x.row.N) e.1) := by
    simp only [Keyed.estimate, smul_add, List.sum_map_add]
    congr 1
    simp only [sum_filter' k.x.holders, List.smul_sum, List.map_map, Function.comp_def, Keyed.mine]
    rw [sum_swap]
    refine congrArg List.sum (List.map_congr_left fun H hH => ?_)
    split
    · rename_i c
      rw [← count_groups (hs.row.2.2.1.trans (by norm_num)) hi (hs.holders.2.2 H hH).1 hA c iA e, Nat.cast_list_sum, List.map_map, List.sum_smul, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun G _ => ?_)
      by_cases q : H &&& G = G <;> simp [q, pc]
    · rename_i c
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hy
      rw [if_neg, smul_zero]
      intro q
      have := (List.mem_filter.1 hG).2
      rw [← of_decide_eq_true q, Nat.testBit_and, Bool.and_eq_true] at this
      exact c this.1
  rw [Keyed.known, sum_flat, List.map_congr_left fun e _ => one e, List.sum_map_add, sum_swap]
  congr 2
  refine List.map_congr_left fun H _ => ?_
  rw [wt_list h3, Nat.cast_list_sum, List.map_map, List.sum_smul, List.map_map]; rfl

/-! ## Sizes -/

theorem sampled_le {v : ℕ × ℕ} (h : Gauss.Fits (v.1, 1) (v.2, 1) 5 6) (f : Flow) (j i : ℕ) : |co j i ((sampled v f).getD 0)| ≤ 2 ^ 21 := by
  rcases e : sampled v f with _ | y
  · simp
  · by_cases c : j < 11 ∧ i < 256
    · have := Refine.Pingo.Sto.sample_le h.1 h.2.1 e ⟨j, c.1⟩ ⟨i, c.2⟩
      have a := Gauss.bound_lt h.1
      have b := Gauss.bound_lt h.2.1
      rw [Option.getD_some, show co j i y = _ from Refine.Pingo.Sto.co_fin y ⟨j, c.1⟩ ⟨i, c.2⟩]
      exact this.trans (_root_.max_le a.le b.le)
    · rw [show co j i _ = 0 from dif_neg c]; simp
theorem pc_le (d : Drawable k.x.line) (G j i : ℕ) : |co j i (pc k G)| ≤ 2 ^ 21 := by
  unfold pc Keyed.piece
  split
  · have h (n) : |(4 : ℤ) - half (k.pieceFlow G) n| ≤ 2 ^ 21 := by
      have : half (k.pieceFlow G) n < 16 := Nat.mod_lt _ (by norm_num)
      rw [abs_le]; omega
    by_cases c : j < 11 ∧ i < 256
    · rw [Option.getD_some, show co j i _ = _ from Refine.Pingo.Sto.co_fin _ ⟨j, c.1⟩ ⟨i, c.2⟩, Pieces.coeff]
      split <;> exact h _
    · rw [show co j i _ = 0 from dif_neg c]; simp
  · rename_i c; exact sampled_le (d.1 (by simpa using c)) ..
theorem numbers : ∀ l ∈ online, 0 < l.lcm ∧ l.lcm ≤ 60 ∧ l.count ≤ 25 ∧ (∀ e ∈ l.estimates, ∀ b ∈ e.2.2, b < 2 ^ 19) ∧ (l.kind ≠ 0 → l.estimates = []) ∧
    (l.kind = 0 → l.base.N.choose (l.base.N - l.base.active + 1) ≤ 256 ∧ l.lcm * ((l.estimates.map fun e => l.base.N.choose e.1).sum *
      (2 ^ 19 * ((l.base.N.choose (l.base.N - l.base.active + 1) + 1) * 2 ^ 21))) < 2 ^ 62) := by decide +kernel
theorem ramp_holders {x : Plan} (h : x.line.kind = 0) : x.holders.length = x.row.N.choose (x.row.N - x.row.active + 1) := by
  rw [Plan.holders, if_pos h, lex_length, List.length_range, Plan.widest, if_pos h]
theorem holders_le {x : Plan} (hs : x.Small) (ho : x.line ∈ online) : x.holders.length ≤ 2 ^ 12 := by
  obtain ⟨-, -, h3, -, -, h6⟩ := numbers _ ho
  by_cases c : x.line.kind = 0
  · rw [ramp_holders c]; exact (h6 c).1.trans (by norm_num)
  · have := hs.lists.1
    rw [Plan.holders, if_neg c]
    split
    · omega
    · have a : (members x.lists.getLast!).length.choose 2 ≤ (64 : ℕ).choose 2 := Nat.choose_le_choose 2 ((List.length_filter_le ..).trans (by simp))
      have b : (64 : ℕ).choose 2 = 2016 := by decide +kernel
      rw [List.length_append, List.length_dropLast, lex_length]; omega
variable (hs : k.x.Small) (ho : k.x.line ∈ online)
include hs ho
theorem share_le (A j i : ℕ) : |co j i (k.share A)| ≤ 2 ^ 39 := by
  have d := drawable (.inl ho)
  have := holders_le hs ho
  have L := (numbers _ ho).2.1
  refine (abs_sum _ _ (60 * 2 ^ 21) fun y hy => ?_).trans ?_
  · obtain ⟨G, -, rfl⟩ := List.mem_map.1 hy
    rw [map_zsmul, smul_eq_mul, abs_mul, Nat.abs_cast]
    have : k.x.line.lcm / size (G &&& A) ≤ 60 := (Nat.div_le_self ..).trans L
    exact mul_le_mul (by exact_mod_cast this) (pc_le k d G j i) (abs_nonneg _) (by norm_num)
  · have : k.mine.length ≤ 2 ^ 12 := (List.length_filter_le ..).trans this
    rw [List.length_map]; omega
theorem carried_le (j i : ℕ) : |co j i k.carried| ≤ 2 ^ 33 := by
  have d := drawable (.inl ho)
  have := holders_le hs ho
  refine (abs_sum _ _ (2 ^ 21) fun y hy => ?_).trans ?_
  · obtain ⟨G, -, rfl⟩ := List.mem_map.1 hy
    exact pc_le k d G.1 j i
  · have : (k.x.pieces.filter (·.2 = k.i)).length ≤ 2 ^ 12 := (List.length_filter_le ..).trans (by rwa [Plan.pieces, List.length_mapIdx])
    rw [List.length_map]; omega
omit hs in
theorem known_le (A j i : ℕ) : |(k.x.line.lcm : ℤ) * co j i (k.known A)| < 2 ^ 62 := by
  have d := drawable (.inl ho)
  obtain ⟨-, -, -, h4, h5, h6⟩ := numbers _ ho
  by_cases c : k.x.line.kind = 0
  · have top := (Nat.cast_lt (α := ℤ)).2 (h6 c).2
    rw [← ramp_holders c] at top
    push_cast at top
    refine lt_of_le_of_lt ?_ top
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_sum _ _ (2 ^ 19 * ((k.x.holders.length + 1) * 2 ^ 21)) fun y hy => ?_).trans ?_) (by positivity)
    · obtain ⟨e, he, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨G, -, rfl⟩ := List.mem_map.1 hy
      rw [map_zsmul, smul_eq_mul, abs_mul, Nat.abs_cast]
      have b : e.2.2.getD (size (G &&& A) - 1) 0 ≤ 2 ^ 19 := by
        rw [List.getD_eq_getElem?_getD]
        rcases q : e.2.2[size (G &&& A) - 1]? with _ | b
        · simp
        · exact (h4 e he b (List.mem_of_getElem? q)).le
      refine mul_le_mul (by exact_mod_cast b) ?_ (abs_nonneg _) (by norm_num)
      have a := abs_sum (co j i) ((k.x.holders.filter fun H => H &&& G = G).map fun H => (k.piece H).getD 0) (2 ^ 21) fun y hy => by
        obtain ⟨H, -, rfl⟩ := List.mem_map.1 hy; exact pc_le k d H j i
      have l : (k.x.holders.filter fun H => H &&& G = G).length ≤ k.x.holders.length := List.length_filter_le ..
      have n := sampled_le (d.2.2 e he).2.2.2.1 (k.flow "pingo/key-noise" G G) j i
      rw [List.length_map] at a
      rw [Keyed.estimate, map_add]
      refine (abs_add_le ..).trans ?_
      have : |co j i ((k.noise e.2.1 G).getD 0)| ≤ 2 ^ 21 := n
      omega
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Nat.cast_list_sum, List.length_flatMap]
      refine Nat.cast_le.2 (List.sum_le_sum fun e _ => ?_)
      rw [List.length_map]
      exact (List.length_filter_le ..).trans (by rw [lex_length, List.length_range])
  · simp [Keyed.known, h5 c]
omit ho in
/-- The carrier of a piece holds it. -/
theorem carrier_holds {y} (h : y ∈ k.x.pieces) : y.1 ∈ k.x.holders ∧ y.1.testBit y.2 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.1 h
  have g := List.getElem_mem hm
  refine ⟨g, ?_⟩
  have lt : (if k.x.line.kind = 0 then m % k.x.widest else 0) < (members k.x.holders[m]).length := by
    split
    · rename_i c
      have : k.x.holders[m] ∈ lex (range k.x.row.N) k.x.widest := by
        generalize k.x.holders[m] = G at g; rwa [Plan.holders, if_pos c] at g
      exact (Nat.mod_lt _ hs.level.1).trans_eq (size_lex (hs.row.2.2.1.trans (by norm_num)) this).symm
    · exact (hs.holders.2.2 _ g).2.1
  dsimp only
  rw [getElem!_pos (members k.x.holders[m]) _ lt]
  exact (List.mem_filter.1 (List.getElem_mem lt)).2
end Pc

end Refine.PingoHelped

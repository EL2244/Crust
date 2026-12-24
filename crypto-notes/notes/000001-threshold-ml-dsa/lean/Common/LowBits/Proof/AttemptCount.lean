import Common.LowBits.Proof.Plan
import Common.Regularity.Proof.CellsPieces
/-! # Counting uniform vectors that pass, with and without a coefficient at the end of its range -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators

/-- The test on a coefficient of `w - e`, which shows whether its low bits are `p`. -/
def endMark (e : Fq) (p : ℤ) (s : Fq) : Option Bool :=
  if |lo (s - e)| < 261888 - 196 then some (decide (lo (s - e) = p)) else none

theorem endMark_iff {a : ZMod 16} {e : ℤ} (he : |e| ≤ 196) (p : ℤ) (s : Fq) (h : Bool) :
    hi s = a ∧ endMark e p s = some h ↔ ∃ l : ℤ, -261691 ≤ l ∧ l ≤ 261691 ∧
      s = ((523776 * a.val + e + l : ℤ) : Fq) ∧ (h = true ↔ l = p) := by
  obtain ⟨e0, e1⟩ := abs_le.1 he
  unfold endMark
  constructor
  · rintro ⟨ha, hm⟩
    split_ifs at hm with hl
    have hu : hi (s - e) = a := by rw [← hi_add hl e0 e1, sub_add_cancel, ha]
    have hs := hi_lo (s - e)
    rw [hu] at hs
    obtain ⟨l0, l1⟩ := abs_lt.1 hl
    refine ⟨lo (s - e), by omega, by omega, by push_cast; linear_combination hs, ?_⟩
    rw [← Option.some.inj hm, decide_eq_true_eq]
  · rintro ⟨l, l0, l1, hs, hh⟩
    have hs' : s - e = 523776 * (a.val : Fq) + l := by rw [hs]; push_cast; ring
    have hl := lo_of hs' (by omega) (by omega)
    refine ⟨hi_of (e := e + l) (by rw [hs]; push_cast; ring) (by omega) (by omega), ?_⟩
    rw [hl, if_pos (by rw [abs_lt]; omega), Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq, hh]

variable {S : Finset Fq} {a : ZMod 16} {e e' : Fq} {p : ℤ}

theorem mem_piece {β : Type} {mark : Fq → β} {b : β} {s : Fq} : s ∈ piece S mark b ↔ s ∈ S ∧ mark s = b := by
  rw [piece, mem_filter]

theorem end_sets (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (hp : p = 261691 ∨ p = -261691) :
    ∃ (b : ℤ) (n₁ n₂ : ℕ) (h : Bool), n₁ + n₂ = 523383 ∧ (if h then n₁ else n₂) = 1 ∧ span b 523383 ⊆ S ∧
      piece S (endMark e p) none = S \ span b 523383 ∧ piece S (endMark e p) (some h) = span b n₁ ∧
      piece S (endMark e p) (some (!h)) = span (b + n₁) n₂ := by
  obtain ⟨m, rfl, hm⟩ := he
  have all (s : Fq) : hi s = a ∧ endMark m p s ≠ none ↔ s ∈ span (523776 * a.val + m - 261691) 523383 := by
    rw [Option.ne_none_iff_exists', ← exists_and_left, mem_span]
    simp only [endMark_iff hm, Nat.cast_ofNat]
    constructor
    · rintro ⟨_, l, l0, l1, rfl, -⟩
      exact ⟨_, by omega, by omega, rfl⟩
    · rintro ⟨j, j0, j1, rfl⟩
      exact ⟨decide (j - 523776 * a.val - m = p), j - 523776 * a.val - m, by omega, by omega, by congr 1; ring, by simp⟩
  have sub : span (523776 * a.val + m - 261691) 523383 ⊆ S := fun s hs => (hS s).2 ((all s).2 hs).1
  have out : piece S (endMark m p) none = S \ span (523776 * a.val + m - 261691) 523383 := piece_eq fun s => by
    rw [mem_sdiff, ← all s, hS]
    tauto
  have part (h : Bool) (b : ℤ) (n : ℕ) (hb : ∀ l : ℤ, -261691 ≤ l ∧ l ≤ 261691 ∧ (h = true ↔ l = p) ↔
      b ≤ 523776 * a.val + m + l ∧ 523776 * a.val + m + l < b + n) : piece S (endMark m p) (some h) = span b n := by
    refine piece_eq fun s => ?_
    rw [hS, endMark_iff hm, mem_span]
    constructor
    · rintro ⟨l, l0, l1, rfl, hh⟩
      exact ⟨_, ((hb l).1 ⟨l0, l1, hh⟩).1, ((hb l).1 ⟨l0, l1, hh⟩).2, rfl⟩
    · rintro ⟨j, j0, j1, rfl⟩
      have := (hb (j - 523776 * a.val - m)).2 ⟨by omega, by omega⟩
      exact ⟨_, this.1, this.2.1, by congr 1; ring, this.2.2⟩
  rcases hp with rfl | rfl
  · exact ⟨_, 523382, 1, false, rfl, rfl, sub, out, part _ _ _ fun l => by simp; omega,
      part _ _ _ fun l => by simp; omega⟩
  · exact ⟨_, 1, 523382, true, rfl, rfl, sub, out, part _ _ _ fun l => by simp; omega,
      part _ _ _ fun l => by simp; omega⟩

theorem end_envelope (env : EnvF) (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (hp : p = 261691 ∨ p = -261691) :
    Envelope psiF S (endMark e p) := by
  obtain ⟨b, n₁, n₂, h, hn, -, hb, h0, h1, h2⟩ := end_sets hS he hp
  have hl := least_cases a
  have hC : (261889 - least a).toNat = 523776 ∨ (261889 - least a).toNat = 523777 := by omega
  obtain rfl : S = span (523776 * a.val + least a) (261889 - least a).toNat :=
    Finset.ext fun s => (hS s).trans (cell_iff a s)
  intro x
  have key := env _ _ _ _ _ hC hn hb x
  show ∑ c, ‖hat (piece _ (endMark e p) c) x‖ ≤ _
  rw [Fintype.sum_option, Fintype.sum_bool, h0, card_span _ (by unfold q; omega)]
  rw [← h1, ← h2] at key
  cases h
  · rw [Bool.not_false] at key; linarith
  · rw [Bool.not_true] at key; linarith

theorem end_card (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (hp : p = 261691 ∨ p = -261691) :
    #(piece S (endMark e p) (some true)) = 1 := by
  obtain ⟨b, n₁, n₂, h, hn, h1, -, -, p1, p2⟩ := end_sets hS he hp
  cases h
  · rw [Bool.not_false] at p2
    obtain rfl : n₂ = 1 := h1
    rw [p2, card_span _ (by norm_num [q])]
  · obtain rfl : n₁ = 1 := h1
    rw [p1, card_span _ (by norm_num [q])]

theorem low_sum (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (he' : Small e' 200704) :
    #(piece S (lowMark e e') (some false)) + #(piece S (lowMark e e') (some true)) = 523383 := by
  obtain ⟨n₁, n₂, h, hn, hp⟩ := low_sets hS he'
  obtain ⟨b, -, -, p1, p2⟩ := hp e he
  have k₁ : n₁ ≤ q := by unfold q; omega
  have k₂ : n₂ ≤ q := by unfold q; omega
  cases h
  · rw [Bool.not_false] at p2
    rw [p1, p2, card_span _ k₁, card_span _ k₂, hn]
  · rw [Bool.not_true] at p2
    rw [p1, p2, card_span _ k₁, card_span _ k₂, add_comm, hn]

/-- At most 200,508 passing values of a cell take a hint. -/
theorem hinted_le (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196) (he' : Small e' 200704) :
    #(piece S (lowMark e e') (some true)) ≤ 200508 := by
  obtain ⟨m, rfl, hm⟩ := he
  obtain ⟨m', rfl, hm'⟩ := he'
  obtain ⟨f0, f1⟩ := abs_le.1 hm'
  have hl := least_cases a
  refine le_of_le_of_eq (card_le_card fun s hs => ?_)
    (card_span (523776 * a.val + m + if 0 ≤ m' then 61184 else -261691) (by norm_num [q]))
  rw [mem_piece, hS, lowMark_iff hm hm'] at hs
  obtain ⟨l, l0, l1, rfl, hh⟩ := hs
  simp only [Bool.true_eq_false, false_iff] at hh
  refine mem_span.2 ⟨_, ?_, ?_, rfl⟩ <;> split_ifs <;> omega

/-! ## Counts of vectors by their pattern -/
section Count
variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Bool → Finset Fq) (P : (ι → Bool) → Prop) [DecidablePred P]

theorem count_le {W : Finset (ι → Fq)} (h : ∀ w ∈ W, ∃ b, P b ∧ ∀ k, w k ∈ T k (b k)) :
    (#W : ℝ) ≤ ∑ b with P b, ∏ k, (#(T k (b k)) : ℝ) := by
  have : W ⊆ (univ.filter P).biUnion fun b => Fintype.piFinset fun k => T k (b k) := fun w hw => by
    obtain ⟨b, hb, hw⟩ := h w hw
    exact mem_biUnion.2 ⟨b, by simpa using hb, Fintype.mem_piFinset.2 hw⟩
  have := (card_le_card this).trans card_biUnion_le
  simp only [Fintype.card_piFinset] at this
  exact_mod_cast this

theorem le_count {W : Finset (ι → Fq)} (hT : ∀ k, Disjoint (T k true) (T k false))
    (h : ∀ w b, P b → (∀ k, w k ∈ T k (b k)) → w ∈ W) : ∑ b with P b, ∏ k, (#(T k (b k)) : ℝ) ≤ #W := by
  have sub : ((univ.filter P).biUnion fun b => Fintype.piFinset fun k => T k (b k)) ⊆ W := fun w hw => by
    obtain ⟨b, hb, hw⟩ := mem_biUnion.1 hw
    exact h w b (by simpa using hb) (Fintype.mem_piFinset.1 hw)
  have := card_le_card sub
  rw [card_biUnion] at this
  · simp only [Fintype.card_piFinset] at this
    exact_mod_cast this
  · intro b _ b' _ ne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
    refine disjoint_left.2 fun w hw hw' => ?_
    have h1 := Fintype.mem_piFinset.1 hw k
    have h2 := Fintype.mem_piFinset.1 hw' k
    cases hb : b k <;> cases hb' : b' k <;> simp only [hb, hb'] at hk h1 h2
    · exact hk rfl
    · exact disjoint_left.1 (hT k) h2 h1
    · exact disjoint_left.1 (hT k) h1 h2
    · exact hk rfl
/-- All coefficients pass, with at most 55 hints. -/
def Accepts (m : ι → Option Bool) : Prop := (∀ k, m k ≠ none) ∧ #{k | m k = some true} ≤ 55
/-- All coefficients pass, the one at `J` is at the end of its range, and the others take at most 54 hints. -/
def AtEnd (J : ι) (m : ι → Option Bool) : Prop :=
  (∀ k, m k ≠ none) ∧ m J = some true ∧ #{k | k ≠ J ∧ m k = some true} ≤ 54

theorem count_ratio (ratio : Ratio) (card : Fintype.card ι ≤ 1536) (a : ι → ZMod 16) {e e' : ι → Fq} 
    (he : ∀ k, Small (e k) 196) (he' : ∀ k, Small (e' k) 200704) (J : ι) (hp : p = 261691 ∨ p = -261691) :
    (#{w : ι → Fq | (fun k => hi (w k)) = a ∧ Accepts fun k => lowMark (e k) (e' k) (w k)} : ℝ) ≤
      19 * 523383 * #{w : ι → Fq | (fun k => hi (w k)) = a ∧
        AtEnd J fun k => (if k = J then endMark (e k) p else lowMark (e k) (e' k)) (w k)} := by
  obtain ⟨C, mem⟩ : ∃ C : ι → Finset Fq, ∀ k s, s ∈ C k ↔ hi s = a k :=
    ⟨fun k => univ.filter fun w => hi w = a k, fun k s => by rw [mem_filter, and_iff_right (mem_univ s)]⟩
  set T : ι → Bool → Finset Fq := fun k b => piece (C k) (lowMark (e k) (e' k)) (some b) with hT
  have memT (k b s) : s ∈ T k b ↔ hi s = a k ∧ lowMark (e k) (e' k) s = some b := by
    simp only [hT, mem_piece, mem]
  have sum (k) : (#(T k false) : ℝ) + #(T k true) = 523383 := by exact_mod_cast low_sum (mem k) (he k) (he' k)
  have few (k) : (#(T k true) : ℝ) ≤ 200508 := by exact_mod_cast hinted_le (mem k) (he k) (he' k)
  have key := ratio ι (fun k => #(T k false)) (fun k => #(T k true)) J card
    fun k => ⟨Nat.cast_nonneg _, by linarith [sum k, few k]⟩
  rw [sum J] at key
  have pick (k) (b : Bool) : (if b = true then (#(T k true) : ℝ) else #(T k false)) = #(T k b) := by cases b <;> rfl
  simp only [pick] at key
  refine le_trans (count_le T _ fun w hw => ?_) (key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · obtain ⟨ha, hn, hc⟩ := (mem_filter.1 hw).2
    refine ⟨fun k => decide (lowMark (e k) (e' k) (w k) = some true), by simpa using hc, fun k => ?_⟩
    refine (memT _ _ _).2 ⟨congrFun ha k, ?_⟩
    have := hn k
    rcases hm : lowMark (e k) (e' k) (w k) with _ | _ | _ <;> simp_all
  · set T' : ι → Bool → Finset Fq := fun k b =>
      if k = J then (if b then ∅ else piece (C k) (endMark (e k) p) (some true)) else T k b with hT'
    refine le_trans (le_of_eq (sum_congr rfl fun b hb => ?_))
      (le_count T' (fun b => b J = false ∧ #{k | b k} ≤ 54) (fun k => ?_) fun w b hb hw => ?_)
    · have hJ : b J = false := (mem_filter.1 hb).2.1
      rw [← mul_prod_erase univ _ (mem_univ J)]
      simp only [hT', hJ, if_true, Bool.false_eq_true, if_false, end_card (mem J) (he J) hp, Nat.cast_one, one_mul]
      exact prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)]
    · by_cases c : k = J
      · simp [hT', c]
      · simp only [hT', if_neg c]
        exact disjoint_left.2 fun s h1 h2 => by
          have := ((memT _ _ _).1 h1).2.symm.trans ((memT _ _ _).1 h2).2
          simp at this
    · have atJ := hw J
      simp only [hT', hb.1, if_true, Bool.false_eq_true, if_false, mem_piece, mem] at atJ
      have off (k) (c : k ≠ J) : hi (w k) = a k ∧ lowMark (e k) (e' k) (w k) = some (b k) := by
        have := hw k
        simp only [hT', if_neg c] at this
        exact (memT _ _ _).1 this
      refine mem_filter.2 ⟨mem_univ _, funext fun k => ?_, fun k => ?_, by simpa using atJ.2,
        le_trans (card_le_card fun k hk => ?_) hb.2⟩
      · by_cases c : k = J
        · rw [c]; exact atJ.1
        · exact (off k c).1
      · by_cases c : k = J
        · subst c; simp [atJ.2]
        · simp [c, (off k c).2]
      · obtain ⟨c, hk⟩ := (mem_filter.1 hk).2
        simp only [if_neg c, (off k c).2] at hk
        exact mem_filter.2 ⟨mem_univ _, Option.some.inj hk⟩
end Count
end Common.LowBits

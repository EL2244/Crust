import Common.LowBits.Proof.Attempt
import Common.LowBits.Proof.SignsPlan
import Common.LowBits.Proof.SignsPoisson
/-! # An attempt with a given challenge signs often, if `c t₀` is not long -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators

/-- At most `|m'|` passing values of a cell take a hint, where `m'` is the coefficient of `c t₀`. -/
theorem hinted_le_abs {S : Finset Fq} {a : ZMod 16} {e : Fq} {m' : ℤ} (hS : ∀ s, s ∈ S ↔ hi s = a) (he : Small e 196)
    (hm' : |m'| ≤ 200704) : (#(piece S (lowMark e m') (some true)) : ℤ) ≤ |m'| := by
  obtain ⟨m, rfl, hm⟩ := he
  obtain ⟨f0, f1⟩ := abs_le.1 hm'
  have hl := least_cases a
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  refine le_of_le_of_eq (card_le_card fun s hs => ?_)
    (card_span (523776 * a.val + m + if 0 ≤ m' then 261692 - m' else -261691) (by unfold q; omega))
  rw [mem_piece, hS, lowMark_iff hm hm'] at hs
  obtain ⟨l, l0, l1, rfl, hh⟩ := hs
  simp only [Bool.true_eq_false, false_iff] at hh
  refine mem_span.2 ⟨_, ?_, ?_, rfl⟩ <;> split_ifs <;> omega

theorem odds_le {n h d : ℝ} (sum : n + h = 523383) (h0 : 0 ≤ h) (few : h ≤ 200508) (hd : h ≤ |d|) :
    h / n ≤ 21881 / 2 / 523383 + d ^ 2 * (1 / (2 * 21881 * 523383) + 1 / (523383 * 322875)) := by
  have n0 : 322875 ≤ n := by linarith
  have sq : h ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; gcongr
  have e : h / n = h / 523383 + h ^ 2 / (523383 * n) := by
    rw [show (523383 : ℝ) = n + h from sum.symm]
    field_simp
  have a : h ^ 2 / (523383 * n) ≤ d ^ 2 / (523383 * 322875) := by gcongr
  have b : h ≤ 21881 / 2 + h ^ 2 / (2 * 21881) := by nlinarith [sq_nonneg (h - 21881)]
  rw [e]
  linarith

section Count
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem count_accepts (card : Fintype.card ι ≤ 1536) (a : ι → ZMod 16) {e : ι → Fq} {d : ι → ℤ}
    (he : ∀ k, Small (e k) 196) (hd : ∀ k, |d k| ≤ 200704) (short : ∑ k, d k ^ 2 ≤ 735400000000) :
    0.05 * 523383 ^ Fintype.card ι ≤
      (#{w : ι → Fq | (fun k => hi (w k)) = a ∧ Accepts fun k => lowMark (e k) (d k) (w k)} : ℝ) := by
  obtain ⟨C, mem⟩ : ∃ C : ι → Finset Fq, ∀ k s, s ∈ C k ↔ hi s = a k :=
    ⟨fun k => univ.filter fun w => hi w = a k, fun k s => by rw [mem_filter, and_iff_right (mem_univ s)]⟩
  have he' (k) : Small (d k : Fq) 200704 := ⟨_, rfl, hd k⟩
  set T : ι → Bool → Finset Fq := fun k b => piece (C k) (lowMark (e k) (d k)) (some b) with hT
  have memT (k b s) : s ∈ T k b ↔ hi s = a k ∧ lowMark (e k) (d k) s = some b := by
    simp only [hT, mem_piece, mem]
  have sum (k) : (#(T k false) : ℝ) + #(T k true) = 523383 := by exact_mod_cast low_sum (mem k) (he k) (he' k)
  have few (k) : (#(T k true) : ℝ) ≤ 200508 := by exact_mod_cast hinted_le (mem k) (he k) (he' k)
  have near (k) : (#(T k true) : ℝ) ≤ |(d k : ℝ)| := by exact_mod_cast hinted_le_abs (mem k) (he k) (hd k)
  have key := Poisson.few_hints (n := fun k => (#(T k false) : ℝ)) (h := fun k => (#(T k true) : ℝ))
    (fun k => by linarith [sum k, few k]) (fun k => Nat.cast_nonneg _) (by
      refine (sum_le_sum fun k _ => odds_le (sum k) (Nat.cast_nonneg _) (few k) (near k)).trans ?_
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
      have c : (Fintype.card ι : ℝ) ≤ 1536 := by exact_mod_cast card
      have s : ∑ k, (d k : ℝ) ^ 2 ≤ 735400000000 := by exact_mod_cast short
      linarith)
  simp only [sum, prod_const, card_univ] at key
  have pick (k) (b : Bool) : (if b = true then (#(T k true) : ℝ) else #(T k false)) = #(T k b) := by cases b <;> rfl
  simp only [Poisson.weigh, pick] at key
  refine key.trans (le_count T (fun b => #{k | b k} ≤ 55) (fun k => ?_) fun w b hb hw => ?_)
  · exact disjoint_left.2 fun s h1 h2 => by
      have := ((memT _ _ _).1 h1).2.symm.trans ((memT _ _ _).1 h2).2
      simp at this
  · have at' (k) := (memT _ _ _).1 (hw k)
    refine mem_filter.2 ⟨mem_univ _, funext fun k => (at' k).1, fun k => by simp [(at' k).2], ?_⟩
    simpa only [fun k => (at' k).2, Option.some.injEq] using hb

/-- The share of all vectors that pass the test on low bits with at most 55 hints. -/
theorem share_accepts (card : Fintype.card ι ≤ 1536) {e : ι → Fq} {d : ι → ℤ}
    (he : ∀ k, Small (e k) 196) (hd : ∀ k, |d k| ≤ 200704) (short : ∑ k, d k ^ 2 ≤ 735400000000) :
    0.05 * (16 * 523383 / 8380417) ^ Fintype.card ι ≤
      𝔼 w : ι → Fq, ind (Accepts fun k => lowMark (e k) (d k) (w k)) := by
  have total : (#(univ : Finset (ι → Fq)) : ℝ) = 8380417 ^ Fintype.card ι := by
    rw [card_univ, Fintype.card_fun, ZMod.card]
    simp only [q, Nat.cast_pow, Nat.cast_ofNat]
  have cells : (Fintype.card (ι → ZMod 16) : ℝ) = 16 ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [expect_eq_sum_div_card, total, div_pow, ← mul_div_assoc, mul_pow, ← sum_fiberwise (s := univ) fun w k => hi (w k)]
  gcongr
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum univ _ (0.05 * 523383 ^ Fintype.card ι) fun a _ =>
    (count_accepts card a he hd short).trans_eq ?_)
  · rw [card_univ, nsmul_eq_mul, cells]
    ring
  · simp only [ind, sum_boole, filter_filter]
end Count

variable {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 Fq}
theorem le_signs : ind ((∀ k, zMarks H s mu (highBits (A.app y)) k (y k) = true) ∧
    Accepts fun k => lowMarks H A s mu (highBits (A.app y)) k (A.app y k)) ≤ ind (outcome H A s mu y ≠ none) := by
  refine ind_mono ?_
  rintro ⟨hz, hn, hh⟩
  set a := highBits (A.app y) with ha
  have low (k) : |lo (A.app y k - e2 H s mu a k)| < 261888 - 196 := by
    by_contra c
    have := hn k
    simp only [lowMarks, lowMark] at this
    exact this (if_neg c)
  have p : Passes H A s mu y := by
    refine ⟨(size_lt_iff (by norm_num)).2 fun k => ?_, (size_lt_iff (by norm_num)).2 fun k => ?_,
      (size_lt_iff (by norm_num)).2 fun k => ?_, ?_⟩
    · have := hz k
      simp only [zMarks, zMark, decide_eq_true_eq] at this
      exact this
    · have := low k
      rw [Int.abs_eq_natAbs] at this
      rw [lowBits_apply, Pi.sub_apply, ← ha]
      omega
    · obtain ⟨m, hm, hb⟩ := small_low (H (ctAt H mu a)) (image A s) k
      obtain ⟨f0, f1⟩ := abs_le.1 hb
      rw [← ha, centred, e0, cAt, centred_of hm (by omega) (by omega)]
      omega
    · refine le_trans (card_le_card fun k hk => ?_) hh
      have hk := (mem_filter.1 hk).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [lowMarks, lowMark_of (low k), Option.some.injEq]
      simpa only [sigOf, makeHint_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply] using hk
  rw [outcome, if_pos p]
  exact Option.some_ne_none _

/-- The share of nonces that pass the test on `z`. -/
theorem share_z {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Fq} (he : ∀ k, Small (e k) 196) :
    𝔼 y ∈ Fintype.piFinset fun _ : ι => span (-524287) 1048576, ind (∀ k, zMark (e k) (y k) = true) =
      (1048183 / 1048576) ^ Fintype.card ι := by
  have pass : (Fintype.piFinset fun _ : ι => span (-524287) 1048576).filter (fun y => ∀ k, zMark (e k) (y k) = true) =
      Fintype.piFinset fun k => piece (span (-524287) 1048576) (zMark (e k)) true := by
    ext y
    simp only [mem_filter, Fintype.mem_piFinset, mem_piece, forall_and]
  have count : ∑ y ∈ Fintype.piFinset fun _ : ι => span (-524287) 1048576, ind (∀ k, zMark (e k) (y k) = true) =
      #(Fintype.piFinset fun k => piece (span (-524287) 1048576) (zMark (e k)) true) := by
    rw [← pass, card_filter]
    push_cast
    exact sum_congr rfl fun _ _ => by unfold ind; congr
  rw [expect_eq_sum_div_card, count, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [z_card (he _), card_span _ (show 1048576 ≤ q by norm_num [q]), if_true, prod_const, card_univ]
  push_cast
  rw [div_pow]

set_option exponentiation.threshold 2000 in
theorem rates : (0.00939 : ℝ) ≤ (1048183 / 1048576) ^ (5 * 256) * (0.05 * (16 * 523383 / 8380417) ^ (6 * 256)) := by
  norm_num

theorem fixedChallenge (pieces : Pieces) (envY : EnvY) (envF : EnvF) : FixedChallenge := by
  intro A s mu o hs short
  set H : Bytes → Out := fun _ => o with hH
  have ne : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have s1 (a k) : Small (e1 H s mu a k) 196 := small_key _ hs.1 k
  have s2 (a k) : Small (e2 H s mu a k) 196 := small_key _ hs.2 k
  have s0 (a k) : Small (e0 H A s mu a k) 200704 := small_low _ _ k
  have near := pieces _ _ _ A _ hi (zMarks H s mu) (lowMarks H A s mu) psiY psiF
    (fun x => ind ((∀ k, x.2.1 k = true) ∧ Accepts x.2.2)) ne
    (fun a k => z_envelope envY (s1 a k)) (fun a k => low_envelope envF (mem_cell hi (a k)) (s2 a k) (s0 a k))
    fun _ => ind_range _
  have both (p p' : Prop) : ind (p ∧ p') = ind p * ind p' := by
    unfold ind; by_cases p <;> by_cases p' <;> simp [*]
  have z := share_z (e := scale (sampleInBall o) (modq s.1)) fun k => small_key _ hs.1 k
  have w := share_accepts (ι := Fin (6 * 256)) (by simp) (e := scale (sampleInBall o) (modq s.2))
    (d := scale (sampleInBall o) (Common.low (image A s))) (fun k => small_key _ hs.2 k) (abs_scale_low o _) short
  rw [Fintype.card_fin] at z w
  have ideal : 𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576, 𝔼 w,
      (fun x : Cells × Vec 5 Bool × Marks => ind ((∀ k, x.2.1 k = true) ∧ Accepts x.2.2))
        (view hi (zMarks H s mu) (lowMarks H A s mu) y w) =
      (𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576,
        ind (∀ k, zMark (scale (sampleInBall o) (modq s.1) k) (y k) = true)) *
      𝔼 w : Vec 6 Fq, ind (Accepts fun k => lowMark (scale (sampleInBall o) (modq s.2) k)
        (scale (sampleInBall o) (Common.low (image A s)) k : ℤ) (w k)) := by
    simp only [view, both, zMarks, lowMarks, e0, e1, e2, cAt, hH, scale_modq _ (Common.low _), modq, ← mul_expect,
      ← expect_mul]
  have real := expect_le_expect (s := nonce) fun y _ => le_signs (H := H) (A := A) (s := s) (mu := mu) (y := y)
  have h2 := (abs_le.1 near).1
  rw [ideal, z, show bound psiY psiF A = fine A from rfl] at h2
  have low := rates.trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [chance_attempt]
  simp only [view, cells_eq] at h2
  unfold nonce at *
  generalize (1048183 / 1048576 : ℝ) ^ (5 * 256) = P at h2 low
  linarith
end Common.LowBits

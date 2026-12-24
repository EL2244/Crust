import Pingo.Bound.Proof.Numbers
/-! # Pingo: the sums over blocks and pools, and the sums inside the games -/
set_option exponentiation.threshold 7000
noncomputable section
namespace Pingo.Bound.Proof
open Real Finset
open Glaze.Terms (bits es)
open Glaze.Proof
open Pingo.Scores (cutFactor cut)
open Pingo.Coin (Row rows eps)

/-! ## Table 2 -/
section Table
open Relation Squares

lemma sum_leaf (u : Leaf → ℝ) : ∑ e, u e = ∑ t, u (.dir t) + u .u := by
  rw [← Fintype.sum_equiv (proxy_equiv% Leaf) (fun x => u ((proxy_equiv% Leaf) x)) u fun _ => rfl]
  simp [Fintype.sum_sum_type]
  rfl

lemma sum_later (u : Later → ℝ) : ∑ e, u e = u .wrap + ∑ l, u (.shell l) + u .radius + u .pad + u .product + u .gap +
    ∑ l, u (.half l) + u .carry + ∑ j, u (.root1 j) + (u (.root3 0) + ∑ j : Fin 3, u (.root3 j.succ)) + ∑ j, u (.root4 j) +
    ∑ j, u (.root5 j) + ∑ j, u (.root6 j) + u .y1 + u .y2 + u .z := by
  rw [← Fintype.sum_equiv (proxy_equiv% Later) (fun x => u ((proxy_equiv% Later) x)) u fun _ => rfl, ← Fin.sum_univ_succ
    fun j => u (.root3 j)]
  simp [Fintype.sum_sum_type, add_assoc]
  rfl

lemma card_entry : Fintype.card Entry = 311 := by
  have h : ∑ _e : Entry, (1 : ℝ) = 311 := by
    rw [Fintype.sum_sum_type, sum_leaf, sum_later]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  generalize Fintype.card Entry = n at h
  exact_mod_cast h

lemma shares_le {known : Fin 13 → ℤ} {s : Shared ℤ} (h : Table known s) : ∑ e, share known s e ≤ proofSum := by
  rw [proofSum_eq, Fintype.sum_sum_type, sum_leaf, sum_later]
  linarith [h.dir, h.u, h.wrap, h.shell, h.radius, h.pad, h.product, h.gap, h.half, h.carry, h.root1, h.root3.1, h.root3.2,
    h.root4, h.root56, h.y2, h.z]

lemma halved_eq : halvedSum = (proofSum + ∑ e : Entry, 1 / 4 ^ e.size) / 2 := by
  rw [Fintype.sum_sum_type, sum_leaf, sum_later]
  simp only [Entry.size, Sum.elim_inl, Sum.elim_inr, Leaf.size, Later.size, Fin.succ_ne_zero, if_true, if_false, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [halvedSum, proofSum, table, Fin.sum_univ_succ]
  norm_num

lemma proof_le {known : Fin 13 → ℤ} {s : Shared ℤ} (h : Table known s) (two : Bool) :
    ∑ e, (proofEntry known s two e).square ≤ (if two then halvedSum else proofSum) / 4 ^ 43 := by
  have a := shares_le h
  cases two
  · simp only [Masks.Entry.square, proofEntry, pow_add, ← div_div, ← sum_div, Bool.false_eq_true, if_false]
    exact div_le_div_of_nonneg_right a (by positivity)
  · simp only [Masks.Entry.square, proofEntry, pow_add, ← div_div, ← sum_div, if_true, div_right_comm _ (2 : ℝ), add_div,
      sum_add_distrib]
    rw [halved_eq]
    unfold share at a
    linarith
end Table

lemma kappaSum_nonneg (ρ : Row) : 0 ≤ kappaSum ρ := by unfold kappaSum; positivity

lemma kappa_le {ρ : Row} {κ : Fin 128 → ℤ} (h : ∑ j, (κ j : ℝ) ^ 2 ≤ (ρ.Bt : ℝ) ^ 2 / 49) (two : Bool) :
    ∑ j, (kappaEntry κ two j).square ≤ (if two then (kappaSum ρ + 128 / 4 ^ 14) / 2 else kappaSum ρ) / 4 ^ 43 := by
  cases two
  · simp only [Masks.Entry.square, kappaEntry, Relation.kappaSize, ← sum_div, Bool.false_eq_true, if_false, kappaSum]
    linarith
  · simp only [Masks.Entry.square, kappaEntry, Relation.kappaSize, ← sum_div, if_true, kappaSum, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

lemma sum_le_count {α : Type} [Semiring α] [PartialOrder α] [IsOrderedRing α] {n m : ℕ} {u : Fin n → α} {c : α} (c0 : 0 ≤ c)
    (h : ∀ i, u i ≤ c) (hn : n ≤ m) : ∑ i, u i ≤ m * c := by
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.mono_cast hn) c0

lemma pieces_le {ι : Type} [Fintype ι] (u : ι → Masks.Entry) : ∑ e, (u e).pieces ≤ Fintype.card ι * 2 :=
  (sum_le_card_nsmul _ _ 2 fun e _ => by unfold Masks.Entry.pieces; split <;> omega).trans_eq (by simp)

lemma rows_Bt : ∀ ρ ∈ rows, ρ.Bt ≤ 7 * 2 ^ 18 := by decide

theorem sums : Sums := by
  have p0 : 0 ≤ proofSum := by rw [proofSum_eq]; norm_num
  have h0 : 0 ≤ halvedSum := le_trans (by norm_num) le_halvedSum
  refine ⟨card_entry.trans entries_eq.symm, entries_eq, by rw [proofSum_eq]; norm_num,
    fun ρ n two => ⟨fun known s hs hn => ⟨?_, ?_⟩, fun κ hκ hn => ⟨?_, ?_, fun hρ i u j => ?_⟩⟩⟩
  · refine (sum_le_count (by cases two <;> simp <;> positivity) (fun i => proof_le (hs i) two) hn).trans ?_
    rw [sBlock, ← mul_div_assoc]
    gcongr
    cases two
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have a : n ≤ ρ.active := hn.trans (by split <;> simp)
    refine (sum_le_count (Nat.zero_le _) (fun i => pieces_le _) a).trans_eq ?_
    rw [card_entry, entries_eq, Nat.cast_id]; ring
  · have k0 := kappaSum_nonneg ρ
    have c0 : 0 ≤ (if two then (kappaSum ρ + 128 / 4 ^ 14) / 2 else kappaSum ρ) / 4 ^ 43 := by split <;> positivity
    refine (sum_le_count (by positivity) (fun i => sum_le_count c0 (fun u => kappa_le (hκ i u) two) le_rfl) hn).trans ?_
    rw [sPool, mul_left_comm, ← mul_div_assoc, mul_div_assoc (turns ρ : ℝ)]
    gcongr
    cases two
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have a : n ≤ ρ.T := hn.trans (by split <;> simp)
    refine (sum_le_count (Nat.zero_le _) (fun i => sum_le_count (Nat.zero_le _) (fun u => pieces_le _) le_rfl) a).trans_eq ?_
    simp only [Fintype.card_fin, Nat.cast_id]; ring
  · have a : (κ i u j : ℝ) ^ 2 ≤ (ρ.Bt : ℝ) ^ 2 / 49 :=
      (single_le_sum (f := fun j => (κ i u j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hκ i u)
    have b : (ρ.Bt : ℝ) ≤ 7 * 2 ^ 18 := by exact_mod_cast rows_Bt ρ hρ
    have c : (κ i u j : ℝ) ^ 2 ≤ (2 ^ 18) ^ 2 := by nlinarith [ρ.Bt.cast_nonneg (α := ℝ)]
    have d : |(κ i u j : ℝ)| ≤ 2 ^ 18 := abs_le_of_sq_le_sq c (by norm_num)
    exact_mod_cast d

/-! ## The caps as reals -/

variable {t : Terms}

structure RealCaps (t : Terms) : Prop where
  T : (t.T : ℝ) ≤ 17
  active : (t.active : ℝ) ≤ 17
  f : (t.f : ℝ) ≤ 8
  Qh : (t.Qh : ℝ) ≤ 2 ^ 180
  Qn : (t.Qn : ℝ) ≤ 2 ^ 64
  Qp : (t.Qp : ℝ) ≤ 2 ^ 62
  Qa : (t.Qa : ℝ) ≤ 2 ^ 72
  Qs : (t.Qs : ℝ) ≤ 2 ^ 64

lemma realCaps (c : t.Caps) : RealCaps t :=
  ⟨by exact_mod_cast c.T, by exact_mod_cast c.active.trans c.T, by exact_mod_cast c.f, by exact_mod_cast c.Qh,
    by exact_mod_cast c.Qn, by exact_mod_cast c.Qp, by exact_mod_cast c.Qa, by exact_mod_cast c.Qs⟩

/-! ## Inside the games -/

theorem gameFour : GameFour := by
  have a : bits 254 + (bits 384 + bits 256 + bits 254) + bits 256 + bits 439 + (bits 253 + bits 384) + bits 430 ≤
      2 * bits 253 + 2 * bits 256 + 2 * bits 384 + bits 429 := by simp only [bits_num]; norm_num
  have b : 2 * bits 253 + 2 * bits 256 + 2 * bits 384 + bits 429 ≤ bits 251.8 :=
    le_trans (by simp only [bits_num]; norm_num) low_251_8
  refine ⟨a, b, fun t c => ?_⟩
  have r := realCaps c
  have v : (t.values : ℝ) ≤ 17 * (8 + 1) + 2 * (8 + 1) := by
    have := r.T; have := r.f
    rw [Terms.values]; push_cast; gcongr
  have d : t.active * bits 245 + 2 * t.values * (19 * bits 255) ≤ bits 240 := by
    simp only [bits_num]; linarith [r.active]
  refine ⟨d, ?_⟩
  have e := mul_le_mul_of_nonneg_left (a.trans b) (t.Qh.cast_nonneg (α := ℝ))
  have g := mul_le_mul_of_nonneg_left d (t.Qs.cast_nonneg (α := ℝ))
  simp only [Fin.sum_univ_five, Terms.change, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Terms.chk]
  linarith

lemma choose_two_le (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  simpa using Nat.choose_le_pow_div (α := ℝ) 2 n

lemma rotations_le (c : t.Caps) : (1 + bits 21.5) ^ t.f ≤ (1 + 1 / 2 ^ 21) ^ 8 := by
  have a := bits_floor (x := 21.5) 21 (by norm_num)
  have p := bits_pos 21.5
  exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ (by norm_num) c.f)

theorem otherGames : OtherGames := by
  intro t c
  have r := realCaps c
  have h0 : (0 : ℝ) ≤ t.Qh := t.Qh.cast_nonneg
  have rot := rotations_le c
  have p := bits_pos 21.5
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := choose_two_le t.Qn
    have := choose_two_le t.Qh
    have := mul_le_mul_of_nonneg_right r.Qn h0
    rw [Terms.clashes, Terms.digests]; simp only [bits_num]; nlinarith
  · have := mul_le_mul_of_nonneg_left low_254_9 h0
    rw [Terms.guesses]; simp only [bits_num]; linarith
  · have a : (2 : ℝ) ^ 82 * (65 / 1024) ^ 1536 ≤ bits 6000 := by rw [bits_lit]; norm_num
    have e : 0 ≤ es := by linarith [one_le_es]
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ t.Qa * (t.Qh + 64 * t.Qa) * es by positivity)
    rw [Terms.stale, Terms.mid]
    generalize (2 : ℝ) ^ 82 * (65 / 1024) ^ 1536 = u at this ⊢
    linarith
  · simp only [bits_num]; linarith
  · have a : cutFactor * es ≤ 1.01 := by rw [cutFactor, cut, es, bits_lit]; norm_num
    have b : (cutFactor * es) ^ t.active ≤ 1.01 ^ 17 :=
      (pow_le_pow_left₀ (mul_nonneg (by linarith [one_le_cut]) (by linarith [one_le_es])) a _).trans
        (pow_le_pow_right₀ (by norm_num) (c.active.trans c.T))
    rw [bits_lit 352, bits_lit 350]
    calc _ ≤ (1.01 : ℝ) ^ 17 * (1 + 1 / 2 ^ 21) ^ 8 * (1 / 2 ^ 352) := by gcongr
      _ ≤ _ := by norm_num
  · simp only [bits_num]; norm_num
  · have e : eps ≤ 1 / 2 ^ 42 := bits_floor 42 (by norm_num)
    have := eps_pos
    rw [bits_lit 30]
    calc _ ≤ (1 + 1 / 2 ^ 42 : ℝ) * (1 + 1 / 2 ^ 21) ^ 8 / (1 - 1 / 2 ^ 30) := by gcongr
      _ ≤ _ := by norm_num

theorem keyFigures : KeyFigures := by
  refine ⟨fun Λ h => lt_of_lt_of_le ?_ (add_le_add_right low_13_9 1), fun n hn => ?_⟩
  · rw [bits_lit] at h
    have e : exp Λ ≤ 1 / (1 - 1 / 2 ^ 101) :=
      (exp_le_exp.2 h).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    rw [bits_lit]
    calc _ ≤ (1 + 1 / 2 ^ 14 : ℝ) * (1 / (1 - 1 / 2 ^ 101)) := by gcongr
      _ < _ := by norm_num
  · have a : (n : ℝ) ≤ 24990 := by exact_mod_cast hn
    have b := up_92_43
    have c := bits_floor (x := 118.1) 118 (by norm_num)
    have := bits_pos 92.43
    have := bits_pos 118.1
    rw [bits_lit 66]
    calc _ ≤ (24990 : ℝ) * (2816 * (0.7579 / 2 ^ 92) + 1 / 2 ^ 118) := by gcongr
      _ < _ := by norm_num

/-! ## The small terms -/

lemma far_le : bits 6000 ≤ 1 / 2 ^ 700 := bits_floor 700 (by norm_num)

lemma free_le (c : t.Caps) {k : Keys} (hN : k.N ≤ 25) : t.free k ≤ 0.5648 / 2 ^ 90 := by
  have r := realCaps c
  have n : (k.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have := r.Qs; have := r.Qa; have := r.active; have := r.f
  have := bits_169_9; have := far_le; have := es_le_two
  have := (bits_pos 169.9).le; have := (bits_pos 6000).le
  have : 0 ≤ es := by linarith [one_le_es]
  rw [Terms.free, Terms.post, bits_lit 512, bits_lit 219, bits_lit 159, bits_lit 240, bits_lit 350, bits_lit 368, bits_lit 417]
  calc _ ≤ (25 : ℝ) ^ 2 * (1 / 2 ^ 512) +
        (1 / 2 ^ 219 + 2 ^ 64 * 17 * (1 / 2 ^ 159) + 2 ^ 64 * (1 / 2 ^ 240) + 2 ^ 72 * 8 * (0.536 / 2 ^ 169)) +
        (2 ^ 72 * 2 * (64 * 2 ^ 72) * (1 / 2 ^ 700) + 2 ^ 72 * (1 / 2 ^ 350)) + (2 ^ 72 * (1 / 2 ^ 368) + 1 / 2 ^ 417) := by gcongr
    _ ≤ _ := by norm_num

lemma perCall_le (c : t.Caps) : t.perCall ≤ 37.53 / 2 ^ 256 := by
  have := (realCaps c).Qa
  have := up_254_9; have := up_251_8; have := far_le; have := es_le_two
  have := (bits_pos 6000).le
  have : 0 ≤ es := by linarith [one_le_es]
  rw [Terms.perCall, bits_lit 256, bits_lit 252]
  calc _ ≤ (1 / 2 ^ 256 : ℝ) + 0.5359 / 2 ^ 254 + 1 / 2 ^ 252 + 0.5744 / 2 ^ 251 + 2 ^ 72 * 2 * (1 / 2 ^ 700) := by gcongr
    _ ≤ _ := by norm_num

theorem smallTerms : SmallTerms := by
  intro t k c hN hk
  have a := (free_le c hN).trans (le_trans (by norm_num) low_90_8)
  refine ⟨?_, a, a.trans (bits_anti (by norm_num)), (perCall_le c).trans (le_trans (by norm_num) low_250_7), ?_⟩
  · rw [Terms.run, hk]
    unfold Keys.run Terms.coin Terms.chk Terms.mid Terms.free Terms.perCall
    ring
  · rw [bits_lit 255]; linarith [perCall_le c, low_250_69]

theorem onceTerms : OnceTerms := by
  intro t k c hk
  have n : (t.Qn : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ t.Qn.cast_nonneg (realCaps c).Qn 2
  have := sq_nonneg (t.Qh : ℝ)
  rw [Terms.once, hk, Keys.once, Terms.digests, bits_lit 257, bits_lit 129, bits_lit 513, bits_lit 511, bits_lit 510]
  linarith

end Pingo.Bound.Proof

import Ml87.Glaze.Game.Rate.Proof.RampNumbers
import Glaze.Game.Rate.Proof.RampCount
import Ml87.Glaze.Common.Tools.SpectrumRounded
-- A copy of `Glaze.Game.Rate.Proof.Ramp` at the constants of ML-DSA-87.
/-! # The generating function of `Γ` for a rest at `T < N` -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Subgaussian Common.Spectrum Classical Finset Real
open scoped ENNReal
variable {ρ : Row} {S : Finset (Party ρ)} {i : Party ρ}

/-- The draws of a deal: a piece for each set, and a noise for each group. -/
abbrev Draw (ρ : Row) := PieceSet ρ ⊕ Finset (Party ρ)
/-- Their variances. A group with no estimate gets a noise that nothing reads. -/
def drawVar (ρ : Row) : Draw ρ → ℚ := Sum.elim (fun _ => ρ.α) fun G => (ρ.noise G).getD ρ.α
def dealOf (ω : Draw ρ → Pair) : Deal ρ :=
  ⟨fun U => ω (.inl U), fun G => if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, ω (.inl U) + ω (.inr G) else 0⟩
theorem deal_eq : deal ρ = (Subgaussian.pi fun k => wide ρ (drawVar ρ k)).map dealOf := by
  have e (s : PieceSet ρ → Pair) : (indep fun G => (ρ.noise G).elim (pure 0) fun a => (∑ U with Disjoint U.1 G, s U + ·) <$> wide ρ a) =
      (Subgaussian.pi fun G => wide ρ (drawVar ρ (.inr G))).map fun n G =>
        if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, s U + n G else 0 := by
    rw [indep_eq_pi, ← pi_map (fun G => wide ρ (drawVar ρ (.inr G))) fun G n =>
      if (ρ.noise G).isSome then ∑ U with Disjoint U.1 G, s U + n else 0]
    refine congrArg _ (funext fun G => ?_)
    simp only [drawVar, Sum.elim_inr]
    cases ρ.noise G with
    | none => exact (PMF.map_const _ _).symm
    | some a => simp only [Option.isSome_some, if_true, Option.getD_some, Option.elim_some]; rfl
  refine ext_mean fun g => ?_
  rw [pi_sum]
  simp only [deal, e, mean_bind', mean_pure', mean_map, mean_bind, indep_eq_pi]
  rfl

/-- The weight of a group in the rounded sum. -/
def groupPart (S : Finset (Party ρ)) (i : Party ρ) (G : Finset (Party ρ)) : ℚ := if i ∈ G then ρ.part #G #(G ∩ S) else 0
/-- The weight of each draw in the rounded sum, -/
def inCut (S : Finset (Party ρ)) (i : Party ρ) : Draw ρ → ℚ :=
  Sum.elim (fun U => ∑ G with Disjoint U.1 G, groupPart S i G) (groupPart S i)
/-- in the share, -/
def inShare (S : Finset (Party ρ)) (i : Party ρ) : Draw ρ → ℕ := Sum.elim (fun U => if i ∈ U.1 then 0 else ρ.D / #(S \ U.1)) fun _ => 0
/-- and in the rest before rounding. -/
def inRest (S : Finset (Party ρ)) (i : Party ρ) (k : Draw ρ) : ℚ := (inShare S i k - inCut S i k) / ρ.D

theorem noise_of_mem {G : Finset (Party ρ)} (h : i ∈ G) : ρ.noise G = ρ.groups[#G - 1]? := if_neg (ne_empty_of_mem h)
theorem co_cut (e : Finset (Party ρ) → Pair) (x : Place) :
    co (ρ.cut S i e) x = round ((co (∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • e G) x : ℚ) / ρ.Q) := by
  unfold co Row.cut; split_ifs <;> rfl

theorem rest_eq (D0 : 0 < ρ.D) (ω : Draw ρ → Pair) (x : Place) :
    (co (((dealOf ω).heldBy i).share S i - ρ.cut S i ((dealOf ω).heldBy i).estimate) x : ℝ) / ρ.D =
      ∑ k, (inRest S i k : ℝ) * co (ω k) x + slip ((1 : ℕ) * ∑ k, (inCut S i k : ℝ) * co (ω k) x) / ((1 : ℕ) * ρ.D) := by
  have cut : (co (∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • ((dealOf ω).heldBy i).estimate G) x : ℚ) / ρ.Q =
      ∑ k, inCut S i k * co (ω k) x := by
    have e : ∀ G, groupPart S i G * (∑ U with Disjoint U.1 G, (co (ω (.inl U)) x : ℚ) + co (ω (.inr G)) x) =
        if i ∈ G then (co (ρ.weight #G #(G ∩ S) • ((dealOf ω).heldBy i).estimate G) x : ℚ) / ρ.Q else 0 := fun G => by
      by_cases h : i ∈ G
      · simp only [groupPart, Deal.heldBy, dealOf, h, if_true, true_or, Row.part, noise_of_mem h, co_zsmul]
        split_ifs
        · rw [co_add, co_sum]; push_cast; ring
        · simp [co_zero]
      · simp [groupPart, h]
    rw [co_sum, Int.cast_sum, sum_div, sum_filter, ← sum_congr rfl fun G _ => e G, Fintype.sum_sum_type]
    simp only [inCut, Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib, sum_mul, mul_sum, sum_filter, ite_mul, mul_ite, zero_mul,
      mul_zero]
    rw [sum_comm]
  have share : (co (((dealOf ω).heldBy i).share S i) x : ℝ) =
      ∑ k : Draw ρ, (inShare S i k : ℝ) * co (ω k) x := by
    rw [Deal.share, co_sum, Int.cast_sum, sum_filter, Fintype.sum_sum_type]
    simp only [inShare, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, zero_mul, sum_const_zero, add_zero, co_nsmul]
    refine sum_congr rfl fun U _ => ?_
    generalize ρ.D / #(S \ U.1) = n
    by_cases h : i ∈ U.1 <;> simp [h, Deal.heldBy, dealOf]
  have D0 : (ρ.D : ℝ) ≠ 0 := by exact_mod_cast D0.ne'
  rw [co_sub, co_cut, cut, ← Rat.round_cast (α := ℝ), Int.cast_sub, share]
  simp only [inRest, slip, Nat.cast_one, one_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, div_mul_eq_mul_div, ← sum_div, sub_mul,
    sum_sub_distrib, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  ring

theorem inRest_piece (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (hi : i ∈ S) (U : PieceSet ρ) :
    inRest S i (.inl U) = if i ∈ U.1ᶜ then ρ.left #(U.1ᶜ ∩ S) else 0 := by
  have g : ∑ G with Disjoint U.1 G, groupPart S i G = ∑ G with i ∈ G ∧ G ⊆ U.1ᶜ, ρ.part #G #(G ∩ S) := by
    simp only [sum_filter, groupPart, subset_compl_iff_disjoint_left]
    exact sum_congr rfl fun G _ => by by_cases i ∈ G <;> by_cases Disjoint U.1 G <;> simp [*]
  simp only [inRest, inShare, inCut, Sum.elim_inl, g]
  by_cases h : i ∈ U.1
  · rw [if_pos h, if_neg (by simpa using h), sum_eq_zero fun G hG => absurd h (mem_compl.1 ((mem_filter.1 hG).2.2 (mem_filter.1 hG).2.1))]
    simp
  · rw [if_neg h, if_pos (mem_compl.2 h), sum_holding_in hi (mem_compl.2 h), card_compl_set U h0 h1, Row.left,
      show S \ U.1 = U.1ᶜ ∩ S by ext; simp [and_comm]]
theorem sum_pieces {R : Type} [AddCommMonoid R] (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (F : ℕ → R) :
    ∑ U : PieceSet ρ, (if i ∈ U.1ᶜ then F #(U.1ᶜ ∩ S) else 0) = ∑ V with i ∈ V, (if #V = ρ.m then F #(V ∩ S) else 0) := by
  rw [← sum_subtype (univ.filter fun U : Finset (Party ρ) => #U = ρ.T - 1) (by simp)
    fun U => if i ∈ Uᶜ then F #(Uᶜ ∩ S) else 0, sum_filter, sum_filter, ← Equiv.sum_comp ⟨compl, compl, compl_compl, compl_compl⟩]
  refine sum_congr rfl fun V _ => ?_
  have c : #Vᶜ = ρ.T - 1 ↔ #V = ρ.m := by
    have := card_le_univ V
    rw [card_compl, Row.m]; simp only [Fintype.card_fin] at this ⊢; omega
  simp only [Equiv.coe_fn_mk, compl_compl, c]
  split_ifs <;> rfl

/-- The number of holders of a draw that `i` holds, and the signers among them. -/
def kind (S : Finset (Party ρ)) (i : Party ρ) : Draw ρ → ℕ × ℕ := Sum.elim (fun U => if i ∈ U.1ᶜ then (ρ.m, #(U.1ᶜ ∩ S)) else (0, 0))
  fun G => if i ∈ G ∧ #G ≠ ρ.m then (#G, #(G ∩ S)) else (0, 0)
theorem card_kind (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (hS : #S = ρ.T') (hi : i ∈ S) {x : ℕ × ℕ} (hx : x ≠ (0, 0)) :
    #{k | kind S i k = x} = ρ.count x := by
  have e := sum_holding_all (R := ℕ) hi fun g a => if (g, a) = x then 1 else 0
  rw [hS, Fintype.card_fin] at e
  have p := sum_pieces (S := S) (i := i) h0 h1 fun a => if (ρ.m, a) = x then 1 else 0
  rw [card_filter, Fintype.sum_sum_type, Row.count]
  refine .trans (congrArg₂ _ (.trans (sum_congr rfl fun U _ => ?_) p) (sum_congr rfl (g := fun G => if i ∈ G then if #G = ρ.m then 0 else
    if (#G, #(G ∩ S)) = x then 1 else 0 else 0) fun G _ => ?_)) (.trans ?_ e)
  · by_cases h : i ∈ U.1ᶜ <;> simp only [kind, Sum.elim_inl, h, if_true, if_false, hx.symm]
  · by_cases h : i ∈ G <;> by_cases h' : #G = ρ.m <;> simp [kind, h, h', hx.symm]
  · rw [← sum_filter fun G => i ∈ G, ← sum_add_distrib]
    exact sum_congr rfl fun G _ => by by_cases h' : #G = ρ.m <;> simp [h']
theorem of_kind (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (D0 : 0 < ρ.D) (hi : i ∈ S) {k : Draw ρ} {x : ℕ × ℕ} (hx : x ≠ (0, 0)) (h : kind S i k = x) :
    inCut S i k = ρ.kindCut x ∧ inRest S i k = ρ.kindRest x ∧ drawVar ρ k = ρ.kindVar x := by
  have D0 : (ρ.D : ℚ) ≠ 0 := by exact_mod_cast D0.ne'
  cases k <;> simp only [kind, Sum.elim_inl, Sum.elim_inr] at h <;> split_ifs at h with c <;> subst h <;> try exact absurd rfl hx
  · rename_i U
    have r := inRest_piece h0 h1 hi U
    rw [if_pos c] at r
    simp only [Row.kindCut, Row.kindRest, Row.kindVar, if_true, ← r, drawVar, Sum.elim_inl, and_true]
    rw [inRest, mul_div_cancel₀ _ D0, inShare, Sum.elim_inl, if_neg (mem_compl.1 c), show S \ U.1 = U.1ᶜ ∩ S by ext; simp [and_comm]]
    ring
  · simp [Row.kindCut, Row.kindRest, Row.kindVar, c, inRest, inCut, inShare, groupPart, drawVar, noise_of_mem c.1]

theorem var_eq (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (hS : #S = ρ.T') (hi : i ∈ S) : ∑ k, inRest S i k ^ 2 * drawVar ρ k = ρ.restVar := by
  have pieces : ∑ U : PieceSet ρ, inRest S i (.inl U) ^ 2 * ρ.α =
      ∑ V with i ∈ V, (if #V = ρ.m then ρ.left #(V ∩ S) ^ 2 * ρ.α else 0) := by
    rw [← sum_pieces h0 h1 fun a => ρ.left a ^ 2 * ρ.α]
    exact sum_congr rfl fun U _ => by rw [inRest_piece h0 h1 hi]; split_ifs <;> simp
  have groups : ∑ G : Finset (Party ρ), inRest S i (.inr G) ^ 2 * (ρ.noise G).getD ρ.α =
      ∑ G with i ∈ G, (ρ.part #G #(G ∩ S) / ρ.D) ^ 2 * (ρ.groups[#G - 1]?).getD ρ.α := by
    rw [sum_filter]
    refine sum_congr rfl fun G _ => ?_
    by_cases h : i ∈ G
    · simp only [inRest, inShare, inCut, groupPart, Sum.elim_inr, h, if_true, noise_of_mem h]; ring
    · simp [inRest, inShare, inCut, groupPart, h]
  rw [Fintype.sum_sum_type]
  simp only [drawVar, Sum.elim_inl, Sum.elim_inr]
  rw [pieces, groups, ← sum_add_distrib, sum_holding_all hi fun g a => (if g = ρ.m then ρ.left a ^ 2 * ρ.α else 0) +
    (ρ.part g a / ρ.D) ^ 2 * (ρ.groups[g - 1]?).getD ρ.α, hS, Fintype.card_fin]
  rfl

/-- The widths of a draw. -/
def drawWidth (k : Draw ρ) : Place → ℝ := two (√(drawVar ρ k) * ρ.width.1) (√(drawVar ρ k) * ρ.width.2)

theorem priced {μ w s d : ℚ} {q n : ℕ} {u : ℝ} (hμ : 0 ≤ μ) (u0 : 0 < u) (hu : u ^ 2 = s) (q0 : 0 < q) (n0 : 0 < n) (h : Priced μ w s d q n) :
    2 * (μ : ℝ) * stepVar d ≤ 1 / 100 ∧ ∃ a, 0 < a ∧ a ^ 2 * q ^ 2 * (1 + 2 * (μ : ℝ) * (w ^ 2 * (n * u ^ 2))) ≤ n * u ^ 2 ∧
      2 * n * Gauss.delta (u / √2) + Gauss.delta a + stepCost q d μ ≤ price μ w s d q n := by
  obtain ⟨h1, h3, h2⟩ := h
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have hμ : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have q0 : (0 : ℝ) < q := by exact_mod_cast q0
  have n0 : (0 : ℝ) < n := by exact_mod_cast n0
  have e : (smooth μ w (n * s) q : ℝ) = n * u ^ 2 / (q ^ 2 * (1 + 2 * μ * (w ^ 2 * (n * u ^ 2)))) := by unfold smooth; push_cast; rw [hu]
  have E0 : (0 : ℝ) < smooth μ w (n * s) q := by rw [e]; positivity
  have h3 := mul_le_mul_of_nonneg_left (delta_le_spill h3) (show (0 : ℝ) ≤ 2 * n by positivity)
  rw [show √((s / 2 : ℚ) : ℝ) = u / √2 by push_cast; rw [← hu, sqrt_div (sq_nonneg _), sqrt_sq u0.le]] at h3
  push_cast at h1
  refine ⟨h1, √(smooth μ w (n * s) q), sqrt_pos.2 E0, le_of_eq ?_, ?_⟩
  · rw [sq_sqrt E0.le, e]; field_simp
  · have := delta_le_spill h2
    unfold price stepCost
    push_cast
    linarith

theorem steps (hw : ρ.Wide) (h0 : 0 < ρ.T) (h1 : ρ.T ≤ ρ.N) (D0 : 0 < ρ.D) {μ₁ μ₂ : ℚ} (m1 : 0 ≤ μ₁) (m2 : 0 ≤ μ₂) (Q0 : 0 < ρ.Q) (pos : ∀ k, 0 < drawVar ρ k) (hS : #S = ρ.T') (hi : i ∈ S) :
    ∀ (l : List ((ℕ × ℕ) × ℕ)) (M : ℕ) (s : Finset (Draw ρ)), ok ρ μ₁ μ₂ M l = true →
      (∀ k, kind S i k ∈ l.map (·.1) → k ∈ s) →
      Steps (fun k => wide ρ (drawVar ρ k)) co drawWidth (fun k => inRest S i k) (fun k => inCut S i k) ρ.D (two (μ₁ : ℝ) μ₂) s M
        (ρ.roundVar M l) (cost ρ μ₁ μ₂ M l)
  | [], M, s, h, _ => by
    obtain rfl : M = ρ.Q := of_decide_eq_true h
    have Q0 : (ρ.Q : ℚ) ≠ 0 := by exact_mod_cast Q0.ne'
    have g : ∀ G, ∃ z : ℤ, ρ.Q * groupPart S i G = z := fun G => by
      unfold groupPart Row.part
      split_ifs
      exacts [⟨_, mul_div_cancel₀ _ Q0⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
    choose z hz using g
    simp only [Row.roundVar, cost, Rat.cast_zero]
    refine .done fun k _ => ?_
    cases k with
    | inl U => exact ⟨∑ G with Disjoint U.1 G, z G, by
        have : ρ.Q * inCut S i (.inl U) = (∑ G with Disjoint U.1 G, z G : ℤ) := by simp [inCut, mul_sum, hz]
        exact_mod_cast this⟩
    | inr G => exact ⟨z G, by exact_mod_cast hz G⟩
  | x :: l, M, s, h, hs => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨x0, n0, fresh, odd, den, cop, p1, p2⟩, h⟩ := h
    set A : Finset (Draw ρ) := {k | kind S i k = x.1} with hA
    have card : #A = ρ.count x.1 := card_kind h0 h1 hS hi x0
    have sub : A ⊆ s := fun k hk => hs k (by simp [(mem_filter.1 hk).2])
    have ih := steps hw h0 h1 D0 m1 m2 Q0 pos hS hi l (M * x.2) (s \ A) h fun k c => mem_sdiff.2
      ⟨hs k (List.mem_cons_of_mem _ c), fun e => fresh ((mem_filter.1 e).2 ▸ c)⟩
    have q0 : 0 < x.2 := by omega
    obtain ⟨k₀, hk₀⟩ := card_pos.1 (card ▸ n0)
    have v0 : (0 : ℝ) < ρ.kindVar x.1 := by rw [← (of_kind h0 h1 D0 hi x0 (mem_filter.1 hk₀).2).2.2]; exact_mod_cast pos k₀
    have := Steps.step (w := ρ.kindRest x.1) (u := two (√(ρ.kindVar x.1) * ρ.width.1) (√(ρ.kindVar x.1) * ρ.width.2)) disjoint_sdiff ⟨k₀, hk₀⟩
      (Nat.odd_iff.2 odd) (Int.isCoprime_iff_gcd_eq_one.2 cop) (M := M) (wide_pos hw v0) (fun k hk => ?_)
      (e := two (price μ₁ (ρ.kindRest x.1) (ρ.kindVar x.1 * ρ.width.1 ^ 2) (M * ρ.D) x.2 (ρ.count x.1) : ℝ)
        (price μ₂ (ρ.kindRest x.1) (ρ.kindVar x.1 * ρ.width.2 ^ 2) (M * ρ.D) x.2 (ρ.count x.1))) (fun y => ?_) ih
    · rw [sum_two] at this
      convert this using 1
      · ext k; have := @sub k; simp only [mem_union, mem_sdiff]; tauto
      · simp only [Row.roundVar, stepVar]; push_cast; rfl
      · simp only [cost]; push_cast; rfl
    · obtain ⟨a, b, c⟩ := of_kind h0 h1 D0 hi x0 (mem_filter.1 hk).2
      have e : (((M * ρ.kindCut x.1 * x.2).num : ℚ) : ℝ) = (M * ρ.kindCut x.1 * x.2 : ℚ) := by rw [(Rat.den_eq_one_iff _).1 den]
      refine ⟨?_, by rw [b], by rw [drawWidth, c], by rw [c]; exact gauss₂_co _ _⟩
      rw [a, eq_div_iff (by exact_mod_cast q0.ne')]
      exact_mod_cast e.symm
    · have u0 := wide_pos hw v0 y
      have sq := wide_sq (ρ := ρ) v0.le y
      rw [card]
      unfold width two at *
      split_ifs at *
      · convert priced m1 u0 (by rw [sq]; push_cast; rfl) q0 n0 p1 using 6 <;> push_cast <;> rfl
      · convert priced m2 u0 (by rw [sq]; push_cast; rfl) q0 n0 p2 using 6 <;> push_cast <;> rfl

theorem drawVar_ge (gs : ∀ a ∈ ρ.groups, ρ.α ≤ a) (a₀ : ρ.α ≤ ρ.α₀.getD ρ.α) (k : Draw ρ) : ρ.α ≤ drawVar ρ k := by
  cases k with
  | inl U => exact le_rfl
  | inr G =>
    simp only [drawVar, Sum.elim_inr, Row.noise]
    split_ifs
    · exact a₀
    · cases e : ρ.groups[#G - 1]? with
      | none => exact le_rfl
      | some v => exact gs v (List.mem_of_getElem? e)

theorem plain_factor {E : ℚ} (h : Spills E) (s : Finset (Draw ρ)) :
    ∏ _k ∈ s, ENNReal.ofReal (1 + Gauss.delta √E) ^ 3840 ≤ .ofReal (exp (3840 * 2 ^ (ρ.N + 1) * spill E : ℚ)) := by
  have d0 := Gauss.delta_nonneg √E
  have c : #s ≤ 2 ^ (ρ.N + 1) := by
    have a : Fintype.card (PieceSet ρ) ≤ Fintype.card (Finset (Party ρ)) := Fintype.card_le_of_injective _ Subtype.val_injective
    have := card_le_univ s
    rw [Fintype.card_sum] at this
    rw [Fintype.card_finset, Fintype.card_fin] at a this
    omega
  have c : (#s : ℝ) ≤ 2 ^ (ρ.N + 1) := by exact_mod_cast c
  rw [prod_const, ← pow_mul, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_)
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  nlinarith [mul_le_mul c (delta_le_spill h) d0 (by positivity)]

theorem roundVar_nonneg : ∀ (l : List ((ℕ × ℕ) × ℕ)) (M : ℕ), 0 ≤ ρ.roundVar M l
  | [], _ => le_rfl
  | _ :: l, _ => add_nonneg (by positivity) (roundVar_nonneg l _)

/-- A smaller range of exponents. -/
theorem _root_.Common.Spectrum.Mgf.anti {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b μ μ' : ℝ} {C : ℝ≥0∞} (h : Mgf P s a b μ C)
    (le : μ' ≤ μ) : Mgf P s a b μ' C := fun l hl => h l fun j => ⟨by linarith [(hl j).1], (hl j).2⟩

/-- At `T < N`, for all `μ₀` with `μ₀ b ≤ n`. -/
theorem mgf_ramp (h : ρ ∈ rows) {μ₀ n C : ℚ} (facts : Ramp ρ n C) (hb : μ₀ * ρ.rampB ≤ n) (hS : #S = ρ.T') (hi : i ∈ S) :
    Mgf (deal ρ) (fun d => loads ρ ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) ρ.rampA ρ.rampB μ₀ (.ofReal C) := by
  obtain ⟨⟨T0, TN⟩, D0, Q0, ⟨α0, gs, a₀⟩, b0, ab, fine, n0, C0, sp, c1⟩ := facts
  have least := drawVar_ge gs a₀
  have pos : ∀ k, 0 < drawVar ρ k := fun k => α0.trans_le (least k)
  have hv := rows_var ρ h
  have hw := rows_wide ρ h
  set μ := n / ρ.rampB with hμ
  have μ0 : 0 ≤ μ := by positivity
  have μb : μ * ρ.rampB = n := by rw [hμ]; field_simp
  refine Mgf.anti ?_ (Rat.cast_le.2 (le_of_mul_le_mul_right (hb.trans μb.ge) b0))
  have var := var_eq T0 TN hS hi
  have r0 : 0 ≤ ρ.restVar := var ▸ sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (pos k).le
  have w0 := roundVar_nonneg (ρ := ρ) ρ.levels 1
  have m1 : 0 ≤ 128 * μ / ρ.var₁ := div_nonneg (by positivity) hv.1.le
  have m2 : 0 ≤ 128 * μ / ρ.var₂ := div_nonneg (by positivity) hv.2.le
  refine mgf_of_tilt hv (add_nonneg (by positivity) w0) (add_nonneg (by positivity) w0) μ0 ?_
  rw [deal_eq, Tilt.map]
  simp only [rest_eq D0]
  set m : Place → ℝ := two ((128 * μ / ρ.var₁ : ℚ) : ℝ) (128 * μ / ρ.var₂ : ℚ)
  have m0 : ∀ x, 0 ≤ m x := fun x => by unfold m two; split_ifs; exacts [Rat.cast_nonneg.2 m1, Rat.cast_nonneg.2 m2]
  have sq : ∀ k x, drawWidth (ρ := ρ) k x ^ 2 = drawVar ρ k * width ρ x := fun k => wide_sq (by exact_mod_cast (pos k).le)
  have varR : ∑ k, (inRest S i k : ℝ) ^ 2 * drawVar ρ k = ρ.restVar := by exact_mod_cast var
  have all : ∀ x, 2 * m x * (ρ.restVar * width ρ x) ≤ n := fun x => by
    have t1 : 2 * (128 * μ / ρ.var₁) * (ρ.restVar * ρ.width.1 ^ 2) ≤ n := by
      have : μ * ρ.rampA = 2 * (128 * μ / ρ.var₁) * (ρ.restVar * ρ.width.1 ^ 2) + 2 * (128 * μ / ρ.var₁) * ρ.roundVar 1 ρ.levels := by
        unfold Row.rampA Row.rampV₁; ring
      nlinarith [mul_le_mul_of_nonneg_left ab μ0, mul_nonneg m1 w0]
    have t2 : 2 * (128 * μ / ρ.var₂) * (ρ.restVar * ρ.width.2 ^ 2) ≤ n := by
      have : μ * ρ.rampB = 2 * (128 * μ / ρ.var₂) * (ρ.restVar * ρ.width.2 ^ 2) + 2 * (128 * μ / ρ.var₂) * ρ.roundVar 1 ρ.levels := by
        conv_lhs => unfold Row.rampB Row.rampV₂
        ring
      nlinarith [mul_nonneg m2 w0]
    have t1 := (Rat.cast_le (K := ℝ)).2 t1
    have t2 := (Rat.cast_le (K := ℝ)).2 t2
    unfold m width two
    split_ifs
    · push_cast at t1 ⊢; norm_num at t1 ⊢; linarith
    · push_cast at t2 ⊢; norm_num at t2 ⊢; linarith
  have t := (steps hw T0 TN D0 m1 m2 Q0 pos hS hi ρ.levels 1 univ fine fun _ _ => mem_univ _).tilt (by exact_mod_cast D0) (plain_factor sp)
    (fun k μ' hμ' => ?_) one_pos m fun x => ⟨m0 x, le_rfl⟩
  · refine Tilt.mono (by
      convert t using 2 with x
      simp only [sq, ← mul_assoc, ← sum_mul, varR]
      unfold width two Row.rampV₁ Row.rampV₂
      split_ifs <;> push_cast <;> ring) ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← Rat.cast_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_of c1 C0)
  · simp only [sq]
    refine tilt_wide hw (by exact_mod_cast pos k) (sqrt_pos.2 (by exact_mod_cast sp.1)) (fun x => (hμ' x).1) fun x => ?_
    have k3 : (ρ.α : ℝ) ≤ drawVar ρ k := by exact_mod_cast least k
    have w := width_ge hw x
    have one : (inRest S i k : ℝ) ^ 2 * drawVar ρ k ≤ ρ.restVar := varR ▸ single_le_sum (f := fun k => (inRest S i k : ℝ) ^ 2 * drawVar ρ k)
      (fun k _ => mul_nonneg (sq_nonneg _) (by exact_mod_cast (pos k).le)) (mem_univ k)
    have : 2 * μ' x * ((inRest S i k : ℝ) ^ 2 * (drawVar ρ k * width ρ x)) ≤ n := by
      refine le_trans ?_ (all x)
      rw [← mul_assoc ((inRest S i k : ℝ) ^ 2)]
      have := (hμ' x).1
      have := (hμ' x).2
      have : 0 ≤ width ρ x := le_trans (sq_nonneg _) w
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right one this) (mul_nonneg (mul_nonneg (sq_nonneg _)
        (by exact_mod_cast (pos k).le)) this) (mul_nonneg zero_le_two (m0 x))
    have n0 : (0 : ℝ) ≤ n := by exact_mod_cast n0
    have α0 : (0 : ℝ) < ρ.α := by exact_mod_cast α0
    rw [sq_sqrt (by exact_mod_cast sp.1.le)]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul (mul_le_mul k3 w (sq_nonneg _) (by linarith)) (by linarith) (by
      have := (hμ' x).1
      have : 0 ≤ width ρ x := le_trans (sq_nonneg _) w
      have : (0 : ℝ) ≤ drawVar ρ k := by linarith
      positivity) (mul_nonneg (by linarith) (le_trans (sq_nonneg _) w))
end Glaze.Game.Rate

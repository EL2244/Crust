import Pingo.Relation.Proof.Reals

/-! # Soundness, and the scores that a cheater can prove -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
open scoped RealInnerProductSpace

theorem sound_holds : Sound := fun r P i b p v h hP hp hv hm => by
  obtain ⟨w, hs⟩ := bounded_holds r i b p v (by have := h.extra.1; omega) hp hv
  obtain ⟨sp, sets, -⟩ := figures_holds.1 r h
  set s := values i p v
  have w' : s.Within (2 ^ 63) (2 ^ 16) :=
    ⟨fun t => (w.kappa t).trans (by gcongr), fun e => (w.leaf e).trans (by gcongr),
      fun e => (w.later e).trans (by gcongr), fun l => ⟨(w.sums l).1, (w.sums l).2.trans (by exact_mod_cast sets)⟩⟩
  have H := (noWrap_holds r P s h hP w').2.1 hm
  have hz : |s.later .z| ≤ rest := by simpa [Later.centre, Later.size, rest] using (w'.later .z).trans (by norm_num [Later.size])
  obtain ⟨l, F⟩ := integers_holds r P s H
  refine ⟨H, ?_, ⟨s, P.sent, rfl, H, hz, rfl⟩, l, F, fun q O hq hO => reals_holds r P s l q O h hq hO H hz F.names⟩
  rw [F.score, mask]
  simp only [hs, maskBit]
  norm_cast

theorem allowed_finite (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Option Early) :
    (allowed r c M σ x).Finite := by
  rcases x with _ | x
  · exact Set.finite_empty.subset fun n ⟨_, _, h, _⟩ => nomatch h
  set ψ := ∑ i, keyOf r c x.kappa i * ∑ t, M i t * x.a t
  set N : ℤ := r.theta + 2 ^ 48 + r.half + 98377 * |ψ|
  refine (Set.finite_Icc (-N) N).subset ?_
  rintro n ⟨s, o, e, H, hz, rfl⟩
  obtain rfl := Option.some.inj e
  obtain ⟨l, F⟩ := integers_holds r _ s H
  have h7 : s.later .product = ψ := by
    have := H .r7
    simp only [left, right, F.key.1, Int.cast_id] at this
    exact this
  have h8 := H .r8
  simp only [left, right, h7] at h8
  have gap : |s.later .gap| ≤ r.theta + 2 ^ 48 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
    have := (abs_le.1 hz).1
    rw [rest] at this
    nlinarith [F.gap, Int.natCast_nonneg r.theta]
  have rad : |s.later .radius * ψ| ≤ 98377 * |ψ| := by
    have := ends_mem l
    rw [abs_mul, abs_of_nonneg F.radius.1]
    exact mul_le_mul_of_nonneg_right (by have := F.radius.2; omega) (abs_nonneg _)
  rw [abs_le] at gap rad
  simp only [Set.mem_Icc, N]
  have := abs_nonneg ψ
  omega

theorem confined_holds : Confined := fun r c M σ x => by
  have fin := allowed_finite r c M σ x
  refine ⟨fin, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [least, largest, if_pos ⟨n, hn⟩, if_pos ⟨n, hn⟩]
    exact ⟨WithTop.coe_le_coe.2 (csInf_le fin.bddBelow hn), WithBot.coe_le_coe.2 (le_csSup fin.bddAbove hn)⟩
  · rw [least] at hn
    split_ifs at hn with h
    · exact WithTop.coe_eq_coe.1 hn ▸ h.csInf_mem fin
    · exact absurd hn WithTop.top_ne_coe
  · rw [largest] at hn
    split_ifs at hn with h
    · exact WithBot.coe_eq_coe.1 hn ▸ h.csSup_mem fin
    · exact absurd hn WithBot.bot_ne_coe

theorem norm_smul_unit (v : Glaze.Vec 257) : ‖v‖ • unit v = v := by
  rw [unit]
  split_ifs with h
  · simp [h]
  · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

theorem norm_keyOf {r : Row} {c : Fin 256 → ℤ} {κ : Fin 128 → ℤ} (h : ∑ k, spin c (whole κ) k ^ 2 ≤ r.Bt ^ 2) :
    ‖real (keyOf r c κ)‖ ≤ r.Bt := by
  refine norm_real_le ?_
  rw [Fin.sum_univ_castSucc]
  simp only [keyOf, Fin.snoc_castSucc, Fin.snoc_last, padOf]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have : ((Nat.sqrt n : ℕ) : ℤ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  rw [hn, Int.sqrt_natCast]
  omega

theorem le_shell {x : ℤ} {l : Fin 16} (h : x < start l) : l ≤ shell x ∧ shell x < 16 := by
  have fall : ∀ l l' : Fin 16, l' ≤ l → start l ≤ start l' := by decide +kernel
  refine ⟨?_, (card_filter_le _ _).trans_lt (by simp)⟩
  have : Icc 1 l.val ⊆ {l ∈ Icc 1 15 | x < start l} := fun j hj => by
    have hj := mem_Icc.1 hj
    have := fall l ⟨j, by omega⟩ hj.2
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hj.1, by omega⟩, h.trans_le (by exact_mod_cast this)⟩
  exact (by simp : l.val = #(Icc 1 l.val)).trans_le (card_le_card this)

theorem inner_form (r : Row) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (K A : Glaze.Vec 257) (hk : ‖K‖ ≤ r.Bt) :
    ⟪varpi⁻¹ • K, O ((2 ^ 13 : ℝ)⁻¹ • A)⟫ = -(‖K‖ * ‖A‖ / (2 ^ 13 * r.Bt) * dev r * -⟪unit K, O (unit A)⟫) := by
  have δ := delta_pos
  have e : ⟪K, O A⟫ = ‖K‖ * ‖A‖ * ⟪unit K, O (unit A)⟫ := by
    conv_lhs => rw [← norm_smul_unit K, ← norm_smul_unit A]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [scaled_inner, dev_eq, e]
  rcases Nat.eq_zero_or_pos r.Bt with z | z
  · have : ‖K‖ = 0 := le_antisymm (by simpa [z] using hk) (norm_nonneg _)
    simp [this]
  · have : (r.Bt : ℝ) ≠ 0 := by positivity
    field_simp

theorem lower_upper {B μ ν q ϱ ω : ℝ} {n : ℤ} (w0 : 0 ≤ ν * B) (ϱ0 : 0 ≤ ϱ) (ϱ1 : ϱ ≤ q)
    (close : |n * delta - (-B ^ 2 / 2 - ϱ * -(ν * B * ω))| ≤ μ) : lower B μ ν q ω ≤ n ∧ n ≤ upper B μ ν q ω := by
  have reach (t : ℝ) : ϱ * (ν * B * t) ≤ ν * B * q * max t 0 :=
    calc ϱ * (ν * B * t) ≤ ϱ * (ν * B * max t 0) := by gcongr; exact le_max_left _ _
      _ ≤ q * (ν * B * max t 0) := by gcongr
      _ = _ := by ring
  rw [abs_le] at close
  rw [lower, upper, neg_le, Int.le_floor, Int.le_floor, le_div_iff₀ delta_pos, le_div_iff₀ delta_pos]
  push_cast
  constructor <;> linarith [reach ω, reach (-ω), close.1, close.2]

theorem of_close {r : Row} {q : ℕ → ℝ} {c : Fin 256 → ℤ} {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {σ : ℤ} {x : Early} {n : ℤ}
    {t : ℝ} (proper : x.Proper r c) (ht : t ≤ q (x.top σ)) (close : Close r O (keyOf r c x.kappa) x.a t n) :
    minus r q c O σ (some x) ≤ n ∧ n ≤ plus r q c O σ (some x) := by
  obtain ⟨ϱ, ⟨ϱ0, ϱ1⟩, close⟩ := close
  rw [inner_form r O _ _ (norm_keyOf proper.2), ← Early.nu, ← Early.omega] at close
  simp only [minus, plus, if_pos proper, WithTop.coe_le_coe, WithBot.coe_le_coe]
  exact lower_upper (mul_nonneg (by rw [Early.nu]; positivity) (dev_nonneg r)) ϱ0 (ϱ1.trans ht) close

theorem between_extremes {r : Row} {q : ℕ → ℝ} {c : Fin 256 → ℤ} {M : Fin 257 → Fin 257 → ℤ}
    {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {σ : ℤ} {x : Option Early} (h : Tuned r) (hq : Ceilings q) (hO : Near near M O)
    {n : ℤ} (hn : n ∈ allowed r c M σ x) : minus r q c O σ x ≤ n ∧ n ≤ plus r q c O σ x := by
  obtain ⟨s, o, rfl, H, hz, rfl⟩ := hn
  obtain ⟨l, F⟩ := integers_holds r _ s H
  have top := le_shell F.rank.2
  exact of_close ⟨F.norm, F.room⟩ (hq.mono top.1 top.2) (reals_holds r ⟨c, M, σ, o⟩ s l q O h hq hO H hz F.names)

theorem bracket_holds : Bracket := by
  rintro r c M σ x h n ⟨s, o, e, H, hz, rfl⟩
  obtain rfl := Option.some.inj e
  obtain ⟨l, F⟩ := integers_holds r _ s H
  have h7 := H .r7
  have h8 := H .r8
  simp only [left, right, F.key.1, Int.cast_id] at h7 h8
  have top := le_shell F.rank.2
  have rise : ∀ l l' : Fin 16, l ≤ l' → ends l ≤ ends l' := by decide +kernel
  refine ⟨⟨F.norm, F.room⟩, s.later .radius, F.radius.1,
    F.radius.2.trans (Int.ofNat_le.2 (rise l ⟨_, top.2⟩ top.1)), ?_⟩
  have := gap_le F.gap hz h.le_theta
  rw [h8, h7] at this
  exact this

theorem rounded_holds : Rounded := fun η ε M A O hM hA v => by
  have η0 : 0 ≤ η := (abs_nonneg _).trans (hM 0 0)
  let d : Glaze.Vec 257 := WithLp.toLp 2 fun i => ∑ t, ((M i t : ℝ) / 2 ^ 24 - A i t) * v t
  have hd : ‖d‖ ≤ 257 * η / 2 ^ 24 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    have row (i) : d i ^ 2 ≤ 257 * (η / 2 ^ 24) ^ 2 * ∑ t, v t ^ 2 := by
      refine (sum_mul_sq_le_sq_mul_sq univ (fun t => (M i t : ℝ) / 2 ^ 24 - A i t) fun t => v t).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (sum_le_card_nsmul _ _ ((η / 2 ^ 24) ^ 2) fun t _ => sq_le_sq' ?_ ?_).trans (by simp)
      · linarith [(abs_le.1 (hM i t)).1]
      · linarith [(abs_le.1 (hM i t)).2]
    refine (sum_le_card_nsmul _ _ _ fun i _ => row i).trans_eq ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e : (WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * v t : Glaze.Vec 257) - O v =
      d + ((WithLp.toLp 2 fun i => ∑ t, A i t * v t) - O v) := by
    ext i
    simp only [d, PiLp.sub_apply, PiLp.add_apply, sub_mul, sum_sub_distrib]
    ring
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hd (hA v))

theorem extremes_holds : Extremes := fun r c => by
  refine ⟨fun x hx => ⟨by rw [Early.nu]; positivity, ?_⟩, fun q M O σ x h hq hO => ?_⟩
  · have hk := norm_keyOf hx.2
    have ha : ‖real x.a‖ ≤ 8200 := by exact_mod_cast norm_real_le (b := 8200) (hx.1.trans (by norm_num))
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    refine (mul_le_mul hk ha (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  · obtain ⟨-, -, lo, hi⟩ := confined_holds r c M σ x
    constructor
    · cases e : least r c M σ x with
      | top => exact le_top
      | coe n => exact (between_extremes h hq hO (lo n e)).1
    · cases e : largest r c M σ x with
      | bot => exact bot_le
      | coe n => exact (between_extremes h hq hO (hi n e)).2

theorem cheaters_holds : Cheaters := fun J C r c M σ x n hn => by
  rw [WithTop.coe_sum, WithBot.coe_sum]
  exact ⟨⟨sum_le_sum fun j hj => ((confined_holds r c _ _ _).2.1 _ (hn j hj)).1,
    sum_le_sum fun j hj => ((confined_holds r c _ _ _).2.1 _ (hn j hj)).2⟩, fun q O h hq hO =>
    ⟨sum_le_sum fun j hj => (between_extremes h hq (hO j hj) (hn j hj)).1,
      sum_le_sum fun j hj => (between_extremes h hq (hO j hj) (hn j hj)).2⟩⟩

end Pingo.Relation

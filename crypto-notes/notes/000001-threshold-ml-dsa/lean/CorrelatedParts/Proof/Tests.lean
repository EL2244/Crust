import CorrelatedParts.Statement.Signer
import RoomLocal.Proof.Tests
import RoomLocal.Proof.Smooth
import AllLive.Proof.Facts.Bridge
import RoomLocal.Proof.Masks
/-! # The key check, the test on integers, the good matrix and the responses -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Common Common.Gauss Real Negacyclic
open Finset hiding image
open scoped ENNReal
open AllLive (Filter shift wt V₀ εs)
open AllLive.Proof (Ix stacked gram_conj gram_zero signed_sq_le coin_below)
open RoomLocal (ς)
open RoomLocal.Proof (ς_pos ς_sq εs_cast)
variable {r : Row}

theorem V_pos (h : r.Sized) : (0 : ℝ) < r.V := by exact_mod_cast (Nat.zero_le _).trans_lt h.1
theorem B_pos (h : r.Sized) : 0 < r.live.B := div_pos (by exact_mod_cast h.2.1) (by norm_num)
theorem inner_eq (h : r.Sized) (a b : Pair) : r.inner a b = wt a b / (32 * r.V) := by
  have := V_pos h
  simp only [Row.inner, wt, ← sum_div]; push_cast; field_simp
theorem inner_self (r : Row) (a : Pair) : 0 ≤ r.inner a a :=
  add_nonneg (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (by positivity))
    (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (by positivity))
theorem short_int (r : Row) (x : Pair) (o : Out) (hx : r.Check x) (hc : Filter (sampleInBall o)) :
    10 ^ 8 * wt (shift (sampleInBall o) x) (shift (sampleInBall o) x) ≤ 32 * r.bnd ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 := by
  set c := sampleInBall o
  set g : Fin 256 → ℤ := mul c (conj c)
  set a₁ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.1 j) (conj (elt x.1 j)) k
  set a₂ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.2 j) (conj (elt x.2 j)) k
  set S := (univ : Finset (Fin 256)).filter fun d => 1 ≤ d.val ∧ d.val ≤ 127
  have e₁ : ∑ j, scale c x.1 j * scale c x.1 j = g 0 * a₁ 0 + 2 * ∑ d ∈ S, g d * a₁ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.1)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.1
  have e₂ : ∑ j, scale c x.2 j * scale c x.2 j = g 0 * a₂ 0 + 2 * ∑ d ∈ S, g d * a₂ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.2)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.2
  have e : wt (shift c x) (shift c x) = g 0 * (a₁ 0 + 32 * a₂ 0) + 2 * ∑ d ∈ S, g d * (a₁ d + 32 * a₂ d) := by
    simp only [wt, shift, e₁, e₂, mul_add, sum_add_distrib, mul_left_comm _ (32 : ℤ), ← mul_sum]; ring
  have g0 : g 0 ≤ 49 := by
    have := sampleInBall_square o
    have h : g 0 = square c := by rw [square_int]; simpa only [sq] using (dot_eq c c).symm
    rw [h]; exact_mod_cast this
  have a0 : 0 ≤ a₁ 0 + 32 * a₂ 0 :=
    add_nonneg (gram_zero x.1) (mul_nonneg (by norm_num) (gram_zero x.2))
  obtain ⟨-, room, spread⟩ := hx
  change 0 ≤ 32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) at room
  change 4 * 1250 * 10 ^ 16 * ∑ d ∈ S, (a₁ d + 32 * a₂ d) ^ 2 ≤
    (32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ S, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq S g fun d => a₁ d + 32 * a₂ d
  have nn : 0 ≤ ∑ d ∈ S, (a₁ d + 32 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize 32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 = R at *
  have key : 2 * 10 ^ 8 * ∑ d ∈ S, g d * (a₁ d + 32 * a₂ d) ≤ R - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) := by
    refine abs_le_of_sq_le_sq' ?_ room |>.2
    nlinarith [mul_le_mul_of_nonneg_right hc nn]
  rw [e]; nlinarith [mul_le_mul_of_nonneg_right g0 a0]

theorem short (h : r.Sized) {x : Pair} {o : Out} (hx : r.Check x) (hc : Filter (sampleInBall o)) :
    r.inner (shift (sampleInBall o) x) (shift (sampleInBall o) x) / (2 ^ 10) ^ 2 ≤ r.live.γ * r.live.B ^ 2 := by
  have V0 := V_pos h
  have := (Int.cast_le (R := ℝ)).2 (short_int r x o hx hc)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at this
  have e : r.live.γ * r.live.B ^ 2 * (2 ^ 10) ^ 2 * (32 * r.V) = 32 * r.bnd ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 / 10 ^ 8 := by
    change (1 - V₀ / r.V : ℝ) * (r.bnd / 10 ^ 4) ^ 2 * _ * _ = _; field_simp
  rw [inner_eq h, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), e, le_div_iff₀ (by norm_num)]
  linarith
theorem rule (h : r.Sized) (y v : Pair) (pad : ℤ) (hv : r.inner v v / (2 ^ 10) ^ 2 ≤ r.live.B ^ 2) :
    (unif _).map (r.accept y v pad) true = .ofReal (r.live.W (r.score y v (pad / ς))) := by
  set Z : ℝ := 32 * r.V with hZ
  have V0 := V_pos h
  have Z0 : 0 < Z := by positivity
  have b0 : (0 : ℝ) < r.bnd := by exact_mod_cast h.2.1
  have m0 : (0 : ℝ) < r.m := by exact_mod_cast h.2.2
  refine (coin_below _).trans ?_
  refine congrArg (fun n => ENNReal.ofReal (min 1 (((r.tab.getD n 0 : ℕ) : ℝ) / 2 ^ 63))) ?_
  refine congrArg card (Finset.ext fun j => ?_)
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  change _ ↔ (j : ℝ) / r.m - 10 ≤ _
  rw [inner_eq h] at hv
  rw [Row.score, inner_eq h, inner_eq h, ← hZ]
  rw [← hZ] at hv
  set s := √(r.live.B ^ 2 - wt v v / Z / (2 ^ 10) ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = r.live.B ^ 2 - wt v v / Z / (2 ^ 10) ^ 2 := Real.sq_sqrt (by linarith)
  have B0 : r.live.B = r.bnd / 10 ^ 4 := rfl
  set gap : ℝ := ((j : ℝ) - 10 * r.m) * r.bnd * 2 ^ 10 * Z - r.m * 10 ^ 4 * wt y v
  set k : ℝ := 10 ^ 4 * r.m * 2 ^ 10 * Z * s
  have k0 : 0 ≤ k := by positivity
  have k2 : k ^ 2 = r.m ^ 2 * Z * (r.bnd ^ 2 * (2 ^ 10) ^ 2 * Z - 10 ^ 8 * wt v v) := by
    simp only [k, mul_pow, s2, B0]; field_simp
  have e : ς * gap * |ς * gap| ≤ k * pad * |k * pad| ↔ (j : ℝ) / r.m - 10 ≤ (wt y v / Z / 2 ^ 10 + s * (pad / ς)) / r.live.B := by
    rw [signed_sq_le, B0, ← sub_nonneg, ← sub_nonneg (a := _ / _)]
    have : ((wt y v : ℝ) / Z / 2 ^ 10 + s * (pad / ς)) / (r.bnd / 10 ^ 4) - ((j : ℝ) / r.m - 10) =
        (k * pad - ς * gap) / (ς * r.m * r.bnd * 2 ^ 10 * Z) := by
      have := ς_pos; simp only [k, gap]; field_simp; ring
    rw [this, le_div_iff₀ (by have := ς_pos; positivity), zero_mul]
  rw [← e, abs_mul, abs_mul, abs_of_pos ς_pos, abs_of_nonneg k0, ← @Int.cast_le ℝ]
  have l : ς * gap * (ς * |gap|) = (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap * |gap|) := by rw [← ς_sq]; ring
  have l' : k * pad * (k * |(pad : ℝ)|) = pad * |(pad : ℝ)| * r.m ^ 2 * Z * (r.bnd ^ 2 * (2 ^ 10) ^ 2 * Z - 10 ^ 8 * wt v v) := by
    linear_combination (pad * |(pad : ℝ)|) * k2
  rw [l, l']
  simp only [gap, Z]
  push_cast
  norm_num

theorem score_near (h : r.Sized) (y v : Pair) (ξ : ℝ) :
    |r.score y v (round (ς * ξ) / ς) - r.score y v ξ| ≤ 1 / 2 ^ 57 := by
  have B0 := B_pos h
  have s0 := ς_pos
  unfold Row.score
  set u := √(r.live.B ^ 2 - r.inner v v / (2 ^ 10) ^ 2)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have uB : u ≤ r.live.B := Real.sqrt_le_iff.2 ⟨B0.le, by
    linarith [div_nonneg (inner_self r v) (sq_nonneg ((2 : ℝ) ^ 10))]⟩
  generalize r.inner y v / 2 ^ 10 = a
  have e : (a + u * ((round (ς * ξ) : ℤ) / ς)) / r.live.B - (a + u * ξ) / r.live.B = -(u / r.live.B / ς) * (ς * ξ - round (ς * ξ)) := by
    field_simp; ring
  have big : 2 ^ 56 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le |>.2
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc u / r.live.B / ς * |ς * ξ - round (ς * ξ)| ≤ 1 / 2 ^ 56 * (1 / 2) := by
        gcongr
        · exact (div_le_one B0).2 uB
        · exact abs_sub_round _
    _ = _ := by norm_num

/-- Goodness is that of the masked sum, on the stacked index. -/
theorem good_iff (A : Mat) : Good A ↔ AllLive.Proof.Good A := by
  have mem (ξ : Vec 5 ℝ × Vec 6 ℝ) : (∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n) ↔
      Sum.elim ξ.1 ξ.2 ∈ MomentMatching.dualLat (stacked A) :=
    ⟨fun h x hx => by simpa [Fintype.sum_sum_type] using h (fun j => x (.inl j), fun j => x (.inr j)) hx,
      fun h z hz => by simpa [Fintype.sum_sum_type] using h (Sum.elim z.1 z.2) hz⟩
  let F : {ξ : Vec 5 ℝ × Vec 6 ℝ // ξ ≠ 0 ∧ ∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n} ≃
      {ξ : Ix → ℝ // ξ ∈ MomentMatching.dualLat (stacked A) ∧ ξ ≠ 0} :=
    { toFun ξ := ⟨Sum.elim ξ.1.1 ξ.1.2, (mem _).1 ξ.2.2, fun z => ξ.2.1 (Prod.ext (funext fun j => congrFun z (.inl j))
        (funext fun j => congrFun z (.inr j)))⟩
      invFun ξ := ⟨(fun j => ξ.1 (.inl j), fun j => ξ.1 (.inr j)), fun z => ξ.2.2 (funext fun i => by
        cases i
        · exact congrFun (congrArg Prod.fst z) _
        · exact congrFun (congrArg Prod.snd z) _), (mem _).2 (by
          have : (Sum.elim (fun j => ξ.1 (.inl j)) fun j => ξ.1 (.inr j)) = ξ.1 := by funext i; cases i <;> rfl
          simpa only [this] using ξ.2.1)⟩
      left_inv _ := rfl
      right_inv ξ := Subtype.ext (by funext i; cases i <;> rfl) }
  unfold Good AllLive.Proof.Good MomentMatching.Good MomentMatching.smoothing
  rw [εs_cast, ← F.tsum_eq]
  refine iff_of_eq (congrArg (· ≤ _) (tsum_congr fun ξ => ?_))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, mul_pow, sq_sqrt (show (0 : ℝ) ≤ 32 by norm_num)]
  congr 3
  exact congrArg₂ _ (congrArg₂ _ (by norm_num [V₀]) rfl) (congrArg₂ _ (by norm_num [V₀]) rfl)

theorem tests : Tests :=
  ⟨by simp only [good_iff]; exact AllLive.Proof.fewBad, fun _ h => ⟨fun _ _ hx hc => short h hx hc, rule h, score_near h⟩⟩

theorem bare_eq (c : Rime.Challenge) (y x : Pair) : bare c y x = modq y.1 + (2 ^ 10 : Fq)⁻¹ • scale c (modq x.1) := by
  rw [bare, ← scale_smul]; congr 2; funext j; exact mul_comm ..
theorem responses : Responses := by
  intro g c y x s o hx
  have u : (2 ^ 10 : Fq)⁻¹ * 2 ^ 10 = 1 := by decide +kernel
  have z : modq (0 : Pair).1 = 0 := by funext j; simp [modq]
  have sum (x : Fin g → Pair) : ∑ i, modq (x i).1 = modq (∑ i, x i).1 := by funext j; simp [modq, Prod.fst_sum]
  have mul : modq ((2 ^ 10 : ℕ) • s + o).1 = (2 ^ 10 : Fq) • modq s.1 + modq o.1 := by funext j; simp [modq]; norm_num
  have : modq (∑ i, y i + shift c s).1 = modq (∑ i, y i).1 + scale c (modq s.1) := by
    funext j; simp only [modq, shift, Prod.fst_add, Pi.add_apply, Int.cast_add, cast_scale]; rfl
  simp only [bare_eq, sum_add_distrib, ← smul_sum, ← scale_sum, sum, hx, mul, scale_add, scale_smul, smul_add, smul_smul, this, z, zero_add]
  rw [u, one_smul, add_assoc]
end CorrelatedParts.Proof

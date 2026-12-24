import Pingo.Relation.Statement.Joins
import Pingo.Relation.Proof.Scores
import Pingo.Squares.Proof.Counts
import Pingo.Scores.Proof.Ends
import Pingo.Coin.Proof.Window

/-! # The joins with the folding, the shells and the window, and the closed form of the allowed scores -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

theorem folds_holds : Folds := fun R _ r P s last μ => by
  have hb : Function.Bijective fun ρ : Rule => (Fin.ofNat 37 ρ.index) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by rw [counts_holds.2.1]; simp⟩
    unfold Function.Injective; decide +kernel
  let e := Equiv.ofBijective _ hb
  refine ⟨⟨fun j => (e.symm j).sign * residue r P s (e.symm j), triple r P s last, fun w => ?_, μ⟩, rfl, rfl, ?_⟩
  · have h := batch_holds.2 R r P s (fun ρ => w (.ofNat _ ρ.index)) last
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    refine Eq.trans ?_ h
    simp only [triple, Folding.dot]
    rw [show (2 : ℕ) ^ 9 = 512 from rfl, Finset.sum_range]
    simp only [seq, Fin.is_lt, dite_true]
  · refine (e.surjective.forall.trans (forall_congr' fun ρ => ?_)).trans (holds_iff_residue r P s).symm
    change ((e.symm (e ρ)).sign : R) * residue r P s (e.symm (e ρ)) = 0 ↔ _
    rw [Equiv.symm_apply_apply]
    rcases batch_holds.1 ρ with h | h <;> simp [h]

theorem quantiles_holds : Quantiles :=
  ⟨Scores.Proof.ends', fun l _ => by rw [mul_div_cancel₀ _ (by norm_num), Int.ceil_natCast]⟩

theorem abs_le_sqrt {x N : ℤ} (h : 0 ≤ N) : |x| ≤ Int.sqrt N ↔ x ^ 2 ≤ N := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [Int.sqrt_natCast, ← Int.natCast_natAbs, Nat.cast_le, Nat.le_sqrt', ← Nat.cast_le (α := ℤ)]
  simp

theorem three {x : ℤ} (h0 : 0 ≤ x) (h : x < 2 ^ 32) : ∃ g : Fin 3 → ℤ, 4 * x + 1 = ∑ j, g j ^ 2 :=
  ⟨_, (Squares.long_proof (4 * x + 1) (by omega) (by omega) (by omega)).1.symm⟩

theorem four {x : ℤ} (h0 : 0 ≤ x) : ∃ g : Fin 4 → ℤ, x = ∑ j, g j ^ 2 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨![a, b, c, d], by rw [Fin.sum_univ_four, ← h]; simp⟩

theorem two_and_rest {θ η : ℤ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 ^ 68) (h : η ^ 2 ≤ θ ^ 2 + rest) :
    ∃ y y' z, θ ^ 2 - η ^ 2 = y ^ 2 + y' ^ 2 + z ∧ |z| ≤ rest := by
  rw [rest] at h ⊢
  by_cases c : 0 ≤ θ ^ 2 - η ^ 2
  · obtain ⟨a, a1, a2, a3, a4, a5⟩ := Squares.restSmall_proof _ c
    refine ⟨_, _, _, a, ?_⟩
    generalize (Squares.rest (θ ^ 2 - η ^ 2)).1 = y at *
    generalize (Squares.rest (θ ^ 2 - η ^ 2)).2.1 = y' at *
    generalize (Squares.rest (θ ^ 2 - η ^ 2)).2.2 = z at *
    have : y ≤ θ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg η, sq_nonneg y']) h0 |>.2
    have : y' ≤ y' ^ 2 := Int.le_self_sq _
    rw [abs_le]; omega
  · exact ⟨0, 0, θ ^ 2 - η ^ 2, by ring, by rw [abs_le]; omega⟩

theorem mem_allowed {r : Row} {c : Fin 256 → ℤ} {M : Fin 257 → Fin 257 → ℤ} {σ : ℤ} {x : Early} (h : Tuned r) (n : ℤ) :
    n ∈ allowed r c M σ (some x) ↔ x.Proper r c ∧ ∃ ϱ : ℤ, 0 ≤ ϱ ∧ ϱ ≤ ends (x.top σ) ∧
      |2 ^ 63 * n + r.half + ϱ * x.product r c M| ≤ slack r := by
  have S0 : (0 : ℤ) ≤ r.theta ^ 2 + rest := by rw [rest]; positivity
  constructor
  · rintro ⟨s, o, e, H, hz, rfl⟩
    obtain rfl := Option.some.inj e
    obtain ⟨l, F⟩ := integers_holds r _ s H
    have h7 := H .r7
    have h8 := H .r8
    simp only [left, right, F.key.1, Int.cast_id] at h7 h8
    have top := le_shell F.rank.2
    have rise : ∀ l l' : Fin 16, l ≤ l' → ends l ≤ ends l' := by decide +kernel
    refine ⟨⟨F.norm, F.room⟩, s.later .radius, F.radius.1,
      F.radius.2.trans (Int.ofNat_le.2 (rise l ⟨_, top.2⟩ top.1)), ?_⟩
    have : |s.later .gap| ≤ slack r := (abs_le_sqrt S0).2 (by have := F.gap; have := abs_le.1 hz; omega)
    rw [h8, h7] at this
    exact this
  rintro ⟨⟨hA, hK⟩, ϱ, ϱ0, ϱ1, hη⟩
  obtain ⟨bt, -, theta⟩ := h.sizes
  set u := x.leaf .u
  have r0 : 0 ≤ rank u σ := Int.emod_nonneg _ (by norm_num)
  have r1 : rank u σ < ranks := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨l16, -, -, rl⟩ := Scores.Proof.shellLargest _ r0 r1
  let L : Fin 16 := ⟨shell (rank u σ), l16⟩
  have hL := ends_mem L
  replace ϱ1 : ϱ ≤ ends L := ϱ1
  replace rl : rank u σ < start L := rl
  set N := r.Bt ^ 2 - ∑ k, spin c (whole x.kappa) k ^ 2 with hN
  have N0 : 0 ≤ N := sub_nonneg.2 hK
  set pad := padOf r c x.kappa with hpad
  have p0 : 0 ≤ pad := Int.sqrt_nonneg _
  have p1 : pad ^ 2 ≤ N := (abs_le_sqrt N0).1 (abs_of_nonneg p0).le
  have p2 : N < (pad + 1) ^ 2 := not_le.1 fun a => by
    have := (abs_le_sqrt N0).2 a
    rw [abs_of_nonneg (by omega)] at this
    have e : Int.sqrt N = pad := rfl
    omega
  have K0 : 0 ≤ ∑ k, spin c (whole x.kappa) k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have p3 : pad ≤ r.Bt := (abs_le_of_sq_le_sq' (by omega) (Int.natCast_nonneg _)).2
  have A0 : 0 ≤ ∑ t, x.a t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨g1, e1⟩ := three (x := 8200 ^ 2 - ∑ t, x.a t ^ 2) (by omega) (by omega)
  obtain ⟨g3, e3⟩ := four (x := 4 * (rank u σ * (start L - 1 - rank u σ)) + 1)
    (by have := mul_nonneg r0 (show 0 ≤ start L - 1 - rank u σ by omega); omega)
  obtain ⟨g4, e4⟩ := three (x := ϱ * (ends L - ϱ)) (mul_nonneg ϱ0 (by omega))
    (by have : (ends L : ℤ) ≤ 98377 := by exact_mod_cast hL.2
        nlinarith [sq_nonneg (ends L - 2 * ϱ)])
  obtain ⟨g5, e5⟩ := three (x := N - pad ^ 2) (by omega) (by nlinarith)
  obtain ⟨g6, e6⟩ := three (x := 2 * pad - (N - pad ^ 2)) (by nlinarith) (by omega)
  obtain ⟨y, y', z, e9, hz⟩ := two_and_rest (Int.natCast_nonneg _) theta ((abs_le_sqrt S0).1 hη)
  let o : Score := n
  let s : Shared ℤ := ⟨x.kappa, x.leaf, fun
    | .wrap => (u + σ) / 2 ^ 32
    | .shell l => if l.succ = L then 1 else 0
    | .radius => ϱ
    | .pad => pad
    | .product => x.product r c M
    | .gap => 2 ^ 63 * n + r.half + ϱ * x.product r c M
    | .half _ => 0
    | .carry => (o.val - n) / 2 ^ 13
    | .root1 j => g1 j
    | .root3 j => g3 j
    | .root4 j => g4 j
    | .root5 j => g5 j
    | .root6 j => g6 j
    | .y1 => y
    | .y2 => y'
    | .z => z, 0⟩
  have names : Names s L := fun l => by
    have first : ∀ L : Fin 16, (1 - ∑ l : Fin 15, if l.succ = L then 1 else 0 : ℤ) = if 0 = L then 1 else 0 := by
      decide +kernel
    exact Fin.cases (first L) (fun _ => rfl) l
  have beta (l) : s.beta l = 0 := by simp [Shared.beta, s]
  have score : s.score ⟨c, M, σ, o⟩ = n := by
    have : (o.val : ℤ) = n % (2 ^ 13 : ℕ) := ZMod.val_intCast n
    simp only [Shared.score, beta, mul_zero, sum_const_zero, s]
    push_cast at this ⊢
    omega
  have rk : s.rank ⟨c, M, σ, o⟩ = rank u σ := by
    simp only [Shared.rank, Scores.rank, ranks, s, Int.cast_id]
    push_cast
    omega
  have key : ∑ i, s.key ⟨c, M, σ, o⟩ i ^ 2 = r.Bt ^ 2 - N + pad ^ 2 := by
    rw [sum_key, hN, sub_sub_cancel]; rfl
  refine ⟨s, o, rfl, fun ρ => ?_, hz, score⟩
  cases ρ with
  | r1 => exact e1
  | r3 => simp only [left, right, rk, names.lastRank]; exact e3
  | r4 => simp only [left, right, names.lastRadius]; exact e4
  | r5 => simp only [left, right, key]; refine Eq.trans ?_ e5; ring
  | r6 => simp only [left, right, key]; refine Eq.trans ?_ e6; simp only [s]; ring
  | r7 => rfl
  | r8 => simp only [left, right, score]; rfl
  | r9 => exact e9
  | r2 l => simp only [left, right, names l]; split_ifs <;> rfl
  | r10 l => simp only [left, right, beta]; rfl

theorem ends_of_band {S h H ψ : ℤ} (hS : 2 ^ 63 ≤ S) (hH : 0 ≤ H) :
    IsLeast {n | ∃ ϱ, 0 ≤ ϱ ∧ ϱ ≤ H ∧ |2 ^ 63 * n + h + ϱ * ψ| ≤ S} (-((S + h + H * max ψ 0) / 2 ^ 63)) ∧
    IsGreatest {n | ∃ ϱ, 0 ≤ ϱ ∧ ϱ ≤ H ∧ |2 ^ 63 * n + h + ϱ * ψ| ≤ S} ((S - h + H * max (-ψ) 0) / 2 ^ 63) := by
  have reach (ϱ t : ℤ) (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ H) : ϱ * t ≤ H * max t 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) h0).trans (mul_le_mul_of_nonneg_right h1 (le_max_right _ _))
  refine ⟨⟨?_, fun n ⟨ϱ, h0, h1, h2⟩ => ?_⟩, ?_, fun n ⟨ϱ, h0, h1, h2⟩ => ?_⟩
  · rcases le_total ψ 0 with c | c
    · exact ⟨0, le_rfl, hH, by rw [max_eq_right c, abs_le]; omega⟩
    · exact ⟨H, hH, le_rfl, by rw [max_eq_left c, abs_le]; omega⟩
  · have := reach ϱ ψ h0 h1
    rw [abs_le] at h2; omega
  · rcases le_total ψ 0 with c | c
    · exact ⟨H, hH, le_rfl, by rw [max_eq_left (neg_nonneg.2 c), mul_neg, abs_le]; omega⟩
    · exact ⟨0, le_rfl, hH, by rw [max_eq_right (neg_nonpos.2 c), abs_le]; omega⟩
  · have := reach ϱ (-ψ) h0 h1
    rw [mul_neg] at this
    rw [abs_le] at h2; omega

theorem formula_holds : Formula := fun r c M σ x h => by
  refine ⟨mem_allowed h, fun p => ?_, fun p => ?_⟩
  · have S : 2 ^ 63 ≤ slack r := h.le_theta.trans ((le_abs_self _).trans
      ((abs_le_sqrt (by rw [rest]; positivity)).2 (by rw [rest]; omega)))
    have e : allowed r c M σ (some x) = {n | ∃ ϱ : ℤ, 0 ≤ ϱ ∧ ϱ ≤ ends (x.top σ) ∧
        |2 ^ 63 * n + r.half + ϱ * x.product r c M| ≤ slack r} := Set.ext fun n => (mem_allowed h n).trans (and_iff_right p)
    obtain ⟨lo, hi⟩ := ends_of_band (h := r.half) (ψ := x.product r c M) S (Int.natCast_nonneg (ends (x.top σ)))
    rw [← e] at lo hi
    rw [least, largest, if_pos ⟨_, lo.1⟩, if_pos ⟨_, lo.1⟩, lo.csInf_eq, hi.csSup_eq]
    exact ⟨rfl, rfl⟩
  · have e : ¬(allowed r c M σ (some x)).Nonempty := fun ⟨n, hn⟩ => p ((mem_allowed h n).1 hn).1
    rw [least, largest, if_neg e, if_neg e]
    exact ⟨rfl, rfl⟩

theorem total_holds : Total := fun r A C h hA => by
  have S (j) (hj : j ∈ C) := sound_holds r (A.pub j) j _ _ _ h (hA j hj).1 (hA j hj).2.1 (hA j hj).2.2.1 (hA j hj).2.2.2
  obtain ⟨⟨lo, hi⟩, ext⟩ := cheaters_holds _ C r A.c A.matrix A.shift A.early
    (fun j => (values j (A.pieces j) (A.masked j)).score (A.pub j)) fun j hj => (S j hj).2.2.1
  refine ⟨_, ?_, lo, hi, fun q O hq hO => ext q O h hq hO⟩
  rw [Int.cast_sum]
  exact sum_congr rfl fun j hj => (S j hj).2.1.symm

theorem windowed_holds : Windowed := fun r A S H b n top bottom v z hH hn hA lo hi t1 t2 w => by
  obtain ⟨m, e, m1, m2, -⟩ := total_holds r A (S \ H) (rowsTuned_holds r v z) hA
  have m1 := WithTop.coe_le_coe.1 (lo.trans m1)
  have m2 := WithBot.coe_le_coe.1 (m2.trans hi)
  obtain ⟨a, d, c⟩ := Coin.Proof.windowOfRow r v z _ S H b A.rho A.sent n m top bottom hH hn e m1 m2 t1 t2 w
  exact ⟨a, ⟨m, m1, m2, d⟩, c⟩

end Pingo.Relation

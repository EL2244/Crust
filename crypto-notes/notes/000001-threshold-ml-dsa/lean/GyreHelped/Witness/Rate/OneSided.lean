import Nunatak.Proof.Rate.Gap
import Common.Regularity.Proof.FineEnv
/-! # A lower bound reads the passing pieces alone

A test that holds only where each mark passes loses, from a uniform `w` to `w = A y`, at most the sum of the Fourier errors of the
passing pieces. The values that fail do not enter, so the envelopes of `fine` serve for windows narrower than the stock signer's
(`gap_fine`). -/
noncomputable section
namespace GyreHelped.Witness.Rate
open Classical Finset Common Common.Regularity Common.Regularity.Chars Common.Regularity.Num
open Nunatak.Protocol.RateProof
open scoped BigOperators

section Abstract
variable {F I K κ β γ : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {ψ : AddChar F ℂ} {L : (I → F) → K → F} {L' : (K → F) → I → F} {Y : Finset F} {cell : F → κ}
  {f : (K → κ) → I → F → β} {g : (K → κ) → K → F → γ} {psiY psiW : F → ℝ}

theorem lower_le (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0) (hne : Y.Nonempty)
    (okY : β → Prop) (okW : γ → Prop) [DecidablePred okY] [DecidablePred okW]
    (hY : ∀ a i x, ∑ b, (if okY b then ‖sumAt ψ {s ∈ Y | f a i s = b} x‖ else 0) ≤ #Y * psiY x)
    (hW : ∀ a k x, ∑ c, (if okW c then ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} x‖ else 0) ≤
      #({w | cell w = a k} : Finset F) * psiW x)
    (D : (K → κ) × (I → β) × (K → γ) → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (hs : ∀ x, D x ≠ 0 → (∀ i, okY (x.2.1 i)) ∧ ∀ k, okW (x.2.2 k)) :
    (𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (viewOf cell f g y w)) -
      ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i) ≤ 𝔼 y ∈ Fintype.piFinset fun _ => Y, D (viewOf cell f g y (L y)) := by
  have hN : (0 : ℝ) < #(Fintype.piFinset fun _ : I => Y) := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 fun _ => hne).card_pos
  let P (v : K → F) (a : K → κ) (k : K) (c : γ) : ℝ :=
    (if okW c then ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} (v k)‖ else 0) / Fintype.card F
  let Q (v : K → F) (a : K → κ) (i : I) (b : β) : ℝ := if okY b then ‖sumAt ψ {s ∈ Y | f a i s = b} (L' v i)‖ else 0
  have P0 (v a k c) : 0 ≤ P v a k c := by simp only [P]; split_ifs <;> positivity
  have Q0 (v a i b) : 0 ≤ Q v a i b := by simp only [Q]; split_ifs <;> positivity
  have one (x : (K → κ) × (I → β) × (K → γ)) : D x * share Y cell f g x -
      D x * #{y ∈ Fintype.piFinset (pieceY Y f x) | ∀ k, L y k ∈ pieceW cell g x k} ≤
      ∑ v ∈ univ.erase 0, (∏ k, P v x.1 k (x.2.2 k)) * ∏ i, Q v x.1 i (x.2.1 i) := by
    by_cases hx : D x = 0
    · rw [hx, zero_mul, zero_mul, sub_zero]
      exact sum_nonneg fun v _ => mul_nonneg (prod_nonneg fun _ _ => P0 ..) (prod_nonneg fun _ _ => Q0 ..)
    have h := count_le hψ adjoint h0 (pieceY Y f x) (pieceW cell g x)
    simp only [P, Q, if_pos ((hs x hx).1 _), if_pos ((hs x hx).2 _)]
    rw [← mul_sub]
    refine le_trans ?_ h
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hD x).1).trans (mul_le_of_le_one_left (abs_nonneg _) (hD x).2)
  have total : ∑ x : (K → κ) × (I → β) × (K → γ), ∑ v ∈ univ.erase 0, (∏ k, P v x.1 k (x.2.2 k)) * ∏ i, Q v x.1 i (x.2.1 i) ≤
      #(Fintype.piFinset fun _ : I => Y) * ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun v _ => (sum_views (P v) (Q v)).trans_le ?_
    calc _ ≤ ∑ a : K → κ, (∏ k, (#({w | cell w = a k} : Finset F) * psiW (v k) / Fintype.card F : ℝ)) *
          ∏ i, (#Y * psiY (L' v i) : ℝ) := by
          refine sum_le_sum fun a _ => ?_
          have n1 (k) : 0 ≤ ∑ c, P v a k c := sum_nonneg fun _ _ => P0 ..
          have n2 (i) : 0 ≤ ∑ b, Q v a i b := sum_nonneg fun _ _ => Q0 ..
          have l1 := prod_le_prod₀ (s := univ) (fun k _ => n1 k) fun k _ =>
            (sum_div _ _ _).ge.trans (div_le_div_of_nonneg_right (hW a k (v k)) (Nat.cast_nonneg _))
          exact mul_le_mul l1 (prod_le_prod₀ (fun i _ => n2 i) fun i _ => hY a i _) (prod_nonneg fun i _ => n2 i)
            ((prod_nonneg fun k _ => n1 k).trans l1)
      _ = _ := by
          rw [← sum_mul, sum_cells, prod_mul_distrib, Fintype.card_piFinset, Nat.cast_prod]
          ring
  have all := (sum_le_sum fun x (_ : x ∈ univ) => one x).trans total
  rw [sum_sub_distrib] at all
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card (Fintype.piFinset fun _ => Y), sum_view, sum_flat, sub_le_iff_le_add,
    div_add' _ _ _ hN.ne', div_le_div_iff_of_pos_right hN]
  linarith
end Abstract

theorem lower_pieces (κ β γ : Type) [Fintype κ] [Fintype β] [Fintype γ] (A : Mat) (Y : Finset Fq) (cell : Fq → κ)
    (f : Vec 6 κ → Vec 5 (Fq → β)) (g : Vec 6 κ → Vec 6 (Fq → γ)) (psiY psiW : Fq → ℝ) (okY : β → Prop) (okW : γ → Prop)
    [DecidablePred okY] [DecidablePred okW] (D : Vec 6 κ × Vec 5 β × Vec 6 γ → ℝ) (hne : Y.Nonempty)
    (hY : ∀ a i x, ∑ b, (if okY b then ‖hat (piece Y (f a i) b) x‖ else 0) ≤ #Y * psiY x)
    (hW : ∀ a k (S : Finset Fq), (∀ s, s ∈ S ↔ cell s = a k) → ∀ x,
      ∑ c, (if okW c then ‖hat (piece S (g a k) c) x‖ else 0) ≤ #S * psiW x)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hs : ∀ x, D x ≠ 0 → (∀ i, okY (x.2.1 i)) ∧ ∀ k, okW (x.2.2 k)) :
    (𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (view cell f g y w)) - bound psiY psiW A ≤
      𝔼 y ∈ Fintype.piFinset fun _ => Y, D (view cell f g y (A.app y)) := by
  simp only [piece, hat_eq] at hY hW
  have h := lower_le (ZMod.isPrimitive_stdAddChar q) (adj_dot A) (adj_zero A) (cell := cell) hne okY okW hY
    (fun a k => hW a k _ fun s => by simp) D hD hs
  unfold bound
  exact h

/-- Two intervals that make up a window of a cell, under the envelope of `fine`. -/
theorem envPass (a b : ℤ) (C n₁ n₂ : ℕ) (hC : C = 523776 ∨ C = 523777) (hsum : n₁ + n₂ = 523301) (h : span b 523301 ⊆ span a C)
    (x : Fq) : ‖hat (span b n₁) x‖ + ‖hat (span (b + n₁) n₂) x‖ ≤ C * psiF x := by
  have old := envR a b C n₁ n₂ hC hsum h x
  have h1 := norm_hat_span_mul_le b (w := n₁) (by simp only [q]; omega) x
  have h2 := norm_hat_span_mul_le (b + n₁) (w := n₂) (by simp only [q]; omega) x
  have C0 : (523776 : ℝ) ≤ C := by exact_mod_cast (show 523776 ≤ C by omega)
  have P1 := norm_nonneg (hat (span b n₁) x)
  have P2 := norm_nonneg (hat (span (b + n₁) n₂) x)
  have R0 := norm_nonneg (hat (span a C \ span b 523301) x)
  rw [psiW, phiW] at old
  rw [psiF, phiF]
  generalize x.valMinAbs.natAbs = n at *
  generalize ‖hat (span b n₁) x‖ = P at *
  generalize ‖hat (span (b + n₁) n₂) x‖ = P' at *
  generalize ‖hat (span a C \ span b 523301) x‖ = R at *
  split_ifs with h10 hm
  · rw [if_pos h10] at old; linarith
  · have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have low : (P + P') * (3.1415 * n / 8380417) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (Fine.sin_ang_mid hm) (add_nonneg P1 P2)).trans (by linarith)
    have key : P + P' ≤ C * (10.19 / n) := by
      rw [mul_div_assoc', le_div_iff₀ n0]
      nlinarith
    nlinarith
  · rw [if_neg h10, if_neg (by omega)] at old; linarith

theorem markZ_pass {b : ℤ} (h0 : -524287 ≤ b) (h1 : b + 1047125 ≤ 524289) (x : Fq) :
    ∑ c : Bool, (if c = true then ‖hat (piece (span (-524287) 1048576) (markZ b) c) x‖ else 0) ≤
      #(span (-524287) 1048576) * psiY x :=
  le_trans (sum_le_sum fun c _ => by split_ifs; exacts [le_rfl, norm_nonneg _]) (markZ_envelope h0 h1 x)

theorem markR_pass {S : Finset Fq} {a : ZMod 16} (hS : ∀ s, s ∈ S ↔ hi s = a) {r : ℤ} (h0 : -261887 ≤ r)
    (h1 : r + 523301 ≤ 261889) {m : ℕ} (hm : m ≤ 523301) (up : Bool) (x : Fq) :
    ∑ c : Option Bool, (if c ≠ none then ‖hat (piece S (markR (523776 * (a.val : ℤ) + r) m up) c) x‖ else 0) ≤ #S * psiF x := by
  have hl := least_cases a
  have hC : (261889 - least a).toNat = 523776 ∨ (261889 - least a).toNat = 523777 := by omega
  obtain rfl : S = span (523776 * a.val + least a) (261889 - least a).toNat :=
    Finset.ext fun s => (hS s).trans (cell_iff a s)
  generalize hb : 523776 * (a.val : ℤ) + r = b
  have hsub : span b 523301 ⊆ span (523776 * a.val + least a) (261889 - least a).toNat := span_sub (by omega) (by omega)
  have p1 : piece (span (523776 * a.val + least a) (261889 - least a).toNat) (markR b m up) (some true) = endSpan b m up :=
    piece_eq fun s => by
      rw [markR_true hm]
      exact ⟨fun h => h.2, fun h => ⟨hsub (endSpan_sub hm up h), h⟩⟩
  have p2 {T : Finset Fq} (hT : ∀ s, s ∈ span b 523301 ∧ s ∉ endSpan b m up ↔ s ∈ T) :
      piece (span (523776 * a.val + least a) (261889 - least a).toNat) (markR b m up) (some false) = T :=
    piece_eq fun s => by
      rw [markR_false, ← hT]
      exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
  rw [Fintype.sum_option, Fintype.sum_bool, if_neg (by simp), if_pos (by simp), if_pos (by simp), zero_add, p1,
    card_span _ (by unfold q; omega)]
  cases up
  · have e : endSpan b m false = span b m := if_neg (by simp)
    have key := envPass _ b _ m (523301 - m) hC (by omega) hsub x
    rw [p2 fun s => by rw [e]; exact (span_split (n₂ := 523301 - m) (by omega) s).1, e]
    linarith
  · have e : endSpan b m true = span (b + ((523301 - m : ℕ) : ℤ)) m := by
      rw [endSpan, if_pos rfl, Nat.cast_sub hm]
      congr 1
      push_cast
      ring
    have key := envPass _ b _ (523301 - m) m hC (by omega) hsub x
    rw [p2 fun s => by rw [e]; exact (span_split (n₁ := 523301 - m) (by omega) s).2, e]
    linarith

/-- **`A y` may be replaced by a uniform vector** in a lower bound on a fit, at a loss of `fine A`. -/
theorem gap_fine (A : Mat) (V : Windows) (hV : V.Placed) :
    (𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0) - fine A ≤ 𝔼 y ∈ box, if V.Fits y (A.app y) then (1 : ℝ) else 0 := by
  have hD : ∀ x, 0 ≤ V.test x ∧ V.test x ≤ 1 := fun x => by unfold Windows.test; split_ifs <;> norm_num
  have key := lower_pieces _ _ _ A (span (-524287) 1048576) hi (fun a i => markZ (V.z a i))
    (fun a k => markR (V.start a k) (V.m a k) (V.up a k)) psiY psiF (· = true) (· ≠ none) V.test
    ⟨((0 : ℤ) : Fq), mem_span.2 ⟨0, by norm_num, by norm_num, rfl⟩⟩
    (fun a i x => markZ_pass (hV.z a i).1 (hV.z a i).2 x)
    (fun a k S hS x => markR_pass hS (hV.r a k).1 (hV.r a k).2 (hV.m a k) (V.up a k) x) hD fun x hx => by
      have : V.Marked x := by_contra fun h => hx (if_neg h)
      exact ⟨this.2.1, this.2.2.1⟩
  simp only [test_view V hV] at key
  exact key
end GyreHelped.Witness.Rate

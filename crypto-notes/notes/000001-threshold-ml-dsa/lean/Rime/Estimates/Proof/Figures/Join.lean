import Rime.Estimates.Proof.Figures.Row
import Rime.Estimates.Proof.Figures.Spec
import Rime.Estimates.Proof.Figures.Star
import Rime.Estimates.Proof.High
import Rime.Proof.Figures.Top
open Common Rime.Constants
noncomputable section
namespace Rime.Estimates.Figs
open Finset Shared.Games Shared.GamesRime Real Rime.Constants
open scoped ENNReal
theorem piece_of {ρ : Row} (h : Fit ρ) : moment 16384 (Rest.Core.sampled ρ.dist ρ.family) (Piece.hinted ρ.dist ρ.family) ≤
    .ofReal (exp (16383 * ((1 + ρ.family.length) * vector))) := by
  have := star_of (fun k : Fin ρ.family.length => ρ.family[k]) h.piece (fun k => h.hints _ (List.getElem_mem _))
    fun s z => (List.ofFn fun k => z k + scaled s, s)
  rw [← Shared.Join.each_eq_prodLaw] at this
  simp only [Rest.Core.sampled, Rest.hintLaw, PMF.map_comp]
  exact this
theorem holds_of (G : Piece.Lemmas) {ρ : Row} (h : Fit ρ) (g : Piece.Sound ρ.dist ρ.family) {a : ℝ} (ha : 2 ≤ a) :
    (figFlags ρ a).HoldsFlags ρ (ec - 1) (fR (ofRow ρ) a (ofRow ρ).bmax) := by
  obtain ⟨top, hf, hm⟩ := signs_of h.fine ha
  have hV : 2 * 1183 ^ 2 ≤ ρ.V := (ok_of h.fine).V
  have v := vector_nonneg
  exact {
    common := {
      order := ha
      e := ⟨one_le_ec, ec_le.trans (by norm_num)⟩
      half := by constructor <;> (simp only [figFlags, p0]; norm_num)
      signs := ⟨by change 0 ≤ deltaA; unfold deltaA; positivity, by change 0 ≤ deltaE; unfold deltaE; positivity,
        by change 0 ≤ cell; unfold cell; positivity, v, by change 0 ≤ (1 + (_ : ℕ)) * vector; positivity, hf, hm⟩
      good := fewBad
      even := fewUneven
      flat := fun A hA V e k h1 m => Constants.flat A k V m hA h1 (by obtain rfl : V = ρ.V := e; omega)
      rate := fun g hg key C => (picks g ρ.hidden key C hg).2.1
      cell := fun A off w1 => cells_hold A ρ.hidden ρ.t off w1
      nonce := fun V e => by obtain rfl : V = ρ.V := e; exact nonce_of h.nonce }
    piece := piece_of h
    grid := G _ _ g
    above := ⟨h.fine.one_lt_M, sub_nonneg.2 one_le_ec, top⟩
    weights := ⟨fun k h1 h2 => h.divides.2 k (h2.trans (min_le_left ..)) h1 (h2.trans (min_le_right ..)), by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt h.fine.1 h.divides.1⟩
    cut := fun _ hN _ hc _ hx u => cut_of h.nonce h.range hN hc hx u
    step := fun _ hN => step_of h.fine h.Z h.sides ha hN
    peel := fun A hA => peel A ρ.V hA hV }
theorem holdsFlags_of (G : Piece.Lemmas) (g : ∀ ρ ∈ rows, Piece.Sound ρ.dist ρ.family) : HoldsFlags :=
  fun ρ hρ _ ha => holds_of G (rows_fit ρ hρ) (g ρ hρ) ha

theorem met : Met := by
  have r : ∀ ρ ∈ rows, let mean : ℤ := 49 * (2 ^ 88 / ρ.nom / 2 ^ 48) / 2 ^ 10 + 1
      0 < ρ.nb ∧ ρ.off + ρ.tilt * mean + 1176 ≤ 0 ∧ mean ≠ 4 * 2 ^ 30 := by decide +kernel
  exact ⟨⟨unit, fun e => by simpa [unit] using congrFun (congrArg Prod.fst e) 0, fun ρ hρ => check_unit (r ρ hρ)⟩, Constants.met.2⟩
theorem needed : Needed := by
  refine ⟨(fun i => if i = 0 then 1000000 else 0, 0), fun ρ hρ c hc => ?_⟩
  have small : (ofRow ρ).xe * ρ.nom < 10 ^ 12 := (by decide +kernel : ∀ ρ ∈ rows, (ofRow ρ).xe * ρ.nom < 10 ^ 12) ρ hρ
  have w : #{k | c k ≠ 0} = 49 := by have := hc.2; simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (show 0 < #{k | c k ≠ 0} by omega)
  have hk : c k ≠ 0 := (mem_filter.1 hk).2
  have e : scale (n := 5) c (fun i => if i = 0 then (1000000 : ℤ) else 0) (finProdFinEquiv (0, k)) = c k * 1000000 := by
    have h1 : (finProdFinEquiv ((0 : Fin 5), k)).divNat = 0 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (0, k))
    have h2 : (finProdFinEquiv ((0 : Fin 5), k)).modNat = k := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (0, k))
    simp only [scale, ringMul, h1, h2, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero, mul_zero, add_zero]
    rw [sum_eq_single 0 (fun b _ hb => by rw [if_neg fun x : b.val = 0 => hb (Fin.ext x), mul_zero]) (by simp)]
    simp
  have big : (10 : ℤ) ^ 12 ≤ energy c (fun i => if i = 0 then 1000000 else 0, 0) := by
    have h1 := single_le_sum (f := fun i => scale (n := 5) c (fun i => if i = 0 then (1000000 : ℤ) else 0) i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ (finProdFinEquiv (0, k)))
    have h2 : 0 ≤ ∑ i, scale (n := 6) c (0 : Vec 6 ℤ) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h3 : 1 ≤ c k ^ 2 := by have := sq_pos_of_ne_zero hk; omega
    simp only [e] at h1
    have h4 : (10 : ℤ) ^ 12 ≤ (c k * 1000000) ^ 2 := by rw [mul_pow]; linarith
    exact (h4.trans h1).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two h2))
  rw [Shape.xe_cast]
  have := (Rat.cast_lt (K := ℝ)).2 small; push_cast at this
  exact this.trans_le (by exact_mod_cast big)
end Rime.Estimates.Figs

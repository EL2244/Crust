import Rime.Mldsa87.Proof.BoxWitSpec
import Rime.Mldsa87.Proof.Lemmas.Coins
import Rime.Mldsa87.Proof.Lemmas.OpenerB
import Rime.Mldsa87.Proof.Lemmas.Rare
open Common Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Box.Wit
open Classical Finset Function Shared.Games
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.OneRound.Lat (late)
open Rime.Lemmas.OneRound.Tok (unif)

theorem tv_left {α β γ : Type} (L : PMF α) (Q : PMF β) (f : β → α ⊕ γ) (g : α ⊕ γ → α) (hg : ∀ a, g (.inl a) = a) :
    Rime.tv L (Q.map (g ∘ f)) ≤ Rime.tv (L.map .inl) (Q.map f) := by
  have h := Rime.tv_map (L.map Sum.inl) (Q.map f) g
  rwa [PMF.map_comp, PMF.map_comp, show g ∘ Sum.inl = id from funext hg, PMF.map_id] at h
theorem tv_right {α β γ : Type} (L : PMF γ) (Q : PMF β) (f : β → α ⊕ γ) (g : α ⊕ γ → γ) (hg : ∀ a, g (.inr a) = a) :
    Rime.tv L (Q.map (g ∘ f)) ≤ Rime.tv (L.map .inr) (Q.map f) := by
  have h := Rime.tv_map (L.map Sum.inr) (Q.map f) g
  rwa [PMF.map_comp, PMF.map_comp, show g ∘ Sum.inr = id from funext hg, PMF.map_id] at h

theorem openers : Openers := by
  intro ρ gad φ δ hF hφ0 hφ1 hδ
  have hV : 0 < ρ.V := by have := hF.2.1.1; omega
  have ht : 1 ≤ ρ.t := hF.1.1
  let ι := (Mat × Mldsa87.Bound 13) ⊕ (Mat × Fin (ρ.t + 1) × Residues ρ × Vec 8 Fq × Mldsa87.Bound 13)
  let β := (Digits ρ × Option (Pair × Pair)) ⊕ (Digits ρ × Option Pair)
  let P₁ := prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2)
  let p : ι → PMF β := fun
    | .inl (A, d) => (late P₁ (fun r u => encode 13 (image A (r.1 + r.2) - mix u (gad A))) φ d).map .inl
    | .inr (A, h, r, o, d) => (late (Constants.gaussAt √(h * (32 * ρ.V + ρ.vx1)) √(h * (ρ.V + ρ.vx2)) (part ρ r))
        (cellOf gad A o) φ d).map .inr
  obtain ⟨n, f, hf⟩ := Lat.coins ι β p (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  let left : β → Digits ρ × Option (Pair × Pair) := Sum.elim id fun _ => default
  let right : β → Digits ρ × Option Pair := Sum.elim (fun _ => default) id
  let hi : ℕ → Fin (ρ.t + 1) := fun h => ⟨min h ρ.t, by omega⟩
  let O : Opener ρ (Fin (n + 1)) := ⟨gad, fun _ => True, φ, fun A d k => left (f (.inl (A, d)) k),
    fun A h c e o d k => let w := whole ρ c e
      let x := right (f (.inr (A, hi h, residues ρ (D_pos ρ) c e, o - image A w, d)) k)
      (x.1, x.2.map (Equiv.addRight w))⟩
  refine ⟨n, O, rfl, rfl, fun _ => trivial, ?_, ?_, ?_⟩
  · simp [Opener.lost, O, Hop.indB]
  · refine ENNReal.toReal_le_of_le_ofReal hδ.le (iSup_le fun A => iSup_le fun d => iSup_le fun _ => ?_)
    exact (tv_left _ _ (f (.inl (A, d))) left fun _ => rfl).trans (hf (.inl (A, d)))
  · refine ENNReal.toReal_le_of_le_ofReal hδ.le (iSup_le fun A => iSup_le fun d => iSup_le fun h => iSup_le fun c =>
      iSup_le fun e => iSup_le fun o => iSup_le fun hc => ?_)
    obtain ⟨-, -, h1, h2, -⟩ := hc
    have hh : ((hi h : ℕ) : ℝ) = h := by simp [hi, Nat.min_eq_left h2]
    set w := whole ρ c e
    have hl := late_sum gad A h c e o hφ0 hφ1.le d hV h1
    have hO : (PMF.uniformOfFintype (Fin (n + 1))).map (O.sum A h c e o d) =
        ((PMF.uniformOfFintype (Fin (n + 1))).map (right ∘ f (.inr (A, hi h, residues ρ (D_pos ρ) c e, o - image A w, d)))).map
          (Prod.map id (Option.map (Equiv.addRight w))) := by
      rw [PMF.map_comp]; rfl
    have hcell : O.cell A o = cellOf gad A o := rfl
    rw [hcell, hl, hO]
    refine (Rime.tv_map _ _ _).trans ((tv_right _ _ _ right fun _ => rfl).trans ?_)
    have := hf (.inr (A, hi h, residues ρ (D_pos ρ) c e, o - image A w, d))
    simp only [p, hh] at this
    exact this

theorem room : Room := by
  intro ρ hS
  obtain ⟨-, -, -, hK, -, -, -, -, -, he, -⟩ := hS
  have hK' : (1 : ℝ) ≤ ρ.K := by exact_mod_cast hK
  set x : ℝ := 1 / 2 ^ ρ.eb with hx
  have hb : 0 < x := by positivity
  have h2 : (2 : ℝ) ≤ 2 ^ ρ.eb := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ρ.eb := pow_le_pow_right₀ (by norm_num) he
  have hb1 : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  set a : ℝ := x / (2 * ρ.K) with ha
  have a0 : 0 < a := by positivity
  have aK : ρ.K * a = x / 2 := by rw [ha]; field_simp
  have a1 : a ≤ x / 2 := by
    calc a = 1 * a := (one_mul a).symm
      _ ≤ ρ.K * a := mul_le_mul_of_nonneg_right hK' a0.le
      _ = x / 2 := aK
  refine ⟨a, a0, fun Cn O hO => ⟨by rw [hO]; exact a0.le, by rw [hO]; linarith, ?_⟩⟩
  have bern := one_add_mul_le_pow (a := -a) (by linarith) ρ.K
  rw [mul_neg, aK, ← sub_eq_add_neg, ← sub_eq_add_neg] at bern
  have pos : 0 < (1 - a) ^ ρ.K := lt_of_lt_of_le (by linarith) bern
  rw [Opener.share, hO, sub_pos, div_lt_one pos]
  linarith

theorem tv_one {α β : Type} (p : PMF (α × Option β)) (q : PMF (α × Option β)) (hp : ∀ a, p (a, none) = 0)
    (hq : ∀ x ∈ q.support, x.2 = none) : Rime.tv p q = 1 := by
  refine le_antisymm (Rime.tv_le_one p q) ?_
  rw [Rime.tv_eq_iSup]
  refine le_iSup_of_le {x | x.2.isSome} ?_
  have h1 : p.toOuterMeasure {x | x.2.isSome} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    rintro ⟨a, o⟩ hx
    cases o with
    | none => exact absurd (hp a) ((PMF.mem_support_iff _ _).1 hx)
    | some b => rfl
  have h0 : q.toOuterMeasure {x | x.2.isSome} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    exact Set.disjoint_left.2 fun x hx h => by simp [hq x hx] at h
  rw [h1, h0, tsub_zero]
theorem needed : Needed := by
  intro ρ O hF h0 hs h1 h2 ⟨c, hc⟩
  have hV : (7000000 : ℝ) ≤ ρ.V := by have := hF.2.1.1; exact_mod_cast (by omega : 7000000 ≤ ρ.V)
  have ht : 1 ≤ ρ.t := hF.1.1
  obtain ⟨A, hA⟩ : ∃ A, Lat.Good ρ.V A := by
    by_contra hn
    push Not at hn
    have r := Lat.rare_from hV
    have e : Ex (Tok.unif Mat) (fun A => Lemmas.Binding.ind (¬ Lat.Good ρ.V A)) = 1 := by
      rw [show (fun A => Lemmas.Binding.ind (¬ Lat.Good ρ.V A)) = fun _ => 1 from
        funext fun A => Lemmas.Binding.ind_true (hn A)]
      exact Ex_const _ _
    rw [e] at r
    have : (2⁻¹ : ℝ≥0∞) ^ 3799 < 1 := pow_lt_one₀ (by simp) (by norm_num [ENNReal.inv_lt_one]) (by norm_num)
    exact absurd r (not_le.2 this)
  have never : ∀ {Ω : Type} [Inhabited Ω] (P : PMF Ω) (cell : Ω → Digits ρ → Mldsa87.Bound 13) d u,
      late P cell 0 d (u, none) = 0 := fun P cell d u => by
    rw [Lat.late_apply, Lat.fails_none le_rfl zero_le_one, ENNReal.ofReal_zero, mul_zero]
  have onlyNone : ∀ {γ : Type} (Q : PMF Unit) (f : Unit → Digits ρ × Option γ), (∀ k, (f k).2 = none) →
      ∀ x ∈ (Q.map f).support, x.2 = none := fun Q f hf x hx => by
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx; exact hf k
  constructor
  · have hle : (⨆ (A) (d) (_ : Lat.Good ρ.V A ∧ O.serves d), Rime.tv
        (late (prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2))
          (fun r u => encode 13 (image A (r.1 + r.2) - mix u (O.gad A))) O.φ d) ((Common.unif Unit).map (O.one A d))) = 1 :=
      le_antisymm (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => Rime.tv_le_one _ _)
        (le_iSup_of_le A (le_iSup_of_le default (le_iSup_of_le ⟨hA, hs _⟩ (by
          rw [h0]; exact (tv_one _ _ (never _ _ _) (onlyNone _ _ (h1 A default))).ge))))
    unfold Opener.far
    rw [hle, ENNReal.toReal_one]
  · have hle : (⨆ (A) (d) (h) (c) (e) (o) (_ : Lat.Good ρ.V A ∧ O.serves d ∧ 1 ≤ h ∧ h ≤ ρ.t ∧ admissible ρ.filt c),
        Rime.tv (late (sumLaw ρ h c e) (O.cell A o) O.φ d) ((Common.unif Unit).map (O.sum A h c e o d))) = 1 :=
      le_antisymm (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
          iSup_le fun _ => Rime.tv_le_one _ _)
        (le_iSup_of_le A (le_iSup_of_le default (le_iSup_of_le 1 (le_iSup_of_le c (le_iSup_of_le 0 (le_iSup_of_le 0
          (le_iSup_of_le ⟨hA, hs _, le_rfl, ht, hc⟩ (by
            rw [h0]; exact (tv_one _ _ (never _ _ _) (onlyNone _ _ (h2 A 1 c 0 0 default))).ge))))))))
    unfold Opener.farSum
    rw [hle, ENNReal.toReal_one]
end Rime.Mldsa87.Box.Wit

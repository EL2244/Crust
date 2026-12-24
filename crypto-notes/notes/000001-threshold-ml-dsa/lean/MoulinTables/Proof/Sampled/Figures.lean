import MoulinTables.Statement.Sampled
import MoulinCores.Proof.Joined.Games
import Common.Ladder.Proof.LowPart

/-! # Small steps that the three joined bounds share -/
noncomputable section
namespace MoulinTables.Sampled
open Common Common.KeyOnly Function Classical
open MoulinCores (bits)
open MoulinCores.Joined (Below)
open Finset hiding image
open scoped ENNReal
variable {Q Q' α σ : Type} {Y : Q → Type} {Y' : Q' → Type}

theorem short {key : Key} (hk : key ∈ (ideal Stock.key).support) : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
  simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨a, -, s, hs, rfl⟩ := hk
  exact Stock.key_short hs
/-- The masked values against the feigned ones. -/
theorem below_shown (hr : KeyRatio) {k : ℝ≥0∞} {f f' : Key → KeyShown → Prog Q Y α} (h : ∀ key w, Below k (f key w) (f' key w)) :
    Below (.ofReal 1.0018 * k) (sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= f key)
      (sample (ideal Stock.key) >>= fun key => sample feigned >>= f' key) :=
  .right _ fun key hk => ((Below.sample (hr _ (short hk).1 (short hk).2)).left _).trans (.right _ fun w _ => h key w)
theorem serve_feigning (A : KeyShown → Prog Q Y α) (g : (x : Q) → σ → Prog Q' Y' (Y x × σ)) (s : σ) :
    (feigning A).serve g s = sample feigned >>= fun w => (A w).serve g s := by
  simp only [feigning, serve_seq, serve_sample, bind_map_left]
theorem via_feigning (A : KeyShown → Prog Q Y α) (g : (x : Q) → Prog Q' Y' (Y x)) : (feigning A).via g = feigning fun w => (A w).via g := by
  simp only [feigning, via_bind, via_sample]
theorem calls_feigning {A : KeyShown → Prog Q Y α} {o : Q → Bool} {n : ℕ} (h : ∀ w, Law.Calls o (A w) n) : Law.Calls o (feigning A) n :=
  fun w _ => h w
theorem chains_le {Q N : ℕ} (hQ : Q ≤ 2 ^ 65) : Real.exp (bits 88.4) ^ (Q * N) ≤ Real.exp (N * bits 23.4) := by
  have q : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have e : bits 23.4 = 2 ^ 65 * bits 88.4 := by
    rw [bits, bits, show (2 : ℝ) ^ 65 = 2 ^ (65 : ℝ) by norm_num, ← Real.rpow_add two_pos]; norm_num
  have b : 0 < bits 88.4 := Real.rpow_pos_of_pos two_pos _
  rw [← Real.exp_nat_mul, e]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have t : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q t) b.le]
theorem factor_eq {F : ℝ} (hF : 0 ≤ F) (n : ℕ) : ENNReal.ofReal 1.0018 * ENNReal.ofReal F ^ n = .ofReal (1.0018 * F ^ n) := by
  rw [← ENNReal.ofReal_pow hF, ← ENNReal.ofReal_mul (by norm_num)]
theorem join_le {x y b : ℝ} {Q N : ℕ} (hQ : Q ≤ 2 ^ 65) (h₁ : x ≤ 1.0018 * Real.exp (bits 88.4) ^ (Q * N) * y) (y0 : 0 ≤ y) (h₂ : y ≤ b) :
    x ≤ factors N * b :=
  h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (chains_le hQ) (by norm_num)) h₂ y0 (by unfold factors; positivity))
theorem three_le {s V : ℝ} {h : ℕ} (s0 : 0 ≤ s) (hh : h ≤ 256) (hV : 1200 ^ 2 ≤ V) (e : V ≤ h * s ^ 2) : 3 ≤ s := by
  have a : (h : ℝ) ≤ 256 := by exact_mod_cast hh
  by_contra lt
  have : s ^ 2 ≤ 9 := by nlinarith [not_le.1 lt]
  nlinarith [Nat.cast_nonneg (α := ℝ) h]
theorem smooth_pos (r : Row) : 0 ≤ r.smooth₁ ∧ 0 ≤ r.smooth₂ := by cases r <;> exact ⟨by unfold Row.smooth₁; positivity, by unfold Row.smooth₂; positivity⟩
theorem panel_le {p : Profile} {n t : ℕ} {S : Finset p.Party} (e : #S = t) (hN : p.N ≤ 256) : t - n ≤ 256 := by
  have : #S ≤ p.N := (card_le_univ S).trans (Fintype.card_fin _).le
  omega
theorem devs_ge {p : Profile} (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 :=
  have s := smooth_pos .three
  ⟨three_le ok.widths.1 (panel_le ((ok.panels 0).1 0) ok.sizes.1) (by linarith [s.1]) ok.widths.2.2.1,
    three_le ok.widths.2.1 (panel_le ((ok.panels 0).2 0) ok.sizes.1) (by linarith [s.2]) ok.widths.2.2.2⟩
theorem devs_ge_two {p : Two.Profile} (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 :=
  have s := smooth_pos p.row
  ⟨three_le ok.widths.1 (panel_le ((ok.panels 0).1 0) ok.sizes.1) (by linarith [s.1]) ok.widths.2.2.1,
    three_le ok.widths.2.1 (panel_le ((ok.panels 0).2 0) ok.sizes.1) (by linarith [s.2]) ok.widths.2.2.2⟩
theorem Under.one_le {n σ ν μ F} (h : Under n σ ν μ F) : 1 ≤ ENNReal.ofReal F := (h (fun _ => none, fun _ => none)).one_le
/-- All parties at once. -/
theorem Under.all {n σ ν μ F} (h : Under n σ ν μ F) {N : ℕ} (C : Finset (Fin N)) (a : Fin N → Shares) :
    RatioLe (.ofReal F ^ N) (each N fun j => if j ∈ C then pure 0 else ν (a j))
      ((each N fun _ => μ).bind fun δ => each N fun j => if j ∈ C then pure 0 else exactNoise n σ (a j) (δ j)) := by
  rw [← Ladder.each_bind (fun _ => μ) fun j δ => if j ∈ C then pure 0 else exactNoise n σ (a j) δ]
  refine ratioLe_each_pow _ fun j => ?_
  split_ifs
  · exact .of_eq (PMF.bind_const _ _).symm (Under.one_le h)
  · exact h _

end MoulinTables.Sampled

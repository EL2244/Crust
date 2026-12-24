import Moulin.Proof.Chain.GateMain
open Common Moulin.Proof.Nonce
noncomputable section
namespace Moulin.Proof.Cells
open Classical Shared.Games Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Test
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (chance)
open Moulin.Proof.Window Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
structure Fam (r : Row) (cell : Fp → ℕ → Prop) : Prop where
  sub : ∀ l j, cell l j → j < 120 → Admitted r l j
  ne : ∀ l, ∃ j < 120, cell l j

def parC {r : Row} (c : Chal) (s : Pair) (cell : Fp → ℕ → Prop) (hF : Fam r cell) : Par ty :=
  { par r c s with
    cell := cell
    cell_ok := fun l j hc x h1 h2 => cell_ok r l j (hF.sub l j hc (by
      have : x < 16476570255361 := lt_of_lt_of_le h2 (min_le_right _ _)
      change 2 ^ 37 * j ≤ x at h1; omega)) x h1 h2 }

def rateC (cell : Fp → ℕ → Prop) (gv : Fp) : ℝ := Cid constants *
  ∑ y : Fp with cell gv ((gv - y).val / 2 ^ 37), Real.exp (-(y.val : ℝ) / constants.nat)

def actsC (r : Row) (cell : Fp → ℕ → Prop) (s : Pair) (Smax : ℝ) : Acts layout (Fp × Chal) where
  v j a := place j (shift r s a.2)
  supp j a i hi := if_neg fun h => hi (by simpa [layout] using h)
  g _ a := rateC cell a.1
  p j a x := if ¬ Picked a.2 then rateC cell a.1
    else if ∀ i, ((⌊x i / constants.sc⌋ : ℤ) : ℝ) = x i / constants.sc then (chance (unif Coin) fun u =>
      cell a.1 ((a.1 - (logRatio r (slice (fun i => ⌊x i / constants.sc⌋) j) s a.2 + u.gn)).val / 2 ^ 37)).toReal
    else min (rateC cell a.1 * Real.exp (Sst (rho ^ 2) (place j (shift r s a.2)) x))
      (rateC cell a.1 * Real.exp Smax)

variable {r : Row} {cell : Fp → ℕ → Prop} (hF : Fam r cell) (c : Chal) (s : Pair)

lemma parC_place : (parC c s cell hF).place = (par r c s).place := rfl
lemma parC_vX : (parC c s cell hF).vX = (par r c s).vX := rfl
lemma parC_Y : (parC c s cell hF).Y = (par r c s).Y := rfl
lemma parC_sl (j : Fin 4) (x : Fin 11264 → ℤ) : (parC c s cell hF).sl j x = (par r c s).sl j x := rfl
lemma parC_adm : (parC c s cell hF).adm = (par r c s).adm := rfl

theorem rowC (b : ℝ) : NumA.Row (parC c s cell hF) (cst b) r.wlo r.whi b where
  dig := rfl
  top := rfl
  Dc := rfl
  Pm := rfl
  α := rfl
  gb := rfl
  cb := rfl
  Cp := rfl
  Thf := rfl
  ThMf := rfl
  bf := rfl
  Smax := rfl
  cap := rfl
  ρ0 := rfl

theorem gate_coinC (l : Fp) (Y : ℤ) :
    (parC c s cell hF).gate l Y = (chance (unif Coin) fun u => cell l ((l - (Y + u.gn)).val / 2 ^ 37)).toReal := by
  rw [Par.gate, y0law_coin _ rfl rfl, PMF.toOuterMeasure_map_apply, chance]
  refine congrArg (fun E => ((unif Coin).toOuterMeasure E).toReal) (Set.ext fun u => ?_)
  change cell l ((l - ((Y + (u.gn : ℤ) : ℤ) : Fp)).val / 2 ^ 37) ↔ cell l ((l - (Y + u.gn)).val / 2 ^ 37)
  rw [Int.cast_add, Int.cast_natCast]

theorem hne (l : Fp) : ∃ lam, (parC c s cell hF).Dc * lam < ty.Pm ∧ (parC c s cell hF).cell l lam := by
  obtain ⟨j, hj, hc⟩ := hF.ne l
  exact ⟨j, by change 2 ^ 37 * j < 16476570255361; omega, hc⟩
theorem gate_cells {b : ℝ} (G : ∀ c, GateNum (parC c s cell hF) (cst b)) (hB : ∀ c, KeyB (par r c s) (cst b))
    (hcb : ∀ c, gsup (parC c s cell hF) (cst b) * Real.exp (cst b).Smax ≤ 989 / 1000) :
    Gate rho (b / (1 - 1 / 16476570255361)) (9 * b) (84 / 5 * b) (369 / 500) (989 / 1000)
      (9 / 2 ^ 45) (actsC r cell s (9 * b)) := by
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by change ((16476570255361 : ℕ) : ℝ) = _; norm_num
  refine gate_of_family _ (fun a => (parC a.2 s cell hF).acts (cst b) (.inl 0) (cs a.2 s)) (fun a => (a.1, ()))
    (fun a => ?_) (fun j a => ?_) (fun j a => ?_) fun j a => ?_
  · have hB' : KeyB (parC a.2 s cell hF) (cst b) := hB a.2
    have hG := lemG (G a.2) hB' (.inl 0) (shifted a.2 s) ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
    rw [rho_eq, hP] at hG
    exact { hG with
      c_le := fun _ y => (mul_le_mul_of_nonneg_right (gl_le_gsup (G a.2) y.1) (Real.exp_pos _).le).trans (hcb a.2) }
  · simp only [actsC, Par.acts, parC_place, parC_vX]
    rw [shift_eq]
  · rfl
  · funext x
    simp only [actsC, Par.acts, parC_place, parC_vX, parC_Y, parC_sl, parC_adm]
    rw [shift_eq, rho_eq, Y_eq, gate_coinC]
    rfl
end Moulin.Proof.Cells

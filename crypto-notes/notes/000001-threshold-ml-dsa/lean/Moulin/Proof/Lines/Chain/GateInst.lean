import Moulin.Proof.Lines.Chain.GateTilt
import Moulin.Proof.Lines.Chain.Plan
import Moulin.Proof.Window.GateCells
import Moulin.Proof.Window.GateNumR
open Common Moulin.Proof.Nonce
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal times conj)
open Moulin.Proof.Window

omit [Kit] in
instance : NeZero P := ⟨by decide⟩

theorem val_sub_cast {n : ℕ} [NeZero n] (y : ZMod n) {d : ℕ} (hd : d < n) :
    (y - d).val = if d ≤ y.val then y.val - d else y.val + n - d := by
  have hv : (d : ZMod n).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  split_ifs with h
  · rw [ZMod.val_sub (by rwa [hv]), hv]
  · have e : y - d = ((y.val + n - d : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem cell_ok (r : Row) (l : Fp) (j : ℕ) (h : Admitted r l j) (x : ℕ) (h1 : 2 ^ 37 * j ≤ x)
    (h2 : x < min (2 ^ 37 * (j + 1)) P) : r.wlo ≤ (l - (x : Fp)).val ∧ (l - (x : Fp)).val < r.whi := by
  obtain ⟨a, b, c⟩ := h
  rw [mul_add, mul_one] at h2
  generalize 2 ^ 37 * j = lo at *
  have hP : (2 : ℕ) ^ 37 < P := by decide
  have step (z : ℕ) (hz : lo ≤ z) : l - (z : Fp) = l - (lo : Fp) - ((z - lo : ℕ) : Fp) := by
    rw [Nat.cast_sub hz]; ring
  rw [step _ (by omega), val_sub_cast _ (by omega)] at a b
  rw [step x h1, val_sub_cast _ (by omega)]
  generalize (l - (lo : Fp)).val = y at *
  split_ifs at a b ⊢ <;> omega

theorem cell_ne (r : Row) (h1 : r.wlo + 2 * 2 ^ 37 < r.whi) (h2 : r.whi + 2 ^ 37 ≤ P) (l : Fp) :
    ∃ j, 2 ^ 37 * j < P ∧ Admitted r l j := by
  obtain ⟨j, hj, ok⟩ := Cells.ne_All (Pm := P) (Dc := 2 ^ 37) (Th := r.wlo) (ThM := r.whi) (by norm_num) (by omega) h1 l
  refine ⟨j, hj, ?_⟩
  unfold Cells.cellAll Cells.okC at ok
  rw [mul_add, mul_one] at ok
  unfold Admitted
  generalize 2 ^ 37 * j = lo at *
  have a := ok lo le_rfl (by omega)
  have b := ok (min (lo + 2 ^ 37) P - 1) (by omega) (by omega)
  refine ⟨b.1, ?_, a.2⟩
  have step : l - ((min (lo + 2 ^ 37) P - 1 : ℕ) : Fp) = l - (lo : Fp) - ((min (lo + 2 ^ 37) P - 1 - lo : ℕ) : Fp) := by
    rw [Nat.cast_sub (m := lo) (by omega)]; ring
  rw [step, val_sub_cast _ (by omega)] at b ⊢
  generalize (l - (lo : Fp)).val = y at *
  split_ifs at b ⊢ <;> omega

abbrev ty : Ty where
  κ := Fin (5 * 256) ⊕ Fin (6 * 256)
  F := ℚ
  V := Unit
  G := Unit
  Pa := Fin 1
  Wh := Unit
  Cm := Unit
  CT := Unit
  W1 := Unit
  Msg := Unit
  Ch := Unit
  Sig := Unit
  Kc := Unit
  Salt := Unit
  K2 := 1
  ι := Fin (5 * 256) ⊕ Fin (6 * 256)
  J := Unit
  Bk := Unit
  Ω := Om
  Pv := Unit
  Inf := Unit
  Pm := P
  NR := 1

def shifted (c : Chal) (s : Pair) : Key ty := ⟨(), cs c s, fun _ _ => (), True⟩

def digits : Fin 11 → ℕ := fun i => th (i.castLE (by decide))

def par (r : Row) (c : Chal) (s : Pair) : Par ty where
  Abar := 0
  pr := 0
  Cz _ := 1
  cV _ := 0
  cG _ := 0
  pr_C _ _ := rfl
  Abar_C _ _ := rfl
  SIB _ := ()
  Trunc _ := ()
  Lift _ := ()
  TL _ := rfl
  LT _ := rfl
  List _ _ _ _ := ()
  Pick _ _ _ _ := none
  adm _ := Chain.Picked c
  Pick_adm _ _ _ _ _ h := nomatch h
  allowed S := 0 ∈ S
  C := ∅
  des _ := 0
  des_mem _ h := ⟨h, by simp⟩
  tL := PMF.uniformOfFintype _
  tv := tv
  U := 1
  I _ := id
  I_inj _ := Function.injective_id
  I_disj j j' _ _ hj _ := hj (Subsingleton.elim j j')
  kk _ := 1
  kap := kappa r
  qq := q
  dith _ := PMF.pure 0
  cdig := digits
  ctop := (th 11, th 12)
  Dc := 2 ^ 37
  Th := r.wlo
  ThM := r.whi
  cell l j := Admitted r l j
  cell_ok := cell_ok r
  nq := 1
  normOK _ _ := True
  w1Of _ _ := ()
  ctOf _ := ()
  Kg := PMF.pure (shifted c s)
  pub _ := ((), ())

def cst (b cb r0 : ℝ) : Cst := ⟨Kit.src.variance, Kit.src.split, Cid Chain.constants, b, 9 * b, 84 / 5 * b, 369 / 500, cb,
  r0, 0, Kit.var_pos, Kit.split_pos⟩

theorem cp_eq (b cb r0 : ℝ) : (cst b cb r0).Cp = Cid (cst b cb r0) := rfl

theorem row (hth : digits = NumA.cv ∧ (th 11, th 12) = ((14379542418763 : ℕ), (2514429550063 : ℕ)))
    (hv : Kit.src.variance = 472433829120) (r : Row) (c : Chal) (s : Pair) (b : ℝ) :
    NumA.Row (par r c s) (cst b (99 / 100) (9 / 2 ^ 45)) r.wlo r.whi b where
  dig := hth.1
  top := hth.2
  Dc := rfl
  Pm := rfl
  α := hv
  gb := rfl
  cb := rfl
  Cp := rfl
  Thf := rfl
  ThMf := rfl
  bf := rfl
  Smax := rfl
  cap := rfl
  ρ0 := rfl

theorem rho_eq (b cb r0 : ℝ) : (cst b cb r0).ρ = √(Kit.src.split / (1 + Kit.src.split)) := rfl

variable (r : Row) (c : Chal) (s : Pair)

theorem cs_eq (x : ty.Z) : (par r c s).cs () x = x := Matrix.one_mulVec x

theorem place_eq (v : ty.κ → ℝ) : (par r c s).place () v = v := by
  funext g
  change ∑ k : Fin (5 * 256) ⊕ Fin (6 * 256), (if k = g then v k else 0) = v g
  rw [Finset.sum_ite_eq' Finset.univ g v, if_pos (Finset.mem_univ _)]

theorem sl_eq {A : Type} (x : ty.ι → A) : (par r c s).sl () x = x := rfl

theorem Y_eq (x : Pair) : (par r c s).Y (cs c s) () (flat x) = logRatio r x s c := by
  rw [tilt_eq, Par.Y, cs_eq]
  rfl

end Moulin.Proof.Lines.Test

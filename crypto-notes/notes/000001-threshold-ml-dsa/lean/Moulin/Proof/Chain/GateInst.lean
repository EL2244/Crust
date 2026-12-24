import Moulin.Proof.Chain.GateTilt
import Moulin.Proof.Chain.Plan
import Moulin.Proof.Window.GateCells
import Moulin.Proof.Window.GateNumR
open Common Moulin.Proof.Nonce
noncomputable section
namespace Moulin.Proof.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal times conj)
open Moulin.Proof.Window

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
  ι := Fin 11264
  J := Fin 4
  Bk := Unit
  Ω := Om
  Pv := Unit
  Inf := Unit
  Pm := P
  NR := 1

def spot (j : Fin 4) : Fin (5 * 256) ⊕ Fin (6 * 256) → Fin 11264 :=
  Sum.elim (fun k => ⟨2816 * j + k, by omega⟩) fun k => ⟨2816 * j + 1280 + k, by omega⟩

def shifted (c : Chal) (s : Pair) : Key ty := ⟨(), cs c s, fun _ _ => (), True⟩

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
  U := Hd
  I := spot
  I_inj j := by
    rintro (a | a) (b | b) h <;> simp only [spot, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  I_disj j j' a b hj h := by
    have hj' : j.val ≠ j'.val := fun e => hj (Fin.ext e)
    rcases a with a | a <;> rcases b with b | b <;> simp only [spot, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;> omega
  kk _ := 1
  kap := kappa r
  qq := q
  dith _ := PMF.pure 0
  cdig := NumA.cv
  ctop := (14379542418763, 2514429550063)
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

def cst (b : ℝ) : Cst := ⟨472433829120, 160, Cid Chain.constants, b, 9 * b, 84 / 5 * b, 369 / 500, 99 / 100, 9 / 2 ^ 45, 0,
  by norm_num, by norm_num⟩

theorem row (r : Row) (c : Chal) (s : Pair) (b : ℝ) : NumA.Row (par r c s) (cst b) r.wlo r.whi b where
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

theorem rho_eq (b : ℝ) : (cst b).ρ = rho := by
  show √(160 / (1 + 160)) = √(160 / 161); norm_num

variable (r : Row) (c : Chal) (s : Pair)

theorem cs_eq (x : ty.Z) : (par r c s).cs () x = x := Matrix.one_mulVec x

theorem place_eq (j : Fin 4) (v : Fin (5 * 256) ⊕ Fin (6 * 256) → ℝ) :
    (par r c s).place j v = Chain.place j (fun k => v (.inl k), fun k => v (.inr k)) := by
  funext g
  have hg := g.isLt
  have hj := j.isLt
  change ∑ k : Fin (5 * 256) ⊕ Fin (6 * 256), (if spot j k = g then v k else 0) = _
  unfold Chain.place
  split_ifs with h1 h2
  · rw [sum_eq_single (.inl ⟨g.val % 2816, h2⟩) (fun k _ hk => if_neg fun e => hk ?_) (by simp), if_pos (Fin.ext ?_)]
    · change 2816 * j.val + g.val % 2816 = g.val
      omega
    · exact (par r c s).I_inj j (e.trans (Fin.ext (by change g.val = 2816 * j.val + g.val % 2816; omega)))
  · rw [sum_eq_single (.inr ⟨g.val % 2816 - 1280, by omega⟩) (fun k _ hk => if_neg fun e => hk ?_) (by simp),
      if_pos (Fin.ext ?_)]
    · change 2816 * j.val + 1280 + (g.val % 2816 - 1280) = g.val
      omega
    · exact (par r c s).I_inj j (e.trans (Fin.ext (by change g.val = 2816 * j.val + 1280 + (g.val % 2816 - 1280); omega)))
  · refine sum_eq_zero fun k _ => if_neg fun e => h1 ?_
    rcases k with k | k
    · have e' : 2816 * j.val + k.val = g.val := congrArg Fin.val e
      omega
    · have e' : 2816 * j.val + 1280 + k.val = g.val := congrArg Fin.val e
      omega

theorem shift_eq (b : ℝ) (j : Fin 4) :
    (par r c s).place j (fun k => (cst b).sc * ((par r c s).vX (cs c s) () k : ℝ) / (1 - 1 / (ty.Pm : ℝ))) =
      Chain.place j (Chain.shift r s c) := by
  rw [place_eq]
  congr 1
  unfold Chain.shift Par.vX
  rw [cs_eq]
  by_cases h : Chain.Picked c
  · have h' : (par r c s).adm () := h
    simp only [if_pos h, if_pos h']
    rfl
  · have h' : ¬ (par r c s).adm () := h
    simp only [if_neg h, if_neg h', Int.cast_zero, mul_zero, zero_div]
    rfl

theorem Y_eq (j : Fin 4) (x : Fin 11264 → ℤ) : (par r c s).Y (cs c s) () ((par r c s).sl j x) = logRatio r (slice x j) s c := by
  have e : (par r c s).sl j x = flat (slice x j) := by funext k; rcases k with k | k <;> rfl
  rw [tilt_eq, Par.Y, cs_eq, e]
  rfl

end Moulin.Proof.Test

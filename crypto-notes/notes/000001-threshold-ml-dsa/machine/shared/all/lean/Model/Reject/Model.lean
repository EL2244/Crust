import Model.Reject.Pieces3
import Model.Reject.Pieces4
import Model.Sign.NonceTheta
import Model.Smooth.Kernel
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

scoped notation "𝐧" => (11264 : Nat)

noncomputable def r2 : ℝ := 91 / 92
noncomputable def bb : ℝ := 1 / 92
noncomputable def sv : ℝ := sqrt (472433829120 * 92 / 91)
noncomputable def UH (i j : Nat) : ℝ := ((Had.Hmix i j : Int) : ℝ) / sqrt 11264
noncomputable def xh (x : Nat → Int) : Nat → ℝ := fun i => ((x i : Int) : ℝ) / sv
noncomputable def xi (e : Int) : ℝ := (e : ℝ) * sqrt 11264 / sv
noncomputable def cf (d : Nat) : ℝ := enR (fun e => He r2 d (xi e))
noncomputable def ct (M d : Nat) : ℝ := if 1 ≤ d ∧ d ≤ M then cf d else 0

theorem sv_sq : sv * sv = 472433829120 * 92 / 91 := (sqrt_spec (by grind)).2
theorem sv_range : (691000 : ℝ) ≤ sv ∧ sv ≤ 692000 := by
  have h0 : 0 ≤ sv := (sqrt_spec (a := 472433829120 * 92 / 91) (by grind)).1
  have h := sv_sq
  exact ⟨RealForm.le_of_sq_le h0 (by rw [h]; grind), RealForm.le_of_sq_le (by grind) (by rw [h]; grind)⟩
theorem sv_pos : 0 < sv := by have := sv_range.1; grind

namespace ModelAux

theorem sn_sq : sqrt 11264 * sqrt 11264 = (11264 : ℝ) := (sqrt_spec (by grind)).2
theorem sn_ne : sqrt 11264 ≠ (0 : ℝ) := fun h => by have := sn_sq; rw [h] at this; grind
theorem sv_ne : sv ≠ 0 := by have := sv_pos; grind

theorem Hmix_cols (x y : Nat) (hx : x < 11264) (hy : y < 11264) :
    Had.isum (fun z => Had.Hmix z x * Had.Hmix z y) 11264 = if x = y then 11264 else 0 := by
  have hxa : x / 256 < 44 := by omega
  have hya : y / 256 < 44 := by omega
  have hxi : x % 256 < 256 := by omega
  have hyi : y % 256 < 256 := by omega
  rw [show 11264 = 256 * 44 from rfl, Had.isum_blocks]
  rw [Had.isum_congr (g := fun c => (Had.H44 c (x / 256) * Had.H44 c (y / 256)) *
      Had.isum (fun k => Had.H256 (x % 256) k * Had.H256 (y % 256) k) 256) _ (fun c _ => by
    rw [← Had.isum_mul_left]
    apply Had.isum_congr
    intro k hk
    have e1 : (256 * c + k) / 256 = c := by omega
    have e2 : (256 * c + k) % 256 = k := by omega
    simp only [Had.Hmix, e1, e2, Had.H256_symm k]
    grind)]
  rw [Had.isum_mul_right, (Had.H44_hadamard _ _ hxa hya).2.2, (Had.H256_hadamard _ _ hxi hyi).2.1]
  by_cases h : x = y
  · subst h; simp
  · have : x / 256 ≠ y / 256 ∨ x % 256 ≠ y % 256 := by omega
    rcases this with h' | h' <;> simp [h, h']

theorem UH_mul (i j i' j' : Nat) : UH i j * UH i' j' = ((Had.Hmix i j * Had.Hmix i' j' : Int) : ℝ) * (1 / 11264) := by
  have a := sn_sq
  have b := Field.mul_inv_cancel sn_ne
  rw [UH, UH, Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (sqrt 11264)⁻¹ = t at *
  generalize sqrt 11264 = s at *
  have : t * t = 1 / 11264 := by
    have : 11264 * (t * t) = (s * t) * (s * t) := by rw [← a]; grind
    rw [b] at this; grind
  grind

theorem tmul_mul {n : Nat} {A : Nat → Nat → ℝ} (hA : Orth n n A) (ξ : Nat → ℝ) {j : Nat} (hj : j < n) :
    tmul n A (fun i => sumTo n (fun l => A i l * ξ l)) j = ξ j := by
  unfold tmul
  rw [sumTo_congr (g := fun i => sumTo n (fun l => ξ l * (A i j * A i l))) (fun i _ => by
      rw [← sumTo_mul_left]; exact sumTo_congr (fun l _ => by grind)), sumTo_comm,
    sumTo_congr (g := fun l => ξ l * iv (j = l)) (fun l hl => by rw [sumTo_mul_left, hA j l hj hl]),
    sumTo_single n j _ hj (fun l _ h => by rw [iv_false (fun e => h e.symm)]; grind), iv_true rfl]
  grind

theorem norm_mul {n : Nat} {A : Nat → Nat → ℝ} (hA : Orth n n A) (ξ : Nat → ℝ) :
    sumTo n (fun i => sumTo n (fun l => A i l * ξ l) * sumTo n (fun l => A i l * ξ l)) = sumTo n (fun l => ξ l * ξ l) := by
  rw [sumTo_congr (g := fun i => sumTo n (fun j => ξ j * (A i j * sumTo n (fun l => A i l * ξ l)))) (fun i _ => by
      rw [← sumTo_mul_right]; exact sumTo_congr (fun l _ => by grind)), sumTo_comm]
  exact sumTo_congr (fun j hj => by rw [sumTo_mul_left]; exact congrArg (ξ j * ·) (tmul_mul hA ξ hj))

theorem xh_block (o e : Nat → Int) (i : Nat) :
    xh (xBlock o e) i = sumTo 𝐧 (fun l => ((o i : Int) : ℝ) * UH i l * xi (e l)) := by
  have b := Field.mul_inv_cancel sn_ne
  rw [xh, xBlock, xMixed, Ring.intCast_mul, intCast_sumTo, ← sumTo_mul_left, Field.div_eq_mul_inv, ← sumTo_mul_right]
  apply sumTo_congr; intro l _
  rw [UH, xi, Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (sqrt 11264)⁻¹ = t at *
  generalize sqrt 11264 = s at *
  generalize sv⁻¹ = u
  have : ∀ p : ℝ, p = p * (s * t) := fun p => by rw [b]; grind
  rw [this (((o i : Int) : ℝ) * (((Had.Hmix i l : Int) : ℝ) * ((e l : Int) : ℝ)) * u)]
  grind

end ModelAux
open ModelAux

theorem hada_UH : Hada 𝐧 UH := by
  refine ⟨by decide, fun j j' hj hj' => ?_, fun i j hi hj => ?_⟩
  · rw [sumTo_congr (fun i _ => UH_mul i j i j'), sumTo_mul_right, ← intCast_sumTo, ← isum_eq_sumTo, Hmix_cols j j' hj hj']
    by_cases h : j = j'
    · rw [if_pos h, iv_true h, Ring.intCast_ofNat]; grind
    · rw [if_neg h, iv_false h, Ring.intCast_zero]; grind
  · rw [UH_mul, Noise.cast_lit]
    rcases (Had.Hmix_hadamard i j hi hj).1 with e | e <;> rw [e] <;> simp only [Int.reduceMul, Int.reduceNeg, Ring.intCast_one] <;> grind
theorem cut_ct (M : Nat) : Cut (ct M) M :=
  ⟨by rw [ct, if_neg (by omega)], fun d hd => by rw [ct, if_neg (by omega)]⟩
theorem xi_sq (e : Int) : xi e * xi e = (e : ℝ) * (e : ℝ) * (91 * 4 / (92 * 167767695)) := by
  have a := sn_sq
  have b := Field.mul_inv_cancel sv_ne
  have c := sv_sq
  rw [xi, Field.div_eq_mul_inv]
  generalize sv⁻¹ = u at *
  generalize sv = w at *
  generalize sqrt 11264 = s at *
  have h : u * u = 91 / (472433829120 * 92) := by
    have : 472433829120 * 92 / 91 * (u * u) = (w * u) * (w * u) := by rw [← c]; grind
    rw [b] at this; grind
  have : (e : ℝ) * s * u * ((e : ℝ) * s * u) = (e : ℝ) * (e : ℝ) * ((s * s) * (u * u)) := by grind
  rw [this, a, h]; grind
theorem VV_block {o : Nat → Int} (ho : ∀ i, i < 𝐧 → IsSign (o i)) (e : Nat → Int) {j : Nat} (hj : j < 𝐧) :
    VV 𝐧 UH o (xh (xBlock o e)) j = xi (e j) := by
  rw [VV, show xh (xBlock o e) = _ from funext (xh_block o e)]
  exact tmul_mul (orth_sign hada_UH ho) (fun l => xi (e l)) hj
theorem norm_block {o : Nat → Int} (ho : ∀ i, i < 𝐧 → IsSign (o i)) (e : Nat → Int) :
    sumTo 𝐧 (fun i => xh (xBlock o e) i * xh (xBlock o e) i) = sumTo 𝐧 (fun j => xi (e j) * xi (e j)) := by
  rw [show xh (xBlock o e) = _ from funext (xh_block o e)]
  exact norm_mul (orth_sign hada_UH ho) (fun l => xi (e l))
theorem blockR_eq (F : (Nat → Int) → ℝ) :
    blockR F = vecE enR 0 𝐧 (fun e => sgnE 𝐧 (fun o => F (xBlock o e))) := by
  unfold blockR sgnE vecE; rfl
theorem enR_mono {F G : Int → ℝ} (h : ∀ e : Int, e.natAbs ≤ 33843 → F e ≤ G e) : enR F ≤ enR G := by
  unfold enR
  apply expPow_mono_supp IsBit bitR_mono; intro bs hl hb
  apply expPow_mono_supp IsSign sgnR_mono; intro sg hl' hs
  apply h
  have n := nb_range (b := (bs.getD · 0)) (fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hb _ (List.getElem_mem _))
  have := en_bound (sg := (sg.getD · 0)) (fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hs _ (List.getElem_mem _)) n.1 n.2
  omega
theorem blockR_mono {F G : (Nat → Int) → ℝ} (h : ∀ x, Bdd 𝐧 381207552 x → F x ≤ G x) : blockR F ≤ blockR G := by
  rw [blockR_eq, blockR_eq]
  apply vecE_mono_supp (fun e : Int => e.natAbs ≤ 33843) (fun _ _ => enR_mono); intro e he _
  apply vecE_mono_supp IsSign sgnR_mono; intro o ho ho'
  apply h
  refine ⟨fun i hi => by rw [xBlock, ho' i hi, Int.zero_mul], fun i => ?_⟩
  by_cases hi : i < 11264
  · have b := sumTo_abs_le (n := 11264) (f := fun l => Had.Hmix i l * e l) (b := 33843) (fun l hl => by
      have := he l hl
      rcases (Had.Hmix_hadamard i l hi hl).1 with e | e <;> rw [e] <;> omega)
    rw [xBlock, xMixed]
    rcases ho i hi with e | e <;> rw [e] <;> omega
  · rw [xBlock, ho' i (by omega), Int.zero_mul]; decide

namespace ModelAux
theorem dpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]; exact mul_pos' ha (Noise.inv_pos' hb)
theorem sdiv (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N0 : Nat, ∀ M : Nat, N0 ≤ M → C ≤ (M : ℝ) * ε := by
  obtain ⟨n, hn⟩ := Real.archimedean (C * ε⁻¹)
  refine ⟨n, fun M hM => ?_⟩
  have h1 : (n : ℝ) ≤ (M : ℝ) := Noise.cast_le hM
  have h2 := mul_le_right (Std.le_of_lt hε) (Std.le_trans hn h1)
  have h3 := Field.mul_inv_cancel (a := ε) (by grind)
  have : C * ε⁻¹ * ε = C * (ε * ε⁻¹) := by grind
  rw [this, h3] at h2; grind
theorem cast_si (N : Nat) : (((N : Int) + 1 : Int) : ℝ) = (N : ℝ) + 1 := by
  rw [Ring.intCast_add, Ring.intCast_one, Ring.intCast_natCast]
theorem den_pos (N : Nat) : 0 < sv * (91 * 16476570255360) * ((N : ℝ) + 1) := by
  have := Noise.cast_nonneg (K := ℝ) N
  exact mul_pos' (mul_pos' sv_pos (by grind)) (by grind)
theorem h_pos (N : Nat) : 0 < 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) := dpos (by grind) (den_pos N)
theorem h_mul (N : Nat) : 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) = 1 := by
  have := den_pos N
  rw [Field.div_eq_mul_inv, Semiring.one_mul, CommSemiring.mul_comm]
  exact Field.mul_inv_cancel (by grind)
theorem h_fine (ε : ℝ) (hε : 0 < ε) : Ev (fun N => 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) ≤ ε) := by
  obtain ⟨N0, h⟩ := sdiv 1 hε
  refine ⟨N0, fun N hN => ?_⟩
  have a := h N hN
  have b := h_mul N
  have c := h_pos N
  have d := sv_range.1
  have n0 := Noise.cast_nonneg (K := ℝ) N
  generalize 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) = u at *
  have e1 : (N : ℝ) ≤ sv * (91 * 16476570255360) * ((N : ℝ) + 1) := by
    have := mul_le_right (c := (N : ℝ) + 1) (a := 1) (b := sv * (91 * 16476570255360)) (by grind) (by grind)
    grind
  have e2 := mul_le_left (Std.le_of_lt c) e1
  have e3 := mul_le_left (Std.le_of_lt c) a
  have e4 := mul_le_right (Std.le_of_lt hε) (show u * (N : ℝ) ≤ 1 by grind)
  grind
theorem h_wide (R : ℝ) : Ev (fun N => R ≤ 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1))
    * ((91 * 16476570255360 * 1000000 * ((N + 1) * (N + 1)) : Nat) : ℝ)) := by
  obtain ⟨N0, h⟩ := Real.archimedean R
  refine ⟨N0, fun N hN => ?_⟩
  have a : (N0 : ℝ) ≤ (N : ℝ) := Noise.cast_le hN
  have b := h_mul N
  have c := h_pos N
  have d := sv_range.2
  have n0 := Noise.cast_nonneg (K := ℝ) N
  show R ≤ _
  rw [Noise.cast_mul _ ((N + 1) * (N + 1)), Noise.cast_mul (N + 1), Noise.cast_add, Noise.cast_one,
    show 91 * 16476570255360 * 1000000 = 1499367893237760000000 from rfl, Noise.cast_lit 1499367893237760000000]
  generalize 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) = u at *
  have p : 0 ≤ u * (91 * 16476570255360) * ((N : ℝ) + 1) * ((N : ℝ) + 1) :=
    mul_nonneg' (mul_nonneg' (mul_nonneg' (by grind) (by grind)) (by grind)) (by grind)
  have q := mul_le_left p (show sv ≤ 1000000 by grind)
  have r : u * (91 * 16476570255360) * ((N : ℝ) + 1) * ((N : ℝ) + 1) * sv
    = u * (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * ((N : ℝ) + 1) := by grind
  rw [r, b] at q
  grind
theorem bb_div_pos {h : ℝ} (hh : 0 < h) : 0 < bb / (h * h) := dpos (by unfold bb; grind) (mul_pos' hh hh)
end ModelAux

noncomputable def gr : GSeq where
  h N := 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1))
  K N := 91 * 16476570255360 * 1000000 * ((N + 1) * (N + 1))
  pos N := ModelAux.h_pos N
  fine ε hε := ModelAux.h_fine ε hε
  wide R := ModelAux.h_wide R

noncomputable def cK (h : ℝ) (K : Nat) : ℝ := Zg h K / th (bb / (h * h)) 0
noncomputable def ker (h : ℝ) (K : Nat) (y x : ℝ) : ℝ := cK h K * exp (-((y - x) * (y - x) / (2 * bb)) + y * y / 2)
theorem ker_pos {h : ℝ} (hh : 0 < h) (K : Nat) (y x : ℝ) : 0 < ker h K y x :=
  mul_pos' (dpos (Zg_pos h K) (th_pos (bb_div_pos hh) 0)) (exp_pos _)
theorem weight_ker {h : ℝ} (hh : 0 < h) (K : Nat) (a c : Int) :
    rho 1 (h * (a : ℝ)) / Zg h K * ker h K (h * (a : ℝ)) (h * (c : ℝ)) = DG (bb / (h * h)) 0 (a - c) := by
  have z := Field.mul_inv_cancel (a := Zg h K) (by have := Zg_pos h K; grind)
  have e : rho 1 (h * (a : ℝ)) * exp (-((h * (a : ℝ) - h * (c : ℝ)) * (h * (a : ℝ) - h * (c : ℝ)) / (2 * bb))
      + h * (a : ℝ) * (h * (a : ℝ)) / 2) = rho (bb / (h * h)) (((a - c : Int) : ℝ) - 0) := by
    have hne : h ≠ 0 := by grind
    rw [rho, rho, ← exp_add, Ring.intCast_sub]; congr 1
    unfold bb; grind
  rw [ker, cK, DG, ← e, Field.div_eq_mul_inv, Field.div_eq_mul_inv _ (th _ _), Field.div_eq_mul_inv _ (th _ _)]
  generalize (Zg h K)⁻¹ = zi at *
  generalize Zg h K = Z at *
  generalize (th (bb / (h * h)) 0)⁻¹ = t
  generalize exp _ = E
  generalize rho 1 _ = r
  have : r * zi * (Z * t * E) = r * E * t * (Z * zi) := by grind
  rw [this, z]; grind
noncomputable def LL (h : ℝ) (K : Nat) (y : Nat → ℝ) : ℝ :=
  blockR (fun x => prodTo 𝐧 (fun i => ker h K (y i) (xh x i)))

noncomputable def ipb (j : Nat) (a b : Nat → ℝ) : ℝ := sumTo 2816 (fun t => a (2816 * j + t) * b (2816 * j + t))
noncomputable def dh (ν : Nat → Int) : Nat → ℝ := fun i => ((ν i : Int) : ℝ) * (16476570255361 / 16476570255360) / (sv * r2)
noncomputable def ctr (ν x : Nat → Int) : Nat → ℝ := fun i => xh x i + r2 * dh ν i
noncomputable def tht (ν : Nat → Int) (j : Nat) (x : Nat → Int) : ℝ := -ipb j (xh x) (dh ν) - r2 * ipb j (dh ν) (dh ν) / 2
noncomputable def Bh2 : ℝ := 27615 / 10000000
def Adm (ν : Nat → Int) : Prop := Bdd 𝐧 40000 ν ∧ ∀ j, j < 4 → ipb j (dh ν) (dh ν) ≤ Bh2
def vis (b : Nat → Bool) : Nat → Bool := fun i => b (i / 2816)
noncomputable def shR (ν : Nat → Int) (b : Nat → Bool) : Nat → ℝ := fun i => if vis b i then dh ν i else 0
def shI (N : Nat) (ν : Nat → Int) (b : Nat → Bool) : Nat → Int :=
  fun i => if vis b i then ν i * (16476570255361 * 92) * ((N : Int) + 1) else 0
theorem pt_shI (N : Nat) (ν : Nat → Int) (b : Nat → Bool) : pt (gr.h N) (shI N ν b) = shR ν b := by
  funext i
  unfold pt shI shR
  split
  · have a := sv_ne
    have n0 := Noise.cast_nonneg (K := ℝ) N
    have n1 : (N : ℝ) + 1 ≠ 0 := by grind
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_si, show (16476570255361 * 92 : Int) = 1515844463493212 from rfl,
      Ring.intCast_ofNat]
    show 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * _ = _
    have b := h_mul N
    have c := Field.mul_inv_cancel (a := sv * r2) (by unfold r2; grind)
    rw [dh, Field.div_eq_mul_inv _ (sv * r2)]
    generalize 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) = u at *
    generalize (sv * r2)⁻¹ = w at *
    generalize ((ν i : Int) : ℝ) = z
    have e : u * ((N : ℝ) + 1) * (92 * 16476570255360) = w := by
      have : u * ((N : ℝ) + 1) * (92 * 16476570255360) * (sv * r2 * w)
          = u * (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * w := by unfold r2; grind
      rw [b, c] at this; grind
    rw [← e]; grind
  · rw [Ring.intCast_zero]; grind
theorem shR_sq {ν : Nat → Int} (h : Adm ν) (b : Nat → Bool) : sumTo 𝐧 (fun i => shR ν b i * shR ν b i) ≤ 4 * Bh2 := by
  rw [show 11264 = 4 * 2816 from rfl, sumTo_mul_index]
  have : sumTo 4 (fun _ => Bh2) = 4 * Bh2 := by rw [sumTo_const, Noise.cast_lit]
  rw [← this]
  apply sumTo_le; intro j hj
  cases hb : b j with
  | true =>
    refine Std.le_trans (Std.le_of_eq ?_) (h.2 j hj)
    apply sumTo_congr; intro t ht
    rw [shR, vis, show (j * 2816 + t) / 2816 = j by omega, hb, if_pos rfl, Nat.mul_comm j]
  | false =>
    rw [sumTo_eq_zero (fun t ht => by
      rw [shR, vis, show (j * 2816 + t) / 2816 = j by omega, hb, if_neg (by simp)]; grind)]
    unfold Bh2; grind
theorem xh_grid (N : Nat) (x : Nat → Int) (i : Nat) :
    xh x i = gr.h N * ((x i * (91 * 16476570255360) * ((N : Int) + 1) : Int) : ℝ) := by
  have a := sv_ne
  have n0 := Noise.cast_nonneg (K := ℝ) N
  have n1 : (N : ℝ) + 1 ≠ 0 := by grind
  rw [Ring.intCast_mul, Ring.intCast_mul, cast_si, show (91 * 16476570255360 : Int) = 1499367893237760 from rfl,
    Ring.intCast_ofNat]
  show _ = 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * _
  unfold xh
  grind
theorem ctr_grid (N : Nat) (ν x : Nat → Int) (i : Nat) : ctr ν x i
    = gr.h N * (((x i * 16476570255360 + ν i * 16476570255361) * 91 * ((N : Int) + 1) : Int) : ℝ) := by
  have a := sv_ne
  have n0 := Noise.cast_nonneg (K := ℝ) N
  have n1 : (N : ℝ) + 1 ≠ 0 := by grind
  rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, cast_si,
    Ring.intCast_ofNat, Ring.intCast_ofNat, Ring.intCast_ofNat]
  show _ = 1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1)) * _
  unfold ctr xh dh r2
  grind
noncomputable def Kb (h : ℝ) (K j : Nat) (y x : Nat → ℝ) : ℝ :=
  prodTo 2816 (fun t => ker h K (y (2816 * j + t)) (x (2816 * j + t)))
theorem Kb_pos {h : ℝ} (hh : 0 < h) (K j : Nat) (y x : Nat → ℝ) : 0 < Kb h K j y x :=
  prodTo_pos (fun _ _ => ker_pos hh K _ _)
theorem tilt_Kb (h : ℝ) (K j : Nat) (ν x : Nat → Int) (y : Nat → ℝ) :
    exp (tht ν j x) * Kb h K j y (ctr ν x) = Kb h K j (fun i => y i - dh ν i) (xh x) := by
  have e : tht ν j x = sumTo 2816 (fun t => -(xh x (2816 * j + t) * dh ν (2816 * j + t))
      + -(r2 / 2) * (dh ν (2816 * j + t) * dh ν (2816 * j + t))) := by
    rw [sumTo_add, sumTo_neg, sumTo_mul_left, tht, ipb, ipb]; grind
  rw [e, ← prodTo_exp, Kb, Kb, ← prodTo_mul]
  apply prodTo_congr; intro t _
  rw [ker, ker, ctr]
  generalize xh x (2816 * j + t) = u
  generalize dh ν (2816 * j + t) = d
  generalize y (2816 * j + t) = w
  have : ∀ a b c : ℝ, exp a * (c * exp b) = c * exp (a + b) := fun a b c => by rw [exp_add]; grind
  rw [this]; congr 2
  unfold r2 bb; grind

structure PolySide (κ τ f r s : ℝ) where
  J : Nat
  J0 : Nat
  F : Nat → Nat → (Nat → ℝ) → ℝ
  q : Nat → Nat
  t : Nat → ℝ
  T : Nat → ℝ
  hJ : J0 ≤ J
  hq : ∀ j, j < J → 0 < q j
  ht : ∀ j, j < J → 0 < t j
  hT : ∀ j, j < J → 0 ≤ T j
  sum_t : sumTo J t ≤ κ
  sum_T : sumTo J T ≤ τ
  split : ∀ N y, LL (gr.h N) (gr.K N) y = 1 + sumTo J (fun j => F j N y)
  tail : Ev (fun N => ∀ j, j < J → gr.E 𝐧 N (fun y => F j N y ^ (2 * q j)) ≤ T j * t j ^ (2 * q j))
  l2 : Ev (fun N => gr.E 𝐧 N (fun y => (LL (gr.h N) (gr.K N) y - 1) ^ 2) ≤ f ^ 2)
  rest : Ev (fun N => gr.E 𝐧 N (fun y => sumTo (J - J0) (fun j => F (J0 + j) N y) ^ 2) ≤ r ^ 2)
  shift : Ev (fun N => ∀ ν b, Adm ν → gr.E 𝐧 N (fun y =>
    (sumTo J0 (fun j => F j N (fun i => y i - shR ν b i)) - sumTo J0 (fun j => F j N y)) ^ 2) ≤ s ^ 2)

noncomputable def pmax : ℝ := 607 / 1000
noncomputable def eta : ℝ := 41 / 10 ^ 14
noncomputable def Cwb : ℝ := 119 / 10 ^ 41
noncomputable def Cl : ℝ := 3 / 10 ^ 59
noncomputable def Ch : ℝ := 74 / 10 ^ 22
noncomputable def epsW : ℝ := 22 / 10 ^ 22

open Classical in
structure TestSide (ν : Nat → Int) (p : Nat → ℝ) (A : Nat → Nat → (Nat → Int) → ℝ) (ok : Nat → (Nat → Int) → Prop)
    (Cw : Nat → ℝ) : Prop where
  p_range : ∀ v, v < 𝐏ₙ → 1 / 2 ≤ p v ∧ p v ≤ pmax
  A_range : ∀ j v x, 0 ≤ A j v x ∧ A j v x ≤ 1
  up : ∀ j v x, j < 4 → v < 𝐏ₙ → ok j x → A j v x ≤ p v * exp (tht ν j x) * (1 + eta)
  lowW : ∀ j v x, j < 4 → v < 𝐏ₙ → p v * exp (tht ν j x) * (1 - eta) - iv (ok j x) * A j v x
    ≤ Cw v * exp (173 * tht ν j x) + Cl * exp (-152 * tht ν j x)
  lowH : ∀ j v x, j < 4 → v < 𝐏ₙ → p v * exp (tht ν j x) * (1 - eta) - iv (ok j x) * A j v x
    ≤ Ch * exp (87 * tht ν j x) + Cl * exp (-152 * tht ν j x)
  Cw_nonneg : ∀ v, 0 ≤ Cw v
  Cw_avg : Noise.avg 𝐏ₙ Cw ≤ Cwb
  mass : blockR (fun x => prodTo 4 (fun j => 1 + Cwb * exp (173 * tht ν j x) + Cl * exp (-152 * tht ν j x))) ≤ 1 + epsW
  okmass : ∀ j, j < 4 → blockR (fun x => 1 - iv (ok j x)) ≤ 1 / 2 ^ 300

end Rej

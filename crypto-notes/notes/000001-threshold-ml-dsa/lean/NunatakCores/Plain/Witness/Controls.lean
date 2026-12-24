import NunatakCores.Plain.Witness.Attempt
import NunatakCores.Witness.Controls
/-! # One attempt with short masks: controls that fail where a condition is dropped -/
noncomputable section
namespace NunatakCores.Plain.Witness
open Classical Finset Function Common Common.KeyOnly NunatakCores.Local NunatakCores.Witness Near
open Common.Regularity (hi_of lo_of centred_of)
open Gyre.Online (passOut)
open scoped ENNReal

/-- `StockPass` at the profile `row k`, under the test `T`. -/
def StockPassWith (k : ℕ) (T : Scene (row k) → Vec 6 Fq → Chal → View → Prop) : Prop :=
  ∀ (κ : Scene (row k)) (A : Mat) (H : Bytes → Out) (s : Pair) (mu : Bytes), Short s → ∀ x ∈ (κ.start.behind nine A (κ.own nine A)).support,
    let c := Wrapped.chal H mu (κ.top x); let v := κ.view x s c
    T κ (image A s) c v → fixed (V := fun _ => Out) H (Nunatak.stockOn call A s mu (κ.nonce nine x)) =
      pure (some (κ.signature nine A (image A s) (take 48 (H (mu ++ w1Encode v.1))) c v x.release))
theorem margins_hold (k : ℕ) : StockPassWith k fun κ t c v => κ.Valid nine ∧ TestWith (16 * 196) 196 κ t c v := fun κ A H s mu hs x hx t =>
  (stockPass (row k) nine κ A H s mu _ (row_ok k) hs x hx (by unfold Scene.settled; dsimp only; rw [if_pos (by exact t)])).1
theorem StockPassWith.pass {k T} (h : StockPassWith k T) {κ : Scene (row k)} {A H s} (hs : Short s) {x}
    (hx : x ∈ (κ.start.behind nine A (κ.own nine A)).support) (t : T κ (image A s) (Wrapped.chal H [] (κ.top x))
      (κ.view x s (Wrapped.chal H [] (κ.top x)))) : passOut H A s [] (κ.nonce nine x) = some (κ.signature nine A (image A s)
        (take 48 (H ([] ++ w1Encode (κ.top x)))) (Wrapped.chal H [] (κ.top x)) (κ.view x s (Wrapped.chal H [] (κ.top x))) x.release) := by
  have e : fixed (V := fun _ => Out) H (Nunatak.stockOn call A s [] (κ.nonce nine x)) = pure (passOut H A s [] (κ.nonce nine x)) := by
    simp only [Nunatak.stockOn, challengeOf, bind_assoc, pure_bind]; rfl
  exact (PMF.mem_support_pure_iff _ _).1 ((congrArg (passOut H A s [] (κ.nonce nine x) ∈ ·.support)
    (e.symm.trans (h κ A H s [] hs x hx t))).mp ((PMF.mem_support_pure_iff _ _).2 rfl))
theorem short_none : Short 0 := ⟨short_zero, short_zero⟩

/-- **Control.** With a named mask out of its range, a draw passes Test whose response is too long for the stock loop. -/
theorem mask_out_of_range : ¬ StockPassWith 448 (TestWith (16 * 196) 196) := fun h => by
  have mem := draw_mem (k := 448) (m := fun _ => 431 - 524092) (m' := fun _ => 44) (U' := 0) (ξ' := fun _ => 4190208) (ω' := false) 0
    (funext fun i => by simp only [Mat.app, ringMul, modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
  have e := h.pass (H := fun _ _ => 0) short_none mem ((testWith_iff ..).2 (mid_passes (by norm_num) short_none _ _))
  rw [nonce_eq, passOut, if_neg] at e
  · exact nomatch e
  · intro t
    have := (size_lt_iff (by norm_num)).1 t.1 0
    rw [Prod.fst_zero, modq_zero, scale_zero, add_zero, centred, centred_of (m := 524092) (by simp [modq]) (by norm_num) (by norm_num)] at this
    omega

/-- The sum of the other masks that makes the nonce `y = 1`. -/
def unit : Vec 5 ℤ := fun i => 431 - Pi.single (M := fun _ => ℤ) 0 1 i
theorem unit_eq : (modq fun i => 431 - unit i) = Pi.single 0 1 := funext fun i => by
  by_cases e : i = 0 <;> simp [modq, unit, e]
theorem unit_range (i) : 0 ≤ unit i ∧ unit i ≤ 568 := by by_cases e : i = 0 <;> simp [unit, e]
/-- The matrix whose first column is `f`. -/
def column (f : Vec 6 Fq) : Mat := fun r _ k => f (finProdFinEquiv (r, k))
theorem column_one (f : Vec 6 Fq) : (column f).app (Pi.single 0 1) = f := by
  rw [app_one]; exact funext fun i => congrArg f (finProdFinEquiv.apply_symm_apply i)
theorem low_zero : Common.low 0 = 0 := funext fun i => by simp [Common.low_form, modpm]

/-- **Control.** With a margin of `β - 1` in (T2), a draw passes whose low bits the stock loop rejects. -/
theorem narrow_low_bits : ¬ StockPassWith 448 fun κ t c v => κ.Valid nine ∧ TestWith (16 * 196) 195 κ t c v := fun h => by
  let A := column fun _ => 261692
  have mem := draw_mem (k := 448) (m := unit) (m' := 0) (U' := 0) (ξ' := fun _ => 8376576) (ω' := false) A (funext fun i => by
    rw [unit_eq, column_one]; simp only [modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
  have v : (8376576 : Fq).val = 8376576 := by decide
  have top (i) : (scene 448 unit 0 0).top (draw 448 (fun _ => 8376576) false) i = 0 := by rw [top_eq]; simp only [pick, v, Pi.zero_apply]; decide
  have low (c i) : ((scene 448 unit 0 0).low (draw 448 (fun _ => 8376576) false) 0 c i).val = 8376576 := by
    rw [low_at, Prod.snd_zero, scale_zero, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, v]
  have e := h.pass (H := fun _ _ => 0) short_none mem ⟨valid unit_range (by simp) (by simp),
    passes (a := 3136) (by norm_num) 0 (fun i => by simp only [Scene.view, low, q]; norm_num)
      (fun i => by simp only [Scene.view, low, top, Common.image_zero, low_zero, scale_zero, Pi.zero_apply, ZMod.val_zero]; omega)
      fun i => by simp only [Scene.view]; rw [resp_mid i (by simp [scale_zero])]; simp [scale_zero]⟩
  rw [nonce_eq, unit_eq, passOut, if_neg] at e
  · exact nomatch e
  · intro t
    have := (size_lt_iff (by norm_num)).1 t.2.1 0
    rw [Prod.snd_zero, modq_zero, scale_zero, sub_zero, column_one, show lowBits _ 0 = Regularity.lo (261692 : Fq) from rfl,
      lo_of (w := 0) (e := 261692) (by simp) (by norm_num) (by norm_num)] at this
    omega

/-- **Control.** With a margin of `16 β - 1` in (T1), a false lift passes, and the triple is not that of the stock loop. -/
theorem narrow_window : ¬ StockPassWith 800 fun κ t c v => κ.Valid nine ∧ TestWith (16 * 196 - 1) 196 κ t c v := fun h => by
  let A := column fun i => if i = 255 then -261839 else 0
  let U' : Vec 6 ℤ := fun i => if i = 255 then 15 else 0
  let ξ' : Vec 6 Fq := fun i => if i = 255 then 799 else 4190208
  let s : Pair := (0, fun _ => -4)
  let κ := scene 800 unit (fun _ => 44) U'; let x := draw 800 ξ' true
  have hs : Short s := ⟨short_zero, short_const (τ := -4) (by decide)⟩
  have mem : x ∈ (κ.start.behind nine A (κ.own nine A)).support := draw_mem A (funext fun i => by
    rw [unit_eq, column_one]
    simp only [modq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ξ', U']
    split_ifs <;> norm_num)
  have b := Gyre.Online.bounds (fun _ => 0) hs (image A s)
  have t0 : Common.low (image A s) = fun _ => -3 := funext fun i => by
    simp only [Common.image, s, modq_zero, app_zero, zero_add, Common.low_form, modq]; decide
  have ct (i) : |scale heavy (Common.low (image A s)) i| ≤ 49 * 3 := by
    rw [t0]; exact abs_scale_challenge _ _ 3 (fun _ => by norm_num) i
  have edge : scale heavy s.2 255 = 49 * -4 := heavy_scale _ _ (by decide)
  have v : (4190208 : Fq).val = 4190208 := by decide
  have top (i) : κ.top x i = if i = 255 then 15 else 0 := by
    rw [top_eq]; simp only [ξ', U']
    split_ifs <;> decide
  have low (i) : ((κ.low x s heavy i).val : ℤ) = if i = 255 then 3935 else 4190208 + -16 * scale heavy s.2 i := by
    split_ifs with e
    · rw [low_at, e, edge]; decide
    · have := abs_le.1 (b.two i)
      exact val_mid (by rw [low_at]; simp only [ξ', if_neg e]; push_cast; ring) (abs_le.2 (by simp only [heavy]; omega))
  have e := h.pass (H := fun _ _ => 0) hs mem ⟨valid unit_range (by simp) fun i => by simp only [U']; split_ifs <;> norm_num,
    passes (c := heavy) (v := κ.view x s heavy) (a := 3135) (by norm_num) 255
      (fun i => by have := abs_le.1 (b.two i); have := low i; simp only [Scene.view, q, heavy] at *; split_ifs at this <;> omega)
      (fun i => by
        have := abs_le.1 (b.two i); have := abs_le.1 (ct i); have l := low i
        simp only [Scene.view, top, heavy] at *
        split_ifs at l ⊢ with e
        · rw [l, show (15 : ZMod 16).val = 15 from rfl]; exact ⟨by norm_num, by norm_num, fun n => absurd e n⟩
        · rw [l, ZMod.val_zero]; omega)
      fun i => by have := abs_le.1 (b.one i); simp only [Scene.view, x, resp_mid i (b.one i), heavy]; exact abs_le.2 (by omega)⟩
  rw [nonce_eq, unit_eq, passOut] at e
  simp only [show ∀ w, Gyre.Online.cOf (fun _ _ => 0) [] w = heavy from fun _ => rfl,
    show ∀ w, Wrapped.chal (fun _ _ => 0) [] w = heavy from fun _ => rfl] at e
  split_ifs at e
  obtain ⟨-, hz, hh⟩ := Sig.mk.inj (Option.some.inj e)
  rw [← hz, Gyre.Online.rounded_key, Gyre.Online.rest_eq, Gyre.Online.makeHint_eq, column_one] at hh
  have r : ((fun i => if i = 255 then -261839 else 0) - scale heavy (modq s.2) : Vec 6 Fq) 255 =
      523776 * (((0 : ZMod 16).val : ℕ) : Fq) + (-261643 : ℤ) := by
    rw [Pi.sub_apply, scale_modq, edge, if_pos rfl]; norm_num
  have c := abs_le.1 (ct 255)
  have h1 := hi_of r (by norm_num) (by norm_num)
  have r' := congrArg (· + scale heavy (modq (Common.low (image A s))) 255) r
  simp only [scale_modq _ (Common.low _)] at r'
  rw [add_assoc _ (Int.cast _), ← Int.cast_add, ← scale_modq] at r'
  have h2 := hi_of r' (by omega) (by omega)
  have := congrFun hh 255
  have h3 : (κ.view x s heavy).1 255 = 15 := (top 255).trans (if_pos rfl)
  have h1' : highBits ((fun i => if i = 255 then -261839 else 0) - scale heavy (modq s.2)) 255 = 0 := h1
  have h2' : highBits ((fun i => if i = 255 then -261839 else 0) - scale heavy (modq s.2) +
      scale heavy (modq (Common.low (image A s)))) 255 = 0 := by rewrite [highBits_form, Pi.add_apply]; exact h2
  simp only [h1', h2', h3] at this
  exact absurd this (by decide)

theorem mean_pi_ge {n N : ℕ} (S : Vec n (Finset Fq)) (h : ∀ i, N ≤ #(S i)) :
    (N ^ (n * 256) : ℕ) / (q ^ (n * 256) : ℕ) ≤ mean (unif (Vec n Fq)) fun v => ind (∀ i, v i ∈ S i) := by
  rw [Gyre.Online.mean_unif_ind, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  refine le_trans ?_ (card_le_card (s := Fintype.piFinset S) fun v hv => by simpa using Fintype.mem_piFinset.1 hv)
  rw [Fintype.card_piFinset]
  exact le_trans (by simp) (pow_card_le_prod _ _ _ fun i _ => h i)
theorem count_gt : 19 * (q ^ (6 * 256) * q ^ (5 * 256)) < (8373985 ^ (6 * 256) * 8377281 ^ (5 * 256)) * 100 := by
  set_option exponentiation.threshold 4096 in decide
/-- Two signers with the least widths that nine divides. -/
abbrev two : Widths := ⟨2, 1, 9, 1, 9, fun _ => 4, fun _ => 4, fun _ => True⟩
/-- A profile with no cut meets `Ok` under other widths, and the widths `two` meet `sizes`. So the pair fails the clause `rare` alone. -/
theorem two_meets_rest : Ok (rules 0 0) nine ∧ 1 ≤ two.T ∧ 1 ≤ two.W ∧ 1 ≤ two.I ∧ 1 ≤ two.W' ∧ 1 ≤ two.I' :=
  ⟨⟨by norm_num, fun _ ξ ω i => pick_range 0 ω (ξ i), fun _ _ D ξ ω i => rules_range' 0 0 D ξ ω i, by rw [nine_R.2]; norm_num⟩, by norm_num⟩
/-- **Control.** For this pair a uniform view passes with chance over 0.19. -/
theorem rare_needs_widths : ¬ (prep (rules 0 0) two).Rare := fun h => by
  let κ : Scene (rules 0 0) := ⟨(), ⟨(), 0, 0⟩, fun _ => (), ⟨0, 0, 0, ()⟩, 0⟩
  let S (a : High) (k : Fin (6 * 256)) : Finset Fq := {x | 3231 - (a k).val ≤ x.val ∧ x.val < 8377216 - (a k).val}
  have hS (a k) : 8373985 ≤ #(S a k) := by
    have := ZMod.val_lt (a k)
    refine le_trans (by simp; omega) (card_le_card_of_injOn (s := Ico (3231 - (a k).val) (8377216 - (a k).val)) (fun x : ℕ => (x : Fq))
      (fun x hx => ?_) fun x hx x' hx' e => ?_)
    · have := mem_Ico.1 hx
      simpa only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ZMod.val_cast_of_lt (show x < q by simp only [q]; omega)] using this
    · have a := mem_Ico.1 hx; have b := mem_Ico.1 hx'
      have := congrArg ZMod.val e
      rwa [ZMod.val_cast_of_lt (show x < q by simp only [q]; omega), ZMod.val_cast_of_lt (show x' < q by simp only [q]; omega)] at this
  have R : two.R = 8 ∧ two.R' = 8 := by simp [Widths.R, Widths.R']
  have key := h κ () 0 fun _ => 0
  rw [← mean_ind] at key
  refine absurd key (not_le.2 ?_)
  calc (19 : ℝ≥0∞) / 100 < ((8373985 ^ (6 * 256) : ℕ) / (q ^ (6 * 256) : ℕ)) * ((8377281 ^ (5 * 256) : ℕ) / (q ^ (5 * 256) : ℕ)) := by
        have top (n : ℕ) : ((n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
        have pos (n : ℕ) : ((q ^ n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by norm_num))
        rw [← ENNReal.mul_div_mul_comm (.inl (pos _)) (.inl (top _)), ← Nat.cast_mul, ← Nat.cast_mul,
          ENNReal.lt_div_iff_mul_lt (.inl (by rw [Nat.cast_mul]; exact mul_ne_zero (pos _) (pos _))) (.inl (top _)),
          mul_comm (19 / 100 : ℝ≥0∞), ← mul_div_assoc, ENNReal.div_lt_iff (.inl (by norm_num)) (.inl (by norm_num)), mul_comm _ (19 : ℝ≥0∞)]
        exact_mod_cast count_gt
    _ ≤ mean (unif View) fun v => ind (∀ k, v.2.1 k ∈ S v.1 k) * ind (∀ i, v.2.2 i ∈ inner 1568) := by
        simp only [mean_unif_prod, mean_mul, mean_mul_const]
        exact mul_le_mul' (le_mean _ fun a _ => mean_pi_ge _ (hS a))
          (mean_pi_ge (fun _ => inner 1568) fun _ => (card_inner 1568 (by norm_num)).ge)
    _ ≤ _ := by
        refine mean_mono _ fun v _ => (ind_and ..).ge.trans (ind_mono fun ⟨a, b⟩ => ?_)
        have a' (k) := (mem_filter.1 (a k)).2
        have b' (i) := (mem_filter.1 (b i)).2
        have w (k) := ZMod.val_lt (v.1 k)
        refine ⟨⟨fun i => by simp [κ], fun i => by simp [κ], fun i => by simp [κ], fun i => by simp [κ]⟩, fun k => ?_, fun k => ?_,
          (card_le_card (t := ∅) fun k hk => ?_).trans (by simp), fun i => ?_, trivial⟩
        · have := a' k; have := w k
          rw [show rest (rules 0 0) (κ.D k) = 0 from rho_zero, zero_add, zero_add]
          have e : 3136 ≤ ((v.2.1 k).val : ℤ) ∧ ((v.2.1 k).val : ℤ) < 8377281 := by omega
          have e' : (3136 : ℚ) ≤ ((v.2.1 k).val : ℤ) ∧ (((v.2.1 k).val : ℤ) : ℚ) < 8377281 := by exact_mod_cast e
          simp only [q, Nat.cast_zero, Nat.cast_ofNat]
          exact ⟨by linarith [e'.1], by linarith [e'.2]⟩
        · have := a' k; have := w k
          simp only [R.2, G]; omega
        · have := a' k; have := w k; have := (mem_filter.1 hk).2
          simp only [R.2, G, zero_scale, Pi.zero_apply] at this; omega
        · have := b' i
          simp only [R.1, G, q, max_le_iff, lt_min_iff] at *; omega
end NunatakCores.Plain.Witness

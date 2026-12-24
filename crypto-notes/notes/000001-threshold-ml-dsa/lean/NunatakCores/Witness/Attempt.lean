import NunatakCores.Proof.Local.Pass
/-! # One attempt: a profile that meets the bounds, a draw that signs, and controls -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly Common.Subgaussian Local
open scoped ENNReal

/-- A rule with the range `(κ, κ)`. On a set coin it takes the far lift wherever the range has two. -/
def pick (κ : ℕ) (coin : Bool) (x : Fq) : ℤ :=
  if coin ∧ x.val < κ then x.val + q else if coin ∧ q ≤ x.val + κ then x.val - q else x.val
theorem pick_range (κ : ℕ) (coin : Bool) (x : Fq) : (pick κ coin x : Fq) = x ∧ -(κ : ℤ) ≤ pick κ coin x ∧ pick κ coin x < q + κ := by
  have := ZMod.val_lt x
  unfold pick
  split_ifs with a b <;> refine ⟨by simp [q_zero], by omega, by omega⟩
/-- Three stages, `r = 11`, `r₂ = 9`, cuts of 112 and 448 points, and a hidden fair coin for each item. Off the grid the rule for
blocks leaves its range. -/
abbrev row : Profile where
  r := 11
  r₂ := 9
  slots := 3
  Named := Unit
  Coins := Bool
  slot i := ⟨i.val / 512, by have := i.2; omega⟩
  below _ := 56
  above _ := 56
  below' _ := 224
  above' _ := 224
  coins _ _ := unif Bool
  coins' _ _ := unif Bool
  lift _ ξ ω i := pick 56 ω (ξ i)
  lift' _ _ J ξ ω i := let x := ξ i + 16 * ((4092 * J i : ℕ) : Fq)
    if ∀ i, J i < 2 ^ 11 ∧ 2 ^ 2 ∣ J i then pick 224 ω x else x.val + q
theorem row_cell : row.cell = 4092 := by norm_num [Profile.cell]
/-- **The profile meets the bounds.** -/
theorem row_ok : row.Ok where
  cell := by norm_num
  width _ := by norm_num
  width' _ := by norm_num
  range _ ξ ω i := pick_range 56 ω (ξ i)
  range' _ _ J ξ ω i h := by
    have h' : ∀ i, J i < 2 ^ 11 ∧ 2 ^ 2 ∣ J i := h
    simp only [if_pos h', Profile.moved, row_cell]
    exact pick_range 224 ω _
/-- Its rules do not take the plain residue near the cut. -/
theorem row_wraps : row.lift () 0 true 0 = q ∧ row.lift' () () 0 0 true 0 = q := by
  constructor <;> simp [pick]

/-- The honest value of `J` when all cells are zero: `Γ J = γ₂`. -/
def centre : Round row := ⟨fun _ => 64, 0, ()⟩
theorem centre_grid : row.OnGrid centre.J := fun _ => by norm_num [centre]
theorem moved_centre : (16 : Fq) • row.moved centre.J = fun _ => 4190208 := funext fun i => by
  simp only [Profile.moved, centre, row_cell, Pi.smul_apply, smul_eq_mul]; norm_num
theorem moved_zero : row.moved 0 = 0 := funext fun i => by simp [Profile.moved]
theorem up_zero {n k : ℕ} : up (0 : Vec n (ZMod k)) = 0 := funext fun i => by simp [up]
/-- The value `8 G + e` is its own representative. -/
theorem val_mid {x : Fq} {e : ℤ} (h : x = 4190208 + (e : Fq)) (he : |e| ≤ 3136) : (x.val : ℤ) = 4190208 + e := by
  have := abs_le.1 he
  exact val_of_int (by rw [h]; push_cast; rfl) (by omega) (by omega)
/-- A draw whose `x` is `8 G` passes (T1). -/
theorem window_mid {s : Pair} (hs : Short s) (o : Out) {x : Draw row} {J : Vec 6 ℕ} (h : x.point J = fun _ => 4190208) :
    row.Window (x.low s J (sampleInBall o)) := fun i => by
  have a := abs_le.1 (abs_shift o hs.2 i)
  have := val_mid (x := x.low s J (sampleInBall o) i) (e := -16 * scale (sampleInBall o) s.2 i)
    (by simp only [Draw.low, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale_modq]; push_cast; ring) (abs_le.2 (by omega))
  simp only [q]; omega

/-- A draw with zero masks, dither and `ξ'`. -/
def flat (g : Vec 5 (ZMod 8)) (ξ : Vec 5 Fq) (ω : Bool) : Draw row :=
  ⟨(⟨ξ, ω, fun i => g i - 0 + row.lift () ξ ω i⟩, fun _ => ⟨0, false⟩), 0, 0⟩
/-- The setting in which `R` cancels what the nonce adds. -/
def settingOf (A : Mat) (g : Vec 5 (ZMod 8)) (x : Nonce row) : Setting row :=
  ⟨⟨(), 0, g⟩, fun _ => (), -A.app ((8⁻¹ : Fq) • (x.xi - up x.u))⟩
theorem flat_point (g ξ ω) : (flat g ξ ω).point centre.J = fun _ => 4190208 := by
  rw [Draw.point, moved_centre]; exact zero_add _
theorem zero_box {n : ℕ} {lo : ℤ} {w : ℕ} (k : Fin (w + 1)) (h : lo + k = 0) : 0 ∈ (boxInt n lo w).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => k, PMF.mem_support_uniformOfFintype _, funext fun _ => h⟩
theorem flat_real (A : Mat) (g ξ ω) : flat g ξ ω ∈ ((settingOf A g (flat g ξ ω).items.1).real A 0).support := by
  simp only [Setting.real, Profile.fill, Setting.behind, Setting.solved, Birth.again, Stock.key, bind, pure, PMF.monad_map_eq_map,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
  refine ⟨_, ⟨0, zero_box 0 (by simp), rfl⟩, 0, ⟨0, zero_box 4 (by decide), 0, zero_box 4 (by decide), rfl⟩, (flat g ξ ω).items.1,
    ⟨ξ, PMF.mem_support_uniformOfFintype _, ω, PMF.mem_support_uniformOfFintype _, rfl⟩, 0, PMF.mem_support_uniformOfFintype _,
    fun _ => ⟨0, false⟩, ?_, rfl⟩
  rw [image_neg_mask]
  simp only [settingOf, moved_zero, modq_zero, up_zero, Prod.fst_zero, Prod.snd_zero, app_zero, sub_zero, add_zero,
    add_neg_cancel, smul_zero]
  rw [planted, ← pi_eq_each, PMF.mem_support_iff, pi_apply]
  refine prod_ne_zero_iff.2 fun b _ => (PMF.mem_support_iff _ _).1 ?_
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, PMF.mem_support_uniformOfFintype _, false, PMF.mem_support_uniformOfFintype _, by simp only [ite_self]⟩

/-- **A real draw signs.** Under each hash, matrix, short key, message and rounding `g`, where `R` is the term of the first signer,
some real draw passes Test, and the triple that step 5 forms from the shown values is valid. -/
theorem signs_somewhere (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hs : Short s) (msg : Bytes) (g : Vec 5 (ZMod 8)) :
    let σ : Setting row := ⟨⟨(), 0, g⟩, fun _ => (), a.2.app ((8⁻¹ : Fq) • up g - fun _ => (G : Fq))⟩
    ∃ x ∈ (σ.real a.2 0).support,
      let pk := PK.of a (image a.2 s); let w := x.top σ centre
      let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w)); let c := sampleInBall (H ct)
      let z : Vec 5 Fq := modq fun i => ((x.resp s c i).val + (g i).val - x.release i) / 8 - G
      let hint : Vec 6 Bool := fun i => highBits (a.2.app z - scale c (scaleUp pk.t1)) i ≠ w i
      row.Test (x.view s σ centre c) ∧ fixed (V := fun _ => Out) H (accepts call 55 pk msg ⟨ct, z, hint⟩) = pure True := by
  intro σ
  let x := flat g (fun _ => 4190208) false
  have v : (4190208 : Fq).val = 4190208 := by decide
  have lift (i) : row.lift () x.items.1.xi x.items.1.coins i = 4190208 := by simp [x, flat, pick, v]
  have u : x.items.1.u = g := funext fun i => by
    change g i - 0 + ((row.lift () x.items.1.xi x.items.1.coins i : ℤ) : ZMod 8) = _
    rw [lift, sub_zero, show ((4190208 : ℤ) : ZMod 8) = 0 by decide, add_zero]
  have e : σ = settingOf a.2 g x.items.1 := by
    simp only [σ, settingOf, u, ← app_neg]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    simp only [x, flat, G, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (523776 : Fq) * inv8
  refine ⟨x, e ▸ flat_real a.2 g _ _, ?_⟩
  intro pk w ct c z hint
  have hc : sampleInBall (H ct) = c := rfl
  have psi (i) : ((x.resp s c i).val : ℤ) = 4190208 + 8 * scale c s.1 i := by
    have b := abs_le.1 (abs_shift (H ct) hs.1 i)
    rw [hc] at b
    exact val_mid (by simp only [Draw.resp, x, flat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale_modq]; push_cast; ring)
      (abs_le.2 (by omega))
  have t : row.Test (x.view s σ centre c) := ⟨window_mid hs (H ct) (flat_point ..), fun i => by
    have b := abs_le.1 (abs_shift (H ct) hs.1 i)
    have := psi i
    rw [hc] at b
    simp only [Draw.view, q]; omega⟩
  have rel (i) : x.release i = (g i).val := by simp only [Draw.release, u]; simp [x, flat]
  have w0 : w = 0 := funext fun i => by
    simp only [w, Draw.top, x, flat, centre, Pi.zero_apply]
    rw [if_pos fun _ => by norm_num]
    decide
  have zc : z = scale c (modq s.1) := funext fun i => by
    simp only [z, modq, psi, rel, scale_modq, G]
    exact congrArg Int.cast (by omega)
  have h0 : hint = fun _ => false := funext fun i => by
    have : a.2.app z - scale c (scaleUp pk.t1) = 0 + (scale c (modq (low (image a.2 s))) - scale c (modq s.2)) := by
      rw [show pk.t1 = high (image a.2 s) from rfl, verifier_point, zc, app_scale, Common.image, scale_add]; abel
    have b1 := size_challenge_low (H ct) (image a.2 s)
    have b2 := size_scale_challenge (H ct) ((size_centred_modq _).trans hs.2)
    have b3 := size_sub (scale c (modq (low (image a.2 s)))) (scale c (modq s.2))
    have b4 : size (lowBits 0) = 0 := size_eq_zero.2 (funext fun _ => by simp only [lowBits_form, Pi.zero_apply]; decide)
    rw [hc] at b1 b2
    have b5 := highBits_stable (w := 0) (s := scale c (modq (low (image a.2 s))) - scale c (modq s.2)) (by omega)
    refine decide_eq_false (not_not.2 ?_)
    rw [this, b5, w0]
    simp only [highBits_form, Pi.zero_apply]
    decide
  have g8 (i) : 0 ≤ ((g i).val : ℤ) ∧ ((g i).val : ℤ) ≤ 700 := by have := ZMod.val_lt (g i); omega
  have main := signs row H a s σ centre x msg (fun i => (g i).val) 0 0 row_ok hs centre_grid g8 (by simp [size_zero])
    (by simp [size_zero]) (fun i => by simp [x, flat, centre]) (by
      have : (modq fun i => (row.lift σ.birth.named x.items.1.xi x.items.1.coins i + ((σ.birth.g i).val : ℤ) - (g i).val) / 8 - G -
          (0 : Vec 5 ℤ) i) = 0 := funext fun i => by
        have := lift i
        simp only [modq, σ, add_sub_cancel_right, G, Pi.zero_apply] at this ⊢
        rw [this]; norm_num
      rw [this, flat_point, app_zero, modq_zero]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
  have zz : (modq fun i => ((x.resp s c i).val + ((σ.birth.g i).val : ℤ) - (g i).val) / 8 - G - (0 : Vec 5 ℤ) i) = z :=
    funext fun i => by simp only [z, modq, rel, σ, Pi.zero_apply, sub_zero]
  dsimp only at main
  rw [zz] at main
  exact ⟨t, main t (by change weight hint ≤ 55; rw [h0]; simp [weight])⟩
end NunatakCores.Witness

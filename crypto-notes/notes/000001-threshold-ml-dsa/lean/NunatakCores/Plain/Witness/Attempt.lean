import NunatakCores.Plain.Proof.Local.Meets
import NunatakCores.Witness.Attempt
/-! # One attempt with short masks: a profile that meets the bounds, and a draw that signs -/
noncomputable section
namespace NunatakCores.Plain.Witness
open Classical Finset Function Common Common.KeyOnly Common.Subgaussian NunatakCores.Local NunatakCores.Witness Near

/-- `ϱ` at `b₂ = 14`. -/
def rho (D : ℕ) : ℚ := 16 * D - round (2 ^ 14 * (16 * D : ℚ) / q) * (q / 2 ^ 14 : ℚ)
theorem rho_zero : rho 0 = 0 := by simp [rho]
/-- Three stages, `b₂ = 14`, ranges `(κ, κ)` for the nonce and `(κ', κ')` for blocks, and a hidden fair coin for each item. On a set coin a
rule takes the far lift wherever its range has two. -/
abbrev rules (κ κ' : ℕ) : Profile where
  r := 0
  r₂ := 14
  slots := 3
  Named := Unit
  Coins := Bool
  slot i := ⟨i.val / 512, by have := i.2; omega⟩
  below _ := κ
  above _ := κ
  below' _ := κ'
  above' _ := κ'
  coins _ _ := unif Bool
  coins' _ _ := unif Bool
  lift _ ξ ω i := pick κ ω (ξ i)
  lift' _ _ D ξ ω i := ⌈rho (D i)⌉ + pick κ' ω (ξ i + 16 * (D i : Fq) - (⌈rho (D i)⌉ : ℤ))
theorem rules_range' (κ κ' : ℕ) (D ξ : Vec 6 Fq) (ω : Bool) (i) : let n := (rules κ κ').lift' () () (fun i => (D i).val) ξ ω i
    (n : Fq) = ξ i + 16 * D i ∧ rest (rules κ κ') (D i) - κ' ≤ n ∧ n < rest (rules κ κ') (D i) + q + κ' := by
  obtain ⟨a, b, c⟩ := pick_range κ' ω (ξ i + 16 * ((D i).val : Fq) - (⌈rho (D i).val⌉ : ℤ))
  have l := Int.le_ceil (rho (D i).val); have u := Int.ceil_lt_add_one (rho (D i).val)
  have e : rest (rules κ κ') (D i) = rho (D i).val := rfl
  dsimp only
  generalize pick κ' ω (ξ i + 16 * ((D i).val : Fq) - (⌈rho (D i).val⌉ : ℤ)) = n at *
  have b' : -(κ' : ℚ) ≤ n := by exact_mod_cast b
  have c' : (n : ℚ) + 1 ≤ q + κ' := by exact_mod_cast c
  rw [e]; push_cast at c' ⊢
  exact ⟨by rw [a, ZMod.natCast_zmod_val]; ring, by linarith, by linarith⟩
/-- Nine signers with the widths `72, 4, 9, 2` of the row for eight corrupt parties, and its centres `c₀` and `c'₀` for even ranges. -/
abbrev nine : Widths := ⟨9, 72, 4, 9, 2, fun _ => 431, fun _ => 44, fun _ => True⟩
/-- The range `(56, 56)` for the nonce, and `(k, k)` for blocks. At `k = 448` (T2) binds, and at `k = 800` (T1). -/
abbrev row (k : ℕ) : Profile := rules 56 k
theorem nine_R : nine.R = 855 ∧ nine.R' = 81 := by simp [Widths.R, Widths.R']
/-- **The profile meets the bounds.** -/
theorem row_ok (k : ℕ) : Ok (row k) nine :=
  ⟨by norm_num, fun _ ξ ω i => pick_range 56 ω (ξ i), fun _ _ D ξ ω i => rules_range' 56 k D ξ ω i, by rw [nine_R.2]; norm_num⟩
/-- Its rules do not take the plain residue near the cut, and both widths are multiples of nine. -/
theorem row_wraps : (row 448).lift () 0 true 0 = q ∧ (row 448).lift' () () 0 0 true 0 = q ∧ nine.W * nine.I = 9 * (31 + 1) ∧
    nine.W' * nine.I' = 9 * (1 + 1) := by
  refine ⟨by simp [pick], by simp [pick, rho_zero], rfl, rfl⟩

/-- A scene with `g = 0` and `D = 0`. -/
def scene (k : ℕ) (m : Vec 5 ℤ) (m' U' : Vec 6 ℤ) : Scene (row k) := ⟨(), ⟨(), 0, 0⟩, fun _ => (), ⟨m, m', U', ()⟩, 0⟩
/-- A draw with `ξ = 8 G` and with zero bits, masks and dither. -/
def draw (k : ℕ) (ξ' : Vec 6 Fq) (ω' : Bool) : Draw (row k) := ⟨(⟨fun _ => 4190208, false, 0⟩, fun _ => ⟨ξ', ω'⟩), 0, 0⟩
variable {k : ℕ} {m : Vec 5 ℤ} {m' U' : Vec 6 ℤ} {ξ' : Vec 6 Fq} {ω' : Bool}
theorem nonce_eq : (scene k m m' U').nonce nine (draw k ξ' ω') = modq fun i => 431 - m i := funext fun i => by
  simp only [Scene.nonce, scene, draw, up_zero, modq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Prod.fst_zero, G]
  push_cast
  linear_combination (523776 : Fq) * inv8
theorem low_at (s : Pair) (c : Chal) (i) : (scene k m m' U').low (draw k ξ' ω') s c i = ξ' i - 16 * ((scale c s.2 i : ℤ) : Fq) := by
  simp only [Scene.low, scene, draw, Draw.xi', smul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
theorem draw_mem (A : Mat) (h : ξ' = (16 : Fq) • (A.app (modq fun i => 431 - m i) + modq fun i => m' i - 44 + 261888) + modq U') :
    draw k ξ' ω' ∈ ((scene k m m' U').start.behind nine A ((scene k m m' U').own nine A)).support := by
  obtain ⟨z, hz⟩ : ∃ z, z = planting A (draw k ξ' ω').items.1 0 (image A ((0 : Pair).1, -(0 : Pair).2)) ((scene k m m' U').own nine A) :=
    ⟨_, rfl⟩
  have e : z = ξ' := by
    have x' : (draw k z ω').xi' = z := rfl
    have := low_eq (w := nine) (κ := scene k m m' U') (A := A) (x := draw k z ω') (x'.trans hz) 0 0
    have l : (scene k m m' U').low (draw k z ω') 0 0 = z := funext fun i => by
      rw [low_at, zero_scale, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero]
    have e : (draw k z ω').masks.2 + (scene k m m' U').known.m' - nine.c₀' + (fun _ => 261888) = fun i => m' i - 44 + 261888 :=
      funext fun i => by simp only [draw, scene, Pi.add_apply, Pi.sub_apply, Prod.snd_zero, zero_add]
    rw [l, nonce_eq, e, zero_scale, sub_zero, show up (draw k z ω').dither = 0 from up_zero, add_zero] at this
    exact this.trans h.symm
  have v : (4190208 : Fq).val = 4190208 := by decide
  simp only [Start.behind, Start.solved, Scene.start, Born.again, Widths.masks, bind, pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨0, ⟨0, zero_box 0 (by simp), 0, zero_box 0 (by simp), rfl⟩, (draw k ξ' ω').items.1,
    ⟨fun _ => 4190208, PMF.mem_support_uniformOfFintype _, false, PMF.mem_support_uniformOfFintype _,
      congrArg (Nonce.mk _ _) (funext fun i => ?_)⟩, 0, PMF.mem_support_uniformOfFintype _, fun _ => ⟨ξ', ω'⟩, ?_, rfl⟩
  · simp only [scene, pick, v, Pi.zero_apply]; decide
  change _ ∈ (planted _ (planting A (draw k ξ' ω').items.1 0 _ _)).support
  rw [← hz, e, planted, ← pi_eq_each, PMF.mem_support_iff, pi_apply]
  refine prod_ne_zero_iff.2 fun b _ => (PMF.mem_support_iff _ _).1 ?_
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨ξ', PMF.mem_support_uniformOfFintype _, ω', PMF.mem_support_uniformOfFintype _, by simp only [ite_self]⟩
theorem top_eq (i) : (scene k m m' U').top (draw k ξ' ω') i = U' i - pick k ω' (ξ' i) := by
  simp [Scene.top, scene, draw, rho_zero]
theorem rest_zero (i) : rest (row k) ((scene k m m' U').D i) = 0 := rho_zero
theorem resp_mid {s : Pair} {c : Chal} (i) (h : |scale c s.1 i| ≤ 196) :
    (((draw k ξ' ω').resp s c i).val : ℤ) = 4190208 + 8 * scale c s.1 i := by
  have := abs_le.1 h
  exact val_mid (by simp only [Draw.resp, draw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale_modq]; push_cast; ring) (abs_le.2 (by omega))

/-- Test with the margin `a` in place of `16 β` in (T1), and `b` in place of `β` in (T2). -/
def TestWith (a : ℚ) (b : ℤ) (κ : Scene (row k)) (t : Vec 6 Fq) (c : Chal) (v : View) : Prop :=
  let ψ' (i : Fin (6 * 256)) : ℤ := (v.2.1 i).val; let ψ (i : Fin (5 * 256)) : ℤ := (v.2.2 i).val
  let V (i : Fin (6 * 256)) : ℤ := ψ' i + (v.1 i).val - 8 * G
  let up (i : Fin (6 * 256)) : ℤ := V i / 16 + nine.c₀' i
  let dn (i : Fin (6 * 256)) : ℤ := -((15 * nine.T - V i) / 16) - (nine.R' - nine.c₀' i)
  (∀ i, rest (row k) (κ.D i) + (row k).above' i + a ≤ ψ' i ∧ ψ' i < rest (row k) (κ.D i) + q - (row k).below' i - a) ∧
  (∀ i, -(261888 - b) < dn i ∧ up i < 261888 - b) ∧
  #{i | 261888 < up i + scale c (Common.low t) i ∨ dn i + scale c (Common.low t) i ≤ -261888} ≤ 55 ∧
  (∀ i, max ((row k).above i + 8 * 196 : ℤ) (8 * (G + nine.R - nine.c₀ i - 524091) + 7 * nine.T) ≤ ψ i ∧
    ψ i < min (q - (row k).below i - 8 * 196 : ℤ) (8 * (G - nine.c₀ i + 524091) - 6)) ∧ nine.admits c
theorem testWith_iff (κ : Scene (row k)) (t c v) : TestWith (16 * 196) 196 κ t c v ↔ κ.Test nine t c v := Iff.rfl
/-- A view passes if its values lie in the windows, and a hint can stand at the place `j` alone. -/
theorem passes {a b : ℤ} {a' : ℚ} (ha : a' = a) {t : Vec 6 Fq} {c : Chal} {v : View} (j : Fin (6 * 256))
    (h1 : ∀ i, k + a ≤ (v.2.1 i).val ∧ ((v.2.1 i).val : ℤ) < q - k - a)
    (h2 : ∀ i, let V : ℤ := (v.2.1 i).val + (v.1 i).val - 4190208;
      -(261888 - b) < -((135 - V) / 16) - 37 ∧ V / 16 + 44 < 261888 - b ∧
        (i ≠ j → V / 16 + 44 + scale c (Common.low t) i ≤ 261888 ∧ -261888 < -((135 - V) / 16) - 37 + scale c (Common.low t) i))
    (h4 : ∀ i, |((v.2.2 i).val : ℤ) - 4190208| ≤ 1568) : TestWith a' b (scene k m m' U') t c v := by
  refine ⟨fun i => ?_, fun i => ?_, (card_le_card (t := {j}) fun i hi => ?_).trans (by simp), fun i => ?_, trivial⟩
  · have a1 := (Int.cast_le (R := ℚ)).2 (h1 i).1; have a2 := (Int.cast_lt (R := ℚ)).2 (h1 i).2
    rw [Int.cast_add, Int.cast_natCast] at a1
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast q, Int.cast_natCast k] at a2
    rw [rest_zero, zero_add, zero_add, ha]; exact ⟨a1, a2⟩
  · have := h2 i
    simp only [nine_R.2, G] at this ⊢; omega
  · refine mem_singleton.2 (by_contra fun e => ?_)
    have := (h2 i).2.2 e
    have := (mem_filter.1 hi).2
    simp only [nine_R.2, G] at *; omega
  · have := abs_le.1 (h4 i)
    simp only [nine_R.1, G, q, max_le_iff, lt_min_iff]; omega
theorem valid (h : ∀ i, 0 ≤ m i ∧ m i ≤ 568) (h' : ∀ i, 0 ≤ m' i ∧ m' i ≤ 64) (h'' : ∀ i, 0 ≤ U' i ∧ U' i ≤ 120) :
    (scene k m m' U').Valid nine :=
  ⟨fun i => by simp [scene], fun i => by simpa [scene] using h i, fun i => by simpa [scene] using h' i, fun i => by simpa [scene] using h'' i⟩
/-- The draw in the middle of all windows passes under each short key and each challenge that a hash gives. -/
theorem mid_passes (hk : k ≤ 800) {s : Pair} (hs : Short s) (o : Out) (t : Vec 6 Fq) : let κ := scene k m m' 0; let c := sampleInBall o
    κ.Test nine t c (κ.view (draw k (fun _ => 4190208) false) s c) := by
  intro κ c
  have b := Gyre.Online.bounds o hs t
  have v : (4190208 : Fq).val = 4190208 := by decide
  have low (i) : ((κ.low (draw k (fun _ => 4190208) false) s c i).val : ℤ) = 4190208 + -16 * scale c s.2 i := by
    have := abs_le.1 (b.two i)
    exact val_mid (by rw [low_at]; push_cast; ring) (abs_le.2 (by simp only [c]; omega))
  have top (i) : κ.top (draw k (fun _ => 4190208) false) i = 0 := by rw [top_eq]; simp only [pick, v, Pi.zero_apply, Bool.false_eq_true, false_and, if_false]; decide
  refine (testWith_iff ..).1 (passes (a := 3136) (by norm_num) 0 (fun i => ?_) (fun i => ?_) fun i => ?_)
  · have := abs_le.1 (b.two i); have := low i
    simp only [Scene.view, q, c] at *; omega
  · have := abs_le.1 (b.two i); have := abs_le.1 (b.low i); have := low i
    simp only [Scene.view, top, ZMod.val_zero, c] at *; omega
  · have := abs_le.1 (b.one i)
    simp only [Scene.view, resp_mid i (b.one i), c]; exact abs_le.2 (by omega)

/-- **A real draw signs.** Under each hash, matrix, short key and `μ`, a scene with named values in range has a draw that passes Test, and
the stock loop on its nonce gives the same triple. -/
theorem signs_somewhere (hk : k ≤ 800) (H : Bytes → Out) (A : Mat) (s : Pair) (hs : Short s) (mu : Bytes) :
    ∃ κ : Scene (row k), ∃ x ∈ (κ.start.behind nine A (κ.own nine A)).support, ∃ σ, (κ.settled nine A H s mu x).2 = some σ ∧
      fixed (V := fun _ => Out) H (Nunatak.stockOn call A s mu (κ.nonce nine x)) = pure (some σ) := by
  let κ := scene k (fun _ => 431) (fun _ => 44) 0
  have mem : draw k (fun _ => 4190208) false ∈ (κ.start.behind nine A (κ.own nine A)).support := draw_mem A (funext fun i => by
    rw [show (modq fun _ => (431 : ℤ) - 431 : Vec 5 Fq) = 0 from funext fun _ => by simp [modq], app_zero]
    simp only [modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
  have e : ∃ σ, (κ.settled nine A H s mu (draw k (fun _ => 4190208) false)).2 = some σ := by
    unfold Scene.settled
    dsimp only
    rw [if_pos ⟨valid (by norm_num) (by norm_num) (by simp), mid_passes hk hs _ _⟩]
    exact ⟨_, rfl⟩
  obtain ⟨σ, e⟩ := e
  exact ⟨κ, _, mem, σ, e, (stockPass (row k) nine κ A H s mu σ (row_ok k) hs _ mem e).1⟩
end NunatakCores.Plain.Witness

import LookupBox.Ring
import LookupBox.ByteCode
import Mathlib.Analysis.Real.Pi.Bounds
/-! The build in Z[x]/(x^n + 1): box_verdict, the code, the digits, the norm with fixed constants. -/
open Finset Matrix
set_option linter.unusedSectionVars false
namespace LookupBox.BuildRelation
noncomputable section
variable {m : ℕ} {ρ ι κ I : Type*} [Fintype ρ] [Fintype ι] [Fintype κ] [Fintype I]
abbrev modq (q : ℕ) : Rg m ℤ →+* Rg m (ZMod q) := red (Int.castRingHom _)
abbrev toR : Rg m ℤ →+* Rg m ℝ := red (Int.castRingHom _)

/-- Row (a, i) of a negacyclic A: its mask is coefficient i of a s, a scalar. -/
theorem row_mask {K : Type*} [CommRing K] {ni : K} (h : ni * N m = 1) (a s : Rg m K) (i : Fin (N m)) :
    (au m K).tr (cst ni * x ^ (2 * N m - i) * a * s) = cst (co (a * s) i) := by
  rw [show cst ni * x ^ (2 * N m - i) * a * s = x ^ (2 * N m - i) * (cst ni * (a * s)) by ring, tr_coef, co_cst_mul, ← mul_assoc,
    mul_comm _ ni, h, one_mul]

theorem near_add (q Th y : ℝ) (k : ℤ) : CheckedPass.Near q Th (y + q * k) ↔ CheckedPass.Near q Th y :=
  ⟨fun ⟨j, h⟩ => ⟨j - k, by convert h using 2; push_cast; ring⟩, fun ⟨j, h⟩ => ⟨j + k, by convert h using 2; push_cast; ring⟩⟩

/-- `au` with chains of T levels in each half: T = n/2 - 1 is the one used, T = n/2 is all that the link commits -/
def auT (m : ℕ) (K : Type*) [CommRing K] (T : ℕ) : Aut (Rg m K) := { au m K with T := T }
/-- The mask identity for one block: M W + E = Rot(mask) mod q, M and E integer. -/
def MaskIdentity {q : ℕ} (T : ℕ) (P : Par (Rg m (ZMod q)) ρ ι κ) (B : ℕ → Blk (Rg m ℤ) ρ ι κ) (rM : Rg m ℤ) (i u : ℕ) (mask : Rg m (ZMod q)) : Prop :=
  ∀ S, M (auT m _ T) (fun j => (B j).map (modq q)) i u (Wm (au m _) P S) + E (auT m _ T) (fun j => (B j).map (modq q)) (modq q rM) i u S
    = mask * S u
theorem maskIdentity_of_rel {q : ℕ} {P : Par (Rg m (ZMod q)) ρ ι κ} {B : ℕ → Blk (Rg m ℤ) ρ ι κ} {last al c' c}
    (R : Rel (au m _) P (fun j => (B j).map (modq q)) last al c' c) {i u : ℕ} (h : i + u ≤ last) (rM : Rg m ℤ) :
    MaskIdentity (2 ^ m - 1) P B rM i u (c (i+u) + modq q rM) := MW_E tau_tau R h _

/-- For ANY integer (M, E) with MaskIdentity, any secrets, errors, flood, asked set J and reply b: a false record passes Chk,
    or accept = [|h + dl| < Dl/2 - g mod q in every column] and accept gives the true records; h = N x + f, dl = b - M w. -/
theorem box_verdict [DecidableEq ρ] {C Rec : Type*} {p Dl q : ℕ} (hq : q = p * Dl + 1) (hp : 0 < p) (g : ℝ) (P : Par (Rg m (ZMod q)) ρ ι κ)
    (B : I → ℕ → Blk (Rg m ℤ) ρ ι κ) (i u : I → ℕ) (rM : I → Rg m ℤ) (mask : I → Rg m (ZMod q)) (T : ℕ)
    (R : ∀ y, MaskIdentity T P (B y) (rM y) (i y) (u y) (mask y)) (bl : C → I) (pos : C → Fin (N m)) (S : ℕ → Rg m ℤ) (e : Up (Rg m ℤ) ρ ι κ) (f b : C → ℝ) (J : Finset ρ)
    (enc : Rec → C → ℤ) (solve : (C → ZMod p) → Rec) (Chk : Rec → Prop) (X : Rec) (hs : solve (fun z => enc X z) = X) (hc : Chk X)
    (hY : ∀ z, |(enc X z : ℝ)| ≤ g * p / 2) (hD : ∀ z, enc X z = ∑ j ∈ J, co ((B (bl z) (i (bl z))).D j) (pos z)) :
    let w := -Wm (au m _) P (fun v => modq q (S v)) + e.map (modq q) + (fun j => if j ∈ J then (Dl : Rg m (ZMod q)) else 0, 0)
    let v (z : C) : ℝ := b z + (co (mask (bl z) * modq q (S (u (bl z)))) (pos z)).val + f z
    let X' := solve fun z => (round ((p : ℝ) / q * v z) : ℤ)
    let acc := Chk X' ∧ ∀ z, CheckedPass.Near q (Dl / 2 - g) (v z - Dl * enc X' z)
    let h (z : C) : ℝ := (co (M (auT m ℤ T) (B (bl z)) (i (bl z)) (u (bl z)) e + E (auT m ℤ T) (B (bl z)) (rM (bl z)) (i (bl z)) (u (bl z)) S)
      (pos z) : ℤ) + f z
    let dl (z : C) : ℝ := b z - (co (M (auT m _ T) (fun j => (B (bl z) j).map (modq q)) (i (bl z)) (u (bl z)) w) (pos z)).val
    (Chk X' ∧ X' ≠ X) ∨ ((acc ↔ ∀ z, CheckedPass.Near q (Dl / 2 - g) (h z + dl z)) ∧ (acc → X' = X)) := by
  intro w v X' acc h dl
  have : NeZero q := ⟨by omega⟩
  have key (z : C) : ∃ k : ℤ, v z = Dl * enc X z + (h z + dl z + q * k) := by
    have o : Over (modq q) (auT m ℤ T) (auT m _ T) := ⟨(red_over _).σ, (red_over _).τ, rfl⟩
    have e0 : M (auT m _ T) (fun j => (B (bl z) j).map (modq q)) (i (bl z)) (u (bl z)) w + mask (bl z) * modq q (S (u (bl z))) =
        cst (Dl : ZMod q) * ∑ j ∈ J, modq q ((B (bl z) (i (bl z))).D j) + modq q (M (auT m ℤ T) (B (bl z)) (i (bl z)) (u (bl z)) e
          + E (auT m ℤ T) (B (bl z)) (rM (bl z)) (i (bl z)) (u (bl z)) S) := by
      rw [M_add, M_add, M_neg, M_msg, ← R (bl z) fun v => modq q (S v), map_N o, map_natCast]; simp only [Blk.map]; ring
    have e1 := congrArg (co · (pos z)) e0
    simp only [co_add (M ..) (_ * _), co_add (cst _ * _), co_cst_mul, co_sum, co_red, ← map_sum, ← hD] at e1
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (Dl * enc X z + co (M (auT m ℤ T) (B (bl z)) (i (bl z)) (u (bl z)) e + E (auT m ℤ T) (B (bl z)) (rM (bl z)) (i (bl z)) (u (bl z)) S) (pos z))
      ((co (M (auT m _ T) (fun j => (B (bl z) j).map (modq q)) (i (bl z)) (u (bl z)) w) (pos z)).val
        + (co (mask (bl z) * modq q (S (u (bl z)))) (pos z)).val) q).1 (by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact e1.symm)
    have hk' := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at hk'
    exact ⟨k, by simp only [v, h, dl]; linear_combination hk'⟩
  choose k hk using key
  have hq' : (q : ℝ) = p * Dl + 1 := by exact_mod_cast hq
  have := CheckedPass.verdict p Dl g hp enc solve Chk X hs hc hY fun z => h z + dl z + q * k z
  simp only [← hk, ← hq', near_add] at this
  exact this

/-- The byte code over Z: column (slot j, word y, byte c) of Y is the sum of coded bytes less 128. -/
def encByte {l u g : ℕ} {Wd : Type*} (r : Fin u → ℕ) (X : Fin u → Wd → Fin (l+1) → BoxByteCode.Byte) (z : Fin g × Wd × Fin (l+1)) : ℤ :=
  ∑ a, (((BoxByteCode.mulY^[z.1 * r a] (X a z.2.1) z.2.2).val : ℤ) - 128)
theorem encByte_le {l u g : ℕ} {Wd : Type*} (hu : u ≤ g) (r X z) : |(encByte (l := l) (u := u) (g := g) (Wd := Wd) r X z : ℝ)| ≤ (g : ℝ) * (257 : ℕ) / 2 := by
  have : |encByte r X z| ≤ u * 128 := (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 128 fun a _ => by
    have := (BoxByteCode.mulY^[z.1 * r a] (X a z.2.1) z.2.2).2; rw [abs_le]; omega).trans_eq (by simp))
  have h : (|encByte r X z| : ℝ) ≤ u * 128 := by exact_mod_cast this
  have : (u : ℝ) ≤ g := by exact_mod_cast hu
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) u]
/-- One solver serves all tables: l + 1 = 2^e, and u <= g rows distinct mod 16 (l + 1). -/
theorem solveByte {l u g e : ℕ} {Wd : Type*} (hL : l + 1 = 2 ^ e) (hu : u ≤ g) {r : Fin u → ℕ} (hr : ∀ a b, r a ≡ r b [MOD 16 * (l+1)] → a = b) :
    ∃ solve : (Fin g × Wd × Fin (l+1) → ZMod 257) → Fin u → Wd → Fin (l+1) → BoxByteCode.Byte, ∀ X, solve (fun z => encByte r X z) = X := by
  refine ⟨Function.invFun fun X z => (encByte r X z : ZMod 257), Function.leftInverse_invFun fun X X' e => ?_⟩
  have sl (y) : ∀ j < u, BoxByteCode.slot r (fun a => X a y) j = BoxByteCode.slot r (fun a => X' a y) j := fun j hj => funext fun c => by
    have := congrFun e (⟨j, by omega⟩, y, c)
    simp only [encByte, Int.cast_sum, Int.cast_sub, Int.cast_natCast, sum_sub_distrib, sub_left_inj] at this
    simp only [BoxByteCode.slot, BoxByteCode.res, sum_add_distrib, this]
  funext a y
  exact congrFun (BoxByteCode.exact_code_pow hL hr (sl y)) a

/-- A true table gives the hypothesis hD for the asked rows a. -/
theorem encByte_D {l u g : ℕ} {Wd : Type*} (idx : ρ → ℕ) (Tb : ρ → Wd → Fin (l+1) → BoxByteCode.Byte) (D : ρ → Fin g × Wd × Fin (l+1) → ℤ)
    (h : ∀ j z, D j z = (BoxByteCode.mulY^[z.1 * idx j] (Tb j z.2.1) z.2.2).val - 128) (a : Fin u ↪ ρ) (z) :
    encByte (fun y => idx (a y)) (fun y => Tb (a y)) z = ∑ j ∈ univ.map a, D j z := by simp [encByte, h]

/-! Norms with coefficient ranges. -/
def Sh (z : Rg m ℝ) (b : ℝ) : Prop := ∀ i, |co z i| ≤ b
def sq (z : Rg m ℝ) : ℝ := ∑ i, co z i ^ 2
theorem Sh.nsq {z : Rg m ℝ} {b : ℝ} (h : Sh z b) : nsq emb z ≤ N m ^ 2 * b ^ 2 := by
  have := sup_sum univ _ (fun i => abs_nonneg (co z i)) h
  simp only [sq_abs, card_univ, Fintype.card_fin] at this
  rw [parseval, pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
theorem Sh.root {z : Rg m ℝ} {b : ℝ} (h : Sh z (b / 2)) (j) : ‖emb j z‖ ≤ (N m / Real.pi + 1 / 2) * b := (sup_root z h j).trans_eq (by ring)
theorem sq_cst (c : ℝ) : sq (cst c : Rg m ℝ) = c ^ 2 := by
  have := parseval (cst c : Rg m ℝ)
  simp only [BuildRelation.nsq, emb, ev_cst, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at this
  exact (mul_left_cancel₀ (by positivity) this).symm

/-- The ranges: chain words are sums of us b sets in range, ring words, masks, views with at most bD/2^14 entries of size 128. -/
structure Ranges {Θ : Type*} [DecidableEq Θ] (B : I → ℕ → Blk (Rg m ℝ) ρ ι κ) (i : I → ℕ) (rM : I → Rg m ℝ) (tb : ρ → Θ) (tI : I → Θ)
    (us : I → ℝ) (K Kw z z0 zr zd zm bD : ℝ) : Prop where
  pos : 0 ≤ Kw ∧ 0 ≤ z0 ∧ 0 ≤ zd ∧ 0 ≤ bD
  hK : Fintype.card I ≤ K
  hKw : ∑ b, us b ^ 2 ≤ Kw
  d1 : ∀ b h l j, Sh ((B b (i b)).d1 h l j) (us b * z / 2)
  r1 : ∀ b h l, Sh ((B b (i b)).r1 h l) (us b * z0 / 2)
  d : ∀ b v j, Sh ((B b v).dA j) (zr / 2) ∧ Sh ((B b v).dB j) (zr / 2) ∧ Sh ((B b v).dS j) (zr / 2)
  r : ∀ b v, Sh (B b v).rA (zd / 2) ∧ Sh (B b v).rB (zd / 2) ∧ Sh (B b v).rS (zd / 2)
  hM : ∀ b, Sh (rM b) (zm / 2)
  hD : ∀ b j, tb j ≠ tI b → (B b (i b)).D j = 0
  hF : ∀ θ, ∑ b with tI b = θ, ∑ j with tb j = θ, sq ((B b (i b)).D j) ≤ bD

instance : Nonempty (Fin (N m)) := ⟨⟨0, Npos⟩⟩
section
variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {B : I → ℕ → Blk (Rg m ℝ) ρ ι (Fin 2)} {i : I → ℕ} {rM : I → Rg m ℝ} {tb : ρ → Θ} {tI : I → Θ}
  {us : I → ℝ} {K Kw z z0 zr zd zm bD : ℝ} (H : Ranges B i rM tb tI us K Kw z z0 zr zd zm bD) {T : ℕ} (hT : T ≤ 2 ^ m)
include H hT
omit H in
theorem hatT (j) (y : Rg m ℝ) (d : ℕ) : ∑ p ∈ univ ×ˢ range T, ‖emb j ((au m ℝ).at p.1 (p.2 + d) y)‖ ^ 2 ≤ nsq emb y := by
  have := reidx (K := ℝ) (fun a => ‖vl y a‖ ^ 2) (val_per y) ((odd_two_mul_add_one (j : ℕ)).mul (Odd.pow (n := d) (by decide : Odd 5)))
  rw [nsq_val, ← this, show (au m ℝ).T + 1 = 2 ^ m from Nat.sub_add_cancel Nat.one_le_two_pow]
  refine le_of_eq_of_le (sum_congr rfl fun p _ => ?_) (sum_le_sum_of_subset_of_nonneg
    (product_subset_product_right (range_subset_range.2 hT)) fun _ _ _ => sq_nonneg _)
  rw [emb_at]; congr 3; simp only [ex]; ring
theorem Ranges.hyp : let a := N m / Real.pi + 1 / 2
    Hyp emb (auT m ℝ T) B i rM tb tI (fun b => us b ^ 2) K Kw (N m ^ 2 * z ^ 2 / 4) (N m ^ 2 * z0 ^ 2 / 4) (a * zr) (a * zd) (a * zm) bD :=
  ⟨nsq_tau, (hatT hT · · 0), (hatT hT · · 1), ⟨H.pos.1, by positivity, by positivity, mul_nonneg (by positivity) H.pos.2.2.1, H.pos.2.2.2⟩, H.hK, H.hKw,
   fun b => ⟨fun h l j => (H.d1 b h l j).nsq.trans_eq (by ring), fun h l => (H.r1 b h l).nsq.trans_eq (by ring)⟩,
   fun b v => ⟨fun ω j => (H.d b v j).1.root ω, fun ω j => (H.d b v j).2.1.root ω, fun ω j => (H.d b v j).2.2.root ω,
     (H.r b v).1.root, (H.r b v).2.1.root, (H.r b v).2.2.root⟩, fun b => (H.hM b).root, H.hD, fun θ => by
     simp only [parseval, ← mul_sum, Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (H.hF θ) (Nat.cast_nonneg _)⟩

omit H in
theorem two_T : (2 * (auT m ℝ T).T : ℝ) ≤ N m := by
  have : 2 * (auT m ℝ T).T ≤ N m := by simp only [auT, N, pow_succ]; omega
  exact_mod_cast this
theorem Ranges.sqrtE : √(2 * (auT m ℝ T).T * (N m ^ 2 * z0 ^ 2 / 4)) ≤ z0 * (N m * √(N m)) / 2 := by
  have := H.pos.2.1
  refine Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_right (two_T hT) (by positivity)).trans_eq ?_⟩
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- The beta^2 (a = n/pi + 1/2, tau = card of key-1 digits, G = K/k + V groups). -/
def beta2 (n τ K Kw G z z0 zr zd zm bD : ℝ) : ℝ := let a := n / Real.pi + 1 / 2
  bD + Kw * τ * z ^ 2 * n ^ 3 / 4 + 8 * K * (a * zr) ^ 2 + (√Kw * z0 * (n * √n) / 2 + 2 * a * zd * √K + a * √(K * zd ^ 2 + G * zm ^ 2)) ^ 2

/-- Norm, hop of s, in coefficient norms, for all real x' = (row errors, key-1 and key-2 errors, s). -/
theorem Ranges.norm_s (u : I → ℕ) {G : ℝ} (hG : #{b | u b = 0} ≤ G) (s : Rg m ℝ) (e1 : ρ → ℝ) (e2 : ι → Rg m ℝ) (e3 : Fin 2 → Rg m ℝ) :
    ∑ b, sq (M (auT m ℝ T) (B b) (i b) (u b) (fun j => cst (e1 j), e2, e3, 0, 0) + E (auT m ℝ T) (B b) (rM b) (i b) (u b) (Pi.single 0 s)) ≤
      beta2 (N m) (Fintype.card ι) K Kw G z z0 zr zd zm bD * (∑ j, e1 j ^ 2 + ∑ j, sq (e2 j) + ∑ j, sq (e3 j) + sq s) := by
  have h := (H.hyp hT).norm_s u hG (Pi.single 0 s) (fun v hv => by simp [hv]) (fun j => cst (e1 j)) e2 e3 (by simp [emb])
  have ps (y : Rg m ℝ) : BuildRelation.nsq emb y = N m * sq y := parseval y
  have s0 (y : Rg m ℝ) : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
  simp only [ps, sq_cst, ← mul_sum, ← mul_add, Pi.single_eq_same, Fintype.card_fin] at h
  rw [mul_left_comm] at h
  refine (le_of_mul_le_mul_left h (by positivity)).trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (add_nonneg (add_nonneg (by positivity) (sum_nonneg fun _ _ => s0 _)) (sum_nonneg fun _ _ => s0 _)) (s0 _)))
  obtain ⟨p1, p2, p3, p4⟩ := H.pos
  have e : √(K * ((N m / Real.pi + 1 / 2) * zd) ^ 2 + G * ((N m / Real.pi + 1 / 2) * zm) ^ 2) =
      (N m / Real.pi + 1 / 2) * √(K * zd ^ 2 + G * zm ^ 2) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ N m / Real.pi + 1 / 2 by positivity), ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    congr 1; ring
  rw [e, beta2]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) (le_of_eq (by push_cast; ring))) (pow_le_pow_left₀ (by positivity) ?_ 2)
  · calc _ ≤ Kw * (Fintype.card ι * N m * (N m ^ 2 * z ^ 2 / 4)) := by gcongr; exact two_T hT
      _ = _ := by ring
  · nlinarith [mul_le_mul_of_nonneg_left (H.sqrtE hT) (Real.sqrt_nonneg Kw)]

/-- The hop of S_j, j >= 1, has the same bound. -/
theorem Ranges.norm_S (u : I → ℕ) (j : ℕ) {G : ℝ} (hG : #{b | u b = j + 1} ≤ G) (s : Rg m ℝ) (es ez : Fin 2 → Rg m ℝ) :
    ∑ b, sq (M (auT m ℝ T) (B b) (i b) (u b) (0, 0, 0, Pi.single (j+1) es, Pi.single (j+1) ez)
        + E (auT m ℝ T) (B b) (rM b) (i b) (u b) (Pi.single (j+1) s)) ≤
      beta2 (N m) (Fintype.card ι) K Kw G z z0 zr zd zm bD * (∑ c, sq (es c) + ∑ c, sq (ez c) + sq s) := by
  have h := (H.hyp hT).norm_S u j hG (Pi.single (j+1) s) (fun v hv => by simp [hv]) es ez
  have ps (y : Rg m ℝ) : BuildRelation.nsq emb y = N m * sq y := parseval y
  have s0 (y : Rg m ℝ) : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
  simp only [ps, ← mul_sum, ← mul_add, Pi.single_eq_same, Fintype.card_fin] at h
  rw [mul_left_comm] at h
  refine (le_of_mul_le_mul_left h (by positivity)).trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (add_nonneg (sum_nonneg fun _ _ => s0 _) (sum_nonneg fun _ _ => s0 _)) (s0 _)))
  obtain ⟨p1, p2, p3, p4⟩ := H.pos
  have K0 := (H.hyp hT).K0
  have G0 : 0 ≤ G := (Nat.cast_nonneg _).trans hG
  rw [beta2]
  set a := N m / Real.pi + 1 / 2
  have a0 : 0 ≤ a := by positivity
  have : (a * √(K * zd ^ 2 + G * zm ^ 2)) ^ 2 ≤ (√Kw * z0 * (N m * √(N m)) / 2 + 2 * a * zd * √K + a * √(K * zd ^ 2 + G * zm ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at this
  have : 0 ≤ Kw * Fintype.card ι * z ^ 2 * (N m : ℝ) ^ 3 / 4 := by positivity
  have : 0 ≤ K * (a * zr) ^ 2 := by positivity
  push_cast at *; nlinarith
end
/-- The closed form of beta2 at the ranges of the 53-bit modulus. -/
theorem beta_closed53 (n K G bD : ℝ) : let a := n / Real.pi + 1 / 2
    beta2 n 5 K K G (2 ^ 8) (2 ^ 13) (2 ^ 17) (2 ^ 19) (2 ^ 22) bD = bD + 5 * 2 ^ 14 * K * n ^ 3 + 2 ^ 37 * K * a ^ 2
      + (2 ^ 12 * (n * √n) * √K + 2 ^ 20 * a * √K + a * √(2 ^ 38 * K + 2 ^ 44 * G)) ^ 2 := by
  intro a
  rw [beta2, show K * (2 ^ 19) ^ 2 + G * (2 ^ 22) ^ 2 = 2 ^ 38 * K + 2 ^ 44 * G by ring]; ring

/-! Every table has a build in range: q <= 2^(50 + e), e = 0 or 3. -/
def g1 (e : ℕ) : Fin 5 → ℤ := fun j => 2 ^ (10 + e + 8 * j.val)
def g2 (e : ℕ) : Fin 2 → ℤ := ![2 ^ (16 + e), 2 ^ (33 + e)]
theorem digits1 {q e : ℕ} [NeZero q] (he : e = 0 ∨ e = 3) (hq : q ≤ 2 ^ (50 + e)) (z : ZMod q) :
    ∃ (d : Fin 5 → ℤ) (r : ℤ), (∀ j, |d j| ≤ 2 ^ 7) ∧ |r| ≤ 2 ^ (9 + e) ∧ z = ((r + ∑ j, g1 e j * d j : ℤ) : ZMod q) := by
  obtain ⟨y, hy, h⟩ : ∃ y : ℕ, y < 2 ^ (50 + e) ∧ (y : ZMod q) = z + 565157600297472 * 2 ^ e :=
    ⟨_, (ZMod.val_lt _).trans_le hq, ZMod.natCast_zmod_val _⟩
  refine ⟨fun j => (y : ℤ) / g1 e j % 256 - 128, (y : ℤ) % 2 ^ (10 + e) - 2 ^ (9 + e), fun j => by rw [abs_le]; dsimp only; omega,
    by rw [abs_le]; rcases he with rfl | rfl <;> omega, ?_⟩
  rw [show (y : ℤ) % 2 ^ (10 + e) - 2 ^ (9 + e) + ∑ j : Fin 5, g1 e j * ((y : ℤ) / g1 e j % 256 - 128) = y - 565157600297472 * 2 ^ e by
    rcases he with rfl | rfl <;> simp [g1, Fin.sum_univ_five] <;> omega]
  push_cast; rw [h]; ring
theorem digits2 {q e : ℕ} [NeZero q] (he : e = 0 ∨ e = 3) (hq : q ≤ 2 ^ (50 + e)) (z : ZMod q) :
    ∃ (d : Fin 2 → ℤ) (r : ℤ), (∀ j, |d j| ≤ 2 ^ 16) ∧ |r| ≤ 2 ^ (15 + e) ∧ z = ((r + ∑ j, g2 e j * d j : ℤ) : ZMod q) := by
  obtain ⟨y, hy, h⟩ : ∃ y : ℕ, y < 2 ^ (50 + e) ∧ (y : ZMod q) = z + 562954248421376 * 2 ^ e :=
    ⟨_, (ZMod.val_lt _).trans_le hq, ZMod.natCast_zmod_val _⟩
  refine ⟨![(y : ℤ) / 2 ^ (16 + e) % 2 ^ 17 - 2 ^ 16, (y : ℤ) / 2 ^ (33 + e) - 2 ^ 16], (y : ℤ) % 2 ^ (16 + e) - 2 ^ (15 + e), ?_,
    by rw [abs_le]; rcases he with rfl | rfl <;> omega, ?_⟩
  · simp only [Fin.forall_fin_two, abs_le, cons_val_zero, cons_val_one]; rcases he with rfl | rfl <;> omega
  rw [show (y : ℤ) % 2 ^ (16 + e) - 2 ^ (15 + e) + ∑ j : Fin 2, g2 e j * ![(y : ℤ) / 2 ^ (16 + e) % 2 ^ 17 - 2 ^ 16, (y : ℤ) / 2 ^ (33 + e) - 2 ^ 16] j
      = y - 562954248421376 * 2 ^ e by rcases he with rfl | rfl <;> simp [g2] <;> omega]
  push_cast; rw [h]; ring

def ShZ (z : Rg m ℤ) (b : ℤ) : Prop := ∀ i, |co z i| ≤ b
theorem ShZ.toR {z : Rg m ℤ} {b : ℤ} (h : ShZ z b) : Sh (toR z) b := fun i => by rw [co_red, eq_intCast]; exact_mod_cast h i
theorem ring_digits {q : ℕ} {g : ι → ℤ} {bd br : ℤ} (h : ∀ z : ZMod q, ∃ (d : ι → ℤ) (r : ℤ), (∀ j, |d j| ≤ bd) ∧ |r| ≤ br ∧
    z = ((r + ∑ j, g j * d j : ℤ) : ZMod q)) (z : Rg m (ZMod q)) :
    ∃ d r, ((∀ j, ∃ y, ShZ y bd ∧ d j = modq q y) ∧ ∃ y, ShZ y br ∧ r = modq q y) ∧ z = r + gad g d := by
  choose d r h1 h2 h3 using h
  refine ⟨fun j => modq q (mk fun i => d (co z i) j), modq q (mk fun i => r (co z i)),
    ⟨fun j => ⟨_, fun i => by rw [co_mk]; exact h1 .., rfl⟩, _, fun i => by rw [co_mk]; exact h2 _, rfl⟩, ?_⟩
  rw [← mk_co z, ← mk_co (_ + _)]; congr 1; funext i
  simp only [co_add, gad, co_sum, ← map_intCast (cst (m := m) (K := ZMod q)), co_cst_mul, co_red, co_mk]
  simpa using h3 (co z i)

/-- For every q <= 2^(50 + e), masks and table there is an integer build in Rel with these ranges. -/
theorem build_int {q e : ℕ} [NeZero q] (he : e = 0 ∨ e = 3) (hq : q ≤ 2 ^ (50 + e)) (P : Par (Rg m (ZMod q)) ρ (Fin 5) (Fin 2))
    (h1 : P.g1 = g1 e) (h2 : P.g2 = g2 e)
    (D : ℕ → ρ → Rg m ℤ) (last : ℕ) : ∃ (B : ℕ → Blk (Rg m ℤ) ρ (Fin 5) (Fin 2)) (al : _) (c' c : _),
      Rel (au m _) P (fun j => (B j).map (modq q)) last al c' c ∧ ∀ v, (B v).D = D v ∧
        (∀ h l, (∀ j, ShZ ((B v).d1 h l j) (2 ^ 7)) ∧ ShZ ((B v).r1 h l) (2 ^ (9 + e))) ∧
        (∀ j, ShZ ((B v).dA j) (2 ^ 16) ∧ ShZ ((B v).dB j) (2 ^ 16) ∧ ShZ ((B v).dS j) (2 ^ 16)) ∧
        ShZ (B v).rA (2 ^ (15 + e)) ∧ ShZ (B v).rB (2 ^ (15 + e)) ∧ ShZ (B v).rS (2 ^ (15 + e)) := by
  have z0 (b : ℤ) (hb : 0 ≤ b) : ∃ y : Rg m ℤ, ShZ y b ∧ 0 = modq q y := ⟨0, fun i => by simpa [co] using hb, (map_zero _).symm⟩
  obtain ⟨B, al, c', c, R, -, h⟩ := build (au m _) P (fun v j => modq q (D v j)) _ _ (h1 ▸ ring_digits (digits1 he hq))
    (h2 ▸ ring_digits (digits2 he hq)) ⟨fun _ => z0 _ (by norm_num), z0 _ (by positivity)⟩ last
  choose hD hc hA hB hS using h
  choose d1 a1 b1 using fun v h l => (hc v h l).1
  choose r1 a2 b2 using fun v h l => (hc v h l).2
  choose dA a3 b3 using fun v => (hA v).1
  choose rA a4 b4 using fun v => (hA v).2
  choose dB a5 b5 using fun v => (hB v).1
  choose rB a6 b6 using fun v => (hB v).2
  choose dS a7 b7 using fun v => (hS v).1
  choose rS a8 b8 using fun v => (hS v).2
  refine ⟨fun v => ⟨D v, d1 v, r1 v, dA v, dB v, dS v, rA v, rB v, rS v⟩, al, c', c, ?_,
    fun v => ⟨rfl, fun h l => ⟨a1 v h l, a2 v h l⟩, fun j => ⟨a3 v j, a5 v j, a7 v j⟩, a4 v, a6 v, a8 v⟩⟩
  convert R using 2 with v
  simp only [Blk.map, ← hD, ← b1, ← b2, ← b3, ← b4, ← b5, ← b6, ← b7, ← b8]
end
end LookupBox.BuildRelation

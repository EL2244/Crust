import Common.Ladder.Proof.Ring
import Common.Tools.Norm
import Whiteout.Proof.Base.CertificateA
import Whiteout.Proof.Base.CertificateB
import Whiteout.Proof.Base.Ring
import Whiteout.Proof.General.CertificateA
import Whiteout.Proof.General.CertificateB
import Whiteout.Proof.General.Slots
import Whiteout.Proof.General.Widths
import Whiteout.Proof.Vectors
/-! # Whiteout as a case of the general scheme -/

section
noncomputable section
namespace Whiteout
open Common Classical Finset Function MeasureTheory
open scoped Matrix ENNReal

theorem drop_eq (P : Params) (k : ℕ) : P.dropped k = Base.Good.nuD P.σ₂ k := by
  unfold Params.dropped Base.Good.nuD Base.Good.rv; simp only [mul_one]

theorem hide₁_eq (P : Params) (k : ℕ) : P.hide₁ k = Base.Good.hide1 P.σ₁ 1 k := rfl

theorem hide₂_eq (P : Params) (k : ℕ) : P.hide₂ k = Base.Good.hide2 P.σ₂ 1 k := by
  unfold Params.hide₂ Base.Good.hide2; rw [drop_eq]; rfl

theorem dilution_eq (P : Params) (k : ℕ) : P.dilution k = Base.Good.dil P.σ₁ P.σ₂ 1 k := by
  unfold Params.dilution Base.Good.dil Base.Good.divCeil
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div, hide₁_eq, hide₂_eq]

/-- The two widths at which the matrix must smooth, with all that the proof needs of a parameter set. -/
structure Facts (P : Params) where
  (v1 v2 u1 u2 : ℝ)
  pos : 0 < v1 ∧ 0 < v2 ∧ 0 < u1 ∧ 0 < u2
  smooth : Smoothing.avgBound (Smoothing.th (Smoothing.dualVar v1)) (Smoothing.th (Smoothing.dualVar v2)) ≤ 1 / 2 ^ 440
  defer : Smoothing.avgBound (Smoothing.th (Smoothing.dualVar u1)) (Smoothing.th (Smoothing.dualVar u2)) ≤ 1 / 2 ^ 440
  valid : ∀ k ≤ P.maxParties, 0 < k → Base.Good.Valid P.σ₁ P.σ₂ 1 k
  cls : ∀ k ≤ P.maxParties, 0 < k → Base.Good.ClassOK P.σ₁ P.σ₂ 1 k v1 v2
  half : ∀ k ≤ P.maxParties, 0 < k → ∀ i, Base.Good.widths u1 u2 i ≤ Base.Good.sbOf P.σ₁ P.σ₂ 1 k i / √2
  nums : 0 < P.σ₁ ∧ 0 < P.σ₂ ∧ 0 < P.π₂ ∧ 0 < P.budget ∧ P.maxParties ≤ 157 ∧ 5292 * P.maxParties ≤ 49 * P.budget
  room : 9 * (64 ^ 2 * (49 * P.budget) + P.σ₁ ^ 2) ≤ 64 ^ 4 * (49 * P.budget) ∧
    9 * (P.π₂ ^ 2 * (49 * P.budget) + P.σ₂ ^ 2) ≤ P.π₂ ^ 4 * (49 * P.budget)

theorem valid_wide : ∀ k ≤ 157, 0 < k → Base.Good.Valid 124000 24500 1 k := by decide +kernel

theorem valid_narrow : ∀ k ≤ 132, 0 < k → Base.Good.Valid 117000 22000 1 k := by decide +kernel

/-- The facts for the first set. -/
def factsWide : Facts wide where
  v1 := 120500 ^ 2 * (9 / 10) / 256
  v2 := 23900 ^ 2 * (9 / 10) / 256
  u1 := 48804521
  u2 := 1898144
  pos := by norm_num
  smooth := Base.Good.num_rowsA
  defer := General.Good.num_rowsA
  valid := valid_wide
  cls k hk h0 := Base.Good.class_rowsA (by norm_num) (hk.trans (by decide)) (valid_wide k hk h0)
  half k hk h0 := General.Good.half_rowsA (by norm_num) h0 hk
  nums := by decide
  room := by decide

/-- The facts for the second set. -/
def factsNarrow : Facts narrow where
  v1 := 113400 ^ 2 * (9 / 10) / 224
  v2 := 21450 ^ 2 * (9 / 10) / 224
  u1 := 51657650
  u2 := 1819369
  pos := by norm_num
  smooth := Base.Good.num_rowsB
  defer := General.Good.num_rowsB
  valid := valid_narrow
  cls k hk h0 := Base.Good.class_rowsB (by norm_num) (hk.trans (by decide)) (valid_narrow k hk h0)
  half k hk h0 := General.Good.half_rowsB (by norm_num) h0 hk
  nums := by decide
  room := by decide

/-- The facts for the third set. -/
def factsFrugal : Facts frugal := { factsNarrow with nums := by decide, room := by decide }

/-- The facts for a valid set. -/
def facts {P : Params} (h : P ∈ [wide, narrow, frugal]) : Facts P :=
  Classical.choice <| by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨factsWide⟩, ⟨factsNarrow⟩, ⟨factsFrugal⟩]

instance (N : ℕ) [NeZero N] : Nonempty (Class N) := ⟨⟨1, mem_Icc.2 ⟨le_rfl, NeZero.one_le⟩⟩⟩

/-- The types of Whiteout. -/
abbrev ty (N : ℕ) [NeZero N] : General.Ty where
  κ := Base.Ring.Ix
  F := Fq
  V := Vec 5 Fq
  G := Vec 6 Fq
  Pa := Fin N
  Wh := Class N × Opening
  Cm := Seed
  CT := Seed
  W1 := Vec 6 (ZMod 16)
  Msg := Dig
  Ch := Base.Ring.Chal
  Sig := Seed × Vec 5 Fq × Vec 6 Bool
  Kc := Class N
  Salt := Fin 16 → Fin 256
  K2 := 256

variable {N : ℕ} [NeZero N] {S : Setting N} (hS : S.Valid) {R : Rule N} (hR : R.Valid) (A : Mat)

omit [NeZero N] in
theorem cls_le (hS : S.Valid) (k : Class N) : (k : ℕ) ≤ S.P.maxParties ∧ 0 < (k : ℕ) :=
  ⟨(mem_Icc.1 k.2).2.trans hS.2.2.2.1, (mem_Icc.1 k.2).1⟩

omit [NeZero N] in
theorem cls_valid (hS : S.Valid) (k : Class N) : Base.Good.Valid S.P.σ₁ S.P.σ₂ 1 k :=
  (facts hS.1).valid k (cls_le hS k).1 (cls_le hS k).2

omit [NeZero N] in
theorem var_pos (hS : S.Valid) (k : Class N) : 0 < √(S.P.hide₁ k : ℝ) ∧ 0 < √(S.P.hide₂ k : ℝ) := by
  obtain ⟨a, b, -⟩ := cls_valid hS k
  rw [hide₁_eq, hide₂_eq]
  exact ⟨Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega)), Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))⟩

omit [NeZero N] in
theorem lt_q (hS : S.Valid) : N < 8380417 := by have := (facts hS.1).nums; have := hS.2.2.2.1; omega

theorem toPair_add (x y : Base.Ring.Ix → ℤ) : toPair (x + y) = toPair x + toPair y := rfl

/-- The map `[A | I]` on indexed vectors. -/
def abar : (Base.Ring.Ix → ℤ) →+ Vec 6 Fq := .mk' (fun x => image A (toPair x)) fun x y => by rw [toPair_add, Ladder.image_add]

/-- The first five polynomials modulo `q`. -/
def proj : (Base.Ring.Ix → ℤ) →+ Vec 5 Fq := .mk' (fun x => modq (toPair x).1) fun x y => by
  rw [toPair_add, Prod.fst_add, Ladder.modq_add]

/-- The product with a challenge, on responses. -/
def timesV (c : Fin 256 → ℤ) : Vec 5 Fq →ₗ[Fq] Vec 5 Fq where
  toFun := scale c
  map_add' := Ladder.scale_add c
  map_smul' a v := by
    funext i
    simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

/-- The product with a challenge, on commitments. -/
def timesG (c : Fin 256 → ℤ) : Vec 6 Fq →+ Vec 6 Fq := .mk' (scale c) (Ladder.scale_add c)

/-- A rotation of responses. -/
def turnV (g : ZMod 512) : Vec 5 Fq →+ Vec 5 Fq := .mk' (rot g) (Ladder.scale_add _)

/-- A rotation of commitments. -/
def turnG (g : ZMod 512) : Vec 6 Fq ≃+ Vec 6 Fq where
  toFun := rot g
  invFun v := flat ((Base.Ring.rotG (signed g)).symm (unflat v))
  left_inv v := by
    conv_lhs => rw [← flat_unflat v, rot_flatG]
    simp only [unflat_flat, AddEquiv.symm_apply_apply, flat_unflat]
  right_inv v := by rw [rot_flatG, AddEquiv.apply_symm_apply, flat_unflat]
  map_add' := Ladder.scale_add _

theorem abar_eq (x : Base.Ring.Ix → ℤ) : abar A x = flat (Base.Ring.AbarOf A x) := image_toPair A x

theorem proj_mul (c : Fin 256 → ℤ) (x : Base.Ring.Ix → ℤ) : proj (Base.Ring.mulZ c *ᵥ x) = scale c (proj x) := by
  change modq (toPair _).1 = scale c (modq (toPair x).1)
  rw [modq_toPair, modq_toPair, scale_mulV, Base.Ring.pr_mul]

theorem abar_mul (c : Fin 256 → ℤ) (x : Base.Ring.Ix → ℤ) : abar A (Base.Ring.mulZ c *ᵥ x) = scale c (abar A x) := by
  rw [abar_eq, abar_eq, scale_mulG, Base.Ring.Abar_mul]

theorem proj_rot (g : ZMod 512) (x : Base.Ring.Ix → ℤ) : proj (Base.Ring.rotZ (signed g) x) = rot g (proj x) := by
  rw [Base.Ring.rotZ_apply, proj_mul, rot, mono_signed]

theorem abar_rot (g : ZMod 512) (x : Base.Ring.Ix → ℤ) : abar A (Base.Ring.rotZ (signed g) x) = rot g (abar A x) := by
  rw [Base.Ring.rotZ_apply, abar_mul, rot, mono_signed]

/-- Entries of the general ledger as entries of Whiteout's. The general game has a fourth kind, which never arises here. -/
def entry : General.Entry Base.Ring.Chal → Entry
  | .none => .none | .reserved => .reserved | .settled c => .settled c.1 | .flat => .settled (Pi.single 0 256)

attribute [local irreducible] Ball in
omit [NeZero N] in
theorem ball_challenge (hR : R.Valid) (x : Seed) : Base.Rounding.IsChallenge (R.ball x) := by
  obtain ⟨h, -⟩ := hR
  exact isChallenge_of (c := R.ball x) (h x)

/-- Whiteout for the matrix `A`. -/
def par : General.Par (ty N) where
  Abar := abar A
  pr := proj
  Cz c := Base.Ring.mulZ c.1
  cV c := timesV c.1
  cG c := timesG c.1
  pr_C c x := proj_mul c.1 x
  Abar_C c x := abar_mul A c.1 x
  SIB x := ⟨R.ball x, ball_challenge hR x⟩
  Dm k g := Base.Ring.Dpmf (General.Slots.rt g * √(S.P.hide₁ k)) (General.Slots.rt g * √(S.P.hide₂ k)) (mul_pos (General.Slots.rt_pos g) (var_pos hS k).1)
    (mul_pos (General.Slots.rt_pos g) (var_pos hS k).2)
  Dk := Base.Ring.Dpmf 64 S.P.π₂ (by norm_num) (Nat.cast_pos.2 (facts hS.1).nums.2.2.1)
  γ s i := ⟨Base.Ring.rotZ (signed (R.spin s i)), turnV (R.spin s i), turnG (R.spin s i)⟩
  γ_pr _ _ x := proj_rot _ x
  γ_Abar _ _ x := abar_rot A _ x
  γ_law _ _ _ _ := Base.Ring.rot_law _ _ _ _ _
  Trunc k w := (k, S.cut k w)
  cls := Prod.fst
  cls_Trunc _ _ := rfl
  Lift o := S.lift o.1 o.2
  List := R.candidates
  Pick s t w c := R.pick s t w fun j => (c j).1
  sel _ _ := True
  pick_flat _ h := absurd trivial h
  δ _ := 0
  d := S.T - 1
  f := S.f
  f_le := by have := hS.2.1; omega
  allowed k m := S.T ≤ m ∧ m ≤ k
  allowed_ge _ _ h := by have := hS.2.1; omega
  pt := place
  pt_inj := Base.Ring.ptOf_inj (lt_q hS)
  pt_ne := Base.Ring.ptOf_ne (lt_q hS)
  C := S.corrupt
  card_C := hS.2.2.2.2.1
  k := R.known
  ok e s := S.Room (fun s' => entry (e s')) s
  normOK _ x := size (centred x.2.1) < 524288 - 196
  w1Of t x := recomputed A R t x
  ctOf x := x.1

/-- The ledger in real numbers. The slack fills the total up to the budget. -/
def led : General.Led (par hS hR A) where
  Slot := Fin 128
  spec c j := Base.Ring.specAt c.1 (Base.Ring.zz j)
  s0 := Base.Ring.blk S.P.σ₁ S.P.σ₂
  dil k := Base.Good.wt S.P.σ₁ S.P.σ₂ 1 k
  Bc := 392
  FL := 65536
  Bsig := General.Good.bsig N S.f N S.P.budget
  wS := General.Good.wS N N
  wF := 1 / 19720
  x := 1
  slack := 49 * S.P.budget - ((N : ℝ) - S.f) * General.Good.bsig N S.f N S.P.budget - 9 * (General.Good.wS N N * 392)

/-- The width of the one noisy copy of the key. -/
def copy (P : Params) : Base.Ring.Ix → ℝ := fun i => Base.Ring.blk P.σ₁ P.σ₂ i / √(49 * P.budget)

/-- The widths of Whiteout. -/
def wid : General.Wid (ty N) where
  α := 3
  sb k := Base.Ring.blk √(S.P.hide₁ k) √(S.P.hide₂ k)
  pi := Base.Ring.blk 64 S.P.π₂
  a := Base.Ring.blk S.P.left₁ S.P.left₂
  sm i := √(Base.Ring.blk 64 S.P.π₂ i ^ 4 / (Base.Ring.blk 64 S.P.π₂ i ^ 2 + copy S.P i ^ 2))
  nL := 1
  sL _ := Base.Good.widths (facts hS.1).v1 (facts hS.1).v2
  ε := 1 / 2 ^ 240

end Whiteout
end
end

section
noncomputable section
namespace Whiteout
open Common Classical Finset Function
open scoped ENNReal
variable {N : ℕ} [NeZero N] {R : Rule N} (A : Mat)

/-- Whiteout's queries as those of the general game. -/
def toQry : Query N → General.Qry (ty N)
  | .hashG i k o => .hcm i (k, o) | .hashH p => .h p | .commit i k => .s1 i k | .reveal i s => .s2 i s
  | .respond i s o => .s3 i s fun j => (s.cls, o j) | .expire i s => .ex i s

/-- The map back. -/
def ofQry : General.Qry (ty N) → Query N
  | .hcm i o => .hashG i o.1 o.2 | .h p => .hashH p | .s1 i k => .commit i k | .s2 i s => .reveal i s
  | .s3 i s o => .respond i s fun j => (o j).2 | .ex i s => .expire i s

/-- Replies of the general game as Whiteout's. -/
def ofRsp : General.Rsp (ty N) → Reply
  | .bot => .refusal | .cm x => .digest x | .ct x => .digest x | .wh o => .opening o.2 | .z x => .response x

/-- The log that the adversary reads. -/
def logOf (h : General.Hist (ty N)) : Log N := h.map (Prod.map ofQry ofRsp)

/-- The adversary in the general game. It makes its `n` queries, and then the verifier's query for its forgery. -/
def lifted (R : Rule N) (B : Adversary N) (n : ℕ) : General.Adv (ty N) where
  next v := if v.2.length < n then toQry (B.next v.1.1 v.1.2 (logOf v.2)) else
    let x := B.out v.1.1 v.1.2 (logOf v.2); .h (x.1, recomputed A R v.1.1 x.2)
  out v := B.out v.1.1 v.1.2 (logOf v.2.tail)

end Whiteout
end
end

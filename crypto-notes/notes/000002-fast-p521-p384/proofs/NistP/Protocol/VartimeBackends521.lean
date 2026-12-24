import NistP.Protocol.VartimeBackends384
import NistP.Models.Vartime.P521AdxOne
import NistP.Models.Vartime.P521Avx2Tables
import NistP.Models.Vartime.P521Ifma512Half
import NistP.Models.Vartime.P521Ifma512Net
import NistP.Models.Vartime.P521Ifma512HalfNet

/-!
# The functions for public inputs on P-521: 64-bit words, four lanes of doubles, eight IFMA lanes

As `NistP.Protocol.VartimeBackends384`; the other designs are in `NistP.Protocol.VartimeHalfOnly521`. The first sums
checked lists of steps; the other two recode by themselves, the second with odd numbers for the caller's points.
For the third the statement is about any routine whose results are those of steps that pass the checker of
`NistP.Models.Link`, and then about two models as functions that have such steps. The routine for
`a G + b P` with the larger table of `G` differs in the step for the comb only.

The statements here also hold for sums that always give up (`Z = 0`); `NistP.Protocol.RareAdx521` and `RareLanes521`
bound how often the first two do. No code is tied to these models here.
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Shell Api Models.Vartime

theorem publicApi521 {f g su} (hf : IsSum2 f) (hg : IsSum4 260 g) (hu : SoundSetup su)
    (sh : Shell P521) : PublicApi f g su sh :=
  publicApi (C := P521) hf ((by decide : 260 = halfBits P521.toParams) ▸ hg) hu sh

theorem isJac_of_rep {C : Curve} {P : C.Point} {X Y Z : C.F} (h : Rep.jac P X Y Z) : IsJac P X Y Z :=
  let ⟨x, y, a, hZ, eX, eY⟩ := h
  ⟨hZ, x, y, a, eX, eY⟩

theorem sgn_natAbs {C : Curve} (k : ℤ) (R : C.Point) : sgn (decide (k < 0)) • k.natAbs • R = k • R := by
  rw [← natCast_zsmul, smul_smul]
  congr 1
  unfold sgn; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

variable (hint : P521.S → Hint) (sh : Shell P521)

/-! ## 64-bit words -/

/-- At most 176 steps on 32 odd multiples of `P` and 128 of `G`. -/
def p521AdxOnePoint (recode : List ℤ → List PosStep) : Summer P521 260 :=
  .ofCoords [32, 0, 128, 0] 176 521 recode (fun p _ => P521Adx.sumOne p) (fun _ _ => rfl)
    fun h₀ _ hs => P521Adx.sumOne_correct h₀ (checkSteps.withH hs)

/-- At most 176 steps on 8 odd multiples of each of two points, 128 of `G` and 64 of `2^260 G`; steps
that share a position are added first. -/
def p521AdxTwoPoints (recode : List ℤ → List PosStep) : Summer P521 260 :=
  .ofCoords [8, 8, 128, 64] 176 521 recode (P521Adx.sumTwo true) (fun _ _ => rfl)
    P521Adx.sumTwo_correct

/-- STATUS: P-521, 64-bit words: for routines that return the results of the field-level models of the two
variable-time sums in any scale, or give up, with the stored constant tables,
the models of the seven functions for public inputs equal their specifications, for any recoders
and any proposals for short pairs, given complete sums and an inversion modulo `n`, ECDSA signatures
of `2 L` bytes and, for prepared points, a second point that is `2^260` times the first.

Remark: where the inversion that the model takes as a hint fails its check, it is done again exactly. -/
theorem p521Adx_publicApi (recode recode' : List ℤ → List PosStep) {f g}
    (hf : ∀ a b P, Refines (f a b P) ((p521AdxOnePoint recode).sum2 a b P))
    (hg : ∀ k₀ k₁ k₂ k₃ m P Q,
      Refines (g k₀ k₁ k₂ k₃ m P Q) ((p521AdxTwoPoints recode').sum4 k₀ k₁ k₂ k₃ m P Q)) :
    PublicApi f g (fun s e => plainSetup (hint e) s e) sh :=
  publicApi521 (isSum_of_refines (h := 0) |>.1 (Summer.isSum _).1 hf)
    (isSum_of_refines.2 (Summer.isSum _).2 hg) (soundSetup hint).1 sh

example (recode recode' : List ℤ → List PosStep) : PublicApi (p521AdxOnePoint recode).sum2
    (p521AdxTwoPoints recode').sum4 (fun s e => plainSetup (hint e) s e) sh :=
  p521Adx_publicApi hint sh recode recode' (fun _ _ _ => .refl _) fun _ _ _ _ _ _ _ => .refl _

/-! ## Four lanes of doubles -/

def p521Avx2Two (a b : P521.S) (P : P521.Point) : Fast P521 :=
  P521Avx2.coreMul2 (P521Avx2.fixed 0) a.val b.val (coords P)

def p521Avx2Four (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P521.Point) : Fast P521 :=
  if good then P521Avx2.coreHalf (P521Avx2.fixed 0) (P521Avx2.fixed 1)
    (fun i => ([k₀, k₁, k₂, k₃].getD i 0).natAbs) (fun i => [k₀, k₁, k₂, k₃].getD i 0 < 0)
    (coords P) (coords Q)
  else (0, 0, 0)

theorem p521Avx2_isSum2 : IsSum2 p521Avx2Two := fun a b _ hP hz => by
  have := P521Avx2.coreMul2_shipped (isAff_coords hP) (ZMod.val_lt a) (ZMod.val_lt b) hz
  rw [val_smul, val_smul] at this
  exact isJac_of_rep this

theorem p521Avx2_isSum4 : IsSum4 260 p521Avx2Four := fun k₀ k₁ k₂ k₃ good P Q hP hQ hz => by
  cases good
  · exact absurd rfl hz
  refine ⟨rfl, fun _ _ _ _ => ?_⟩
  simp only [p521Avx2Four, ite_true] at hz ⊢
  have := P521Avx2.coreHalf_shipped (isAff_coords hP) (isAff_coords hQ) _ _ hz
  simp only [List.getD_cons_zero, List.getD_cons_succ, sgn_natAbs] at this
  rw [add_zsmul, mul_zsmul, ← add_assoc]
  exact isJac_of_rep this

/-- STATUS: P-521, four lanes of doubles: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums and the
stored tables. -/
theorem p521Avx2_publicApi :
    PublicApi p521Avx2Two p521Avx2Four (fun s e => oddSetup (hint e) s e) sh :=
  publicApi521 p521Avx2_isSum2 p521Avx2_isSum4 (soundSetup hint).2 sh

/-! ## Eight IFMA lanes -/

/-- The first three elements. -/
def fastOf (l : List P521.F) : Fast P521 := (l.getD 0 0, l.getD 1 0, l.getD 2 0)

theorem val_of_lt {k : ℕ} (h : k < P521.n) : (k : P521.F).val = k :=
  ZMod.val_natCast_of_lt (h.trans P521.n_lt_p)

/-- The numbers for `G` are the halves of a number from 1 to `n - 1`. -/
def Halves (k₂ k₃ : ℤ) : Prop := (0 ≤ k₂ ∧ k₂ < 2 ^ 260) ∧ (0 ≤ k₃ ∧ k₃ < 2 ^ 261) ∧
  0 < k₂ + k₃ * 2 ^ 260 ∧ k₂ + k₃ * 2 ^ 260 < P521.n

instance (k₂ k₃ : ℤ) : Decidable (Halves k₂ k₃) := by unfold Halves; infer_instance

section
open P521Ifma512 Link Arith.Net

instance (k : ℕ) : Decidable (Short k) := by unfold Short; infer_instance

/-- A routine on field elements, called with the scalars and the coordinates. -/
def p521Ifma512Two (core : List P521.F → List P521.F) (a b : P521.S) (P : P521.Point) : Fast P521 :=
  fastOf (core [a.val, b.val, (coords P).1, (coords P).2])

/-- What the routine for half-size numbers gets: the words of `u` and `w`, `t`, and the points as
`(2 y, x)`. -/
def halfInput (u w t : ℕ) (p q : P521.F × P521.F) : List P521.F :=
  (List.range 10).map (fun i => (wordVal u w i : P521.F)) ++ [(t : P521.F), 2 * p.2, p.1, 2 * q.2, q.1]

/-- The tests, then the routine; the signs go into the points. -/
def p521Ifma512Four (core : List P521.F → List P521.F) (k₀ k₁ k₂ k₃ : ℤ) (good : Bool)
    (P Q : P521.Point) : Fast P521 :=
  let turn := fun (k : ℤ) (p : P521.F × P521.F) => (p.1, if k < 0 then -p.2 else p.2)
  if good ∧ Short k₀.natAbs ∧ Short k₁.natAbs ∧ Halves k₂ k₃ then
    fastOf (core (halfInput k₀.natAbs k₁.natAbs (k₂ + k₃ * 2 ^ 260).toNat (turn k₀ (coords P))
      (turn k₁ (coords Q))))
  else (0, 0, 0)

variable {code : Code} {R : ℕ → List P521.F → List P521.F → Prop} {core : List P521.F → List P521.F}

theorem p521Ifma512_isSum2 {s : Ids} (h : mul2Check s code = true) (he : code.extra = [])
    (hS : Mul2Stages s code R)
    (hc : ∀ a < P521.n, ∀ b < P521.n, ∀ x y, Rel R code.steps code.res [a, b, x, y] (core [a, b, x, y])) :
    IsSum2 (p521Ifma512Two core) := fun a b P hP hz => by
  have ha := val_of_lt (ZMod.val_lt a)
  have hb := val_of_lt (ZMod.val_lt b)
  have := mul2_sound h he hS rfl (hc _ (ZMod.val_lt a) _ (ZMod.val_lt b) _ _)
    (ha.trans_lt (ZMod.val_lt a)) (hb.trans_lt (ZMod.val_lt b)) (isAff_coords hP) hz
  simp only [List.getD_cons_zero, List.getD_cons_succ, ha, hb, val_smul] at this
  exact isJac_of_rep this

theorem p521Ifma512_isSum4 {s : HalfIds} (h : P521Ifma512.halfCheck s code = true) (he : code.extra = [])
    (hS : HalfStages s code R) (hc : ∀ u w, Short u → Short w → ∀ t < P521.n, 0 < t → ∀ p q,
      Rel R code.steps code.res (halfInput u w t p q) (core (halfInput u w t p q))) :
    IsSum4 260 (p521Ifma512Four core) := fun k₀ k₁ k₂ k₃ good P Q hP hQ hz => by
  simp only [p521Ifma512Four] at hz ⊢
  split at hz
  swap; · exact absurd rfl hz
  rename_i g
  rw [ite_eq_left g]
  obtain ⟨hg, h₀, h₁, -, -, h₂, h₃⟩ := g
  refine ⟨hg, fun _ _ _ _ => ?_⟩
  have turn (k : ℤ) {P : P521.Point} (hP : P ≠ 0) : IsAff (sgn (decide (k < 0)) • P) (coords P).1
      (if k < 0 then -(coords P).2 else (coords P).2) := by
    split <;> rename_i hk <;> simp only [hk, sgn, decide_true, decide_false, ite_true, neg_smul, one_smul,
      Bool.false_eq_true, ite_false]
    exacts [(isAff_coords hP).neg, isAff_coords hP]
  have ht : (k₂ + k₃ * 2 ^ 260).toNat < P521.n := by omega
  have := half_sound h he hS (hc _ _ h₀ h₁ _ ht (by omega) _ _) h₀ h₁ ((val_of_lt ht).trans_lt ht)
    (turn k₀ hP) (turn k₁ hQ) hz
  rw [val_of_lt ht, smul_comm k₀.natAbs, smul_comm k₁.natAbs, sgn_natAbs, sgn_natAbs, ← natCast_zsmul,
    Int.toNat_of_nonneg h₂.le, add_comm] at this
  exact isJac_of_rep this

/-- STATUS: P-521, eight IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, for any two routines whose results follow from lists of steps that
pass `mul2Check` and `halfCheck`, each step meeting its stated relation (the multiplication of `G` by
the comb is one such step). -/
theorem p521Ifma512_publicApi {s : Ids} (h : mul2Check s code = true) (he : code.extra = [])
    (hS : Mul2Stages s code R)
    (hc : ∀ a < P521.n, ∀ b < P521.n, ∀ x y, Rel R code.steps code.res [a, b, x, y] (core [a, b, x, y]))
    {s' : HalfIds} {code' : Code} {R' core'} (h' : P521Ifma512.halfCheck s' code' = true) (he' : code'.extra = [])
    (hS' : HalfStages s' code' R') (hc' : ∀ u w, Short u → Short w → ∀ t < P521.n, 0 < t → ∀ p q,
      Rel R' code'.steps code'.res (halfInput u w t p q) (core' (halfInput u w t p q))) :
    PublicApi (p521Ifma512Two core) (p521Ifma512Four core') (fun s e => oddSetup (hint e) s e) sh :=
  publicApi521 (p521Ifma512_isSum2 h he hS hc) (p521Ifma512_isSum4 h' he' hS' hc') (soundSetup hint).2 sh

for_replay p521Ifma512_publicApi

/-- STATUS: P-521, eight IFMA lanes: the models of the seven functions for public inputs equal their specifications, for any
proposals for short pairs and under the conditions of `publicApi` on complete sums, inversion,
signatures and prepared points, with the field-level models of the two variable-time sums, given a comb
whose eight partial sums for a multiple of `G` are right as far as their denominators are not zero.

Remark: the files of the two models have runs with `Z ≠ 0` (`witness`), with partial sums made for these
inputs only. -/
theorem p521Ifma512_publicApi_models (comb : ℕ → ℕ → P521.F)
    (hc : ∀ u < P521.n, Lanes (u • P521.G) ((List.range 32).map (comb u))) :
    PublicApi (p521Ifma512Two (evalNet (Model.stage comb) Model.mul2.steps Model.mul2.res))
      (p521Ifma512Four (evalNet (HalfModel.stage comb) HalfModel.half.steps HalfModel.half.res))
      (fun s e => oddSetup (hint e) s e) sh :=
  have h := Bool.and_eq_true_iff.1 Model.mul2_ok
  have h' := Bool.and_eq_true_iff.1 HalfModel.half_ok
  p521Ifma512_publicApi.replay hint sh h.1 rfl (Model.stages comb hc)
    (fun _ _ _ _ _ _ => rel_evalNet (Model.stage_width comb) h.2) h'.1 rfl (HalfModel.stages comb hc)
    fun _ _ _ _ _ _ _ _ _ => rel_evalNet (HalfModel.stage_width comb) h'.2

end

end NistP.Vartime

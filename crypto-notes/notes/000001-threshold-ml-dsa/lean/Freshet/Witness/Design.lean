import Freshet.Statement.Claims
import Freshet.Witness.Locks
import Freshet.Proof.RowsBudget
import Freshet.Proof.RowsImage
import ShortLived.Witness.Sure
/-! # The claims on the views at the design's size

The setting `design` has the sizes of the specification at 25 parties: `f = 8`, `ν = 5`, the locks over the field of `q^9`
elements at the points 1 to 25, tags of 10 bytes, the signer of the first row (`L = 1024`), and `2^20` keys, which serve
`2^30` views.

* `DesignValid`: the setting meets the premise `Valid` of the claims.
* `LossSmall`: there the loss of the locks lies between `Q/2^206` and `Q/2^205` for `Q ≤ 2^200` calls of `G`. It is at most
  `2^-77` at `2^128` calls and `2^-141` at `2^64` calls, and neither figure can be lowered by a bit.
* `DesignBound` and `DesignBoundNotarize`: the two forgery bounds with the figures of the row put in. They follow from
  `Unforgeable` and `UnforgeableNotarize`, whose other premises the row meets (`Witness.Rows`).
* `KnownKeyWins`, a control: the games can be won. If the honest lot of the key is 0, a forger wins the views game for sure
  with three calls of `H` and no vote, and the reduction carries the win to the core. So at this forger the term of the core
  is 1 while the loss of the locks is under `2^-180`.

`Witness.NoLock` holds the control that takes the locks away. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Witness.Design
open Common Freshet Freshet.Views Finset Function
open ShortLived (Signer toKey toSis keyFactor endFactor)
open Freshet.Locks.Witness (xDesign)

/-! ## The setting -/
/-- The field of the locks, with `q^9` elements. -/
abbrev F9 := GaloisField Common.q 9
/-- The design's row for `f ≤ 8`. -/
abbrev row : Rows.Row := Rows.rows.head (by decide)
/-- The view of a block: its first 8 bytes, high end first. -/
def viewOf (M : Bytes) : ℕ := (M.take 8).foldl (fun n b => 256 * n + b) 0
/-- 25 parties at the points `x`, the first 8 corrupt, with `U` keys and the signer `S`. -/
abbrev setting (U : ℕ) (S : Signer) (x : Fin 25 → F9) : Setting where
  N := 25
  f := 8
  U := U
  ν := 5
  C := univ.filter fun i : Fin 25 => (i : ℕ) < 8
  S := S
  F := F9
  x := x
  Tag := Fin 10 → Fin 256
  view := viewOf
  body := fun M => M
  block := fun _ M => M
  block_body := fun _ => rfl
/-- **The design at 25 parties**: the points 1 to 25, the first row and `2^20` keys. -/
abbrev design : Setting := setting (2 ^ 20) row.signer xDesign

/-- **The design's sizes meet the premise of the claims.** -/
def DesignValid : Prop := design.Valid

/-- **The loss of the locks is small at the design's size.** It is about `2^-206` a call of `G`: at most `2^-77` for `2^128`
calls and `2^64` requests for votes, and at most `2^-141` for `2^64` calls and `2^40` requests. The last two parts are
controls: one bit less fails. -/
def LossSmall : Prop :=
  (∀ Q : ℕ, Q ≤ 2 ^ 200 → (Q : ℝ) / 2 ^ 206 ≤ lockLoss design Q ∧ lockLoss design Q ≤ Q / 2 ^ 205) ∧
  (∀ qG qV : ℕ, qG ≤ 2 ^ 128 → qV ≤ 2 ^ 64 → lockLoss design (gCalls design qG qV) ≤ 1 / 2 ^ 77) ∧
  (∀ qG qV : ℕ, qG ≤ 2 ^ 64 → qV ≤ 2 ^ 40 → lockLoss design (gCalls design qG qV) ≤ 1 / 2 ^ 141) ∧
  1 / 2 ^ 78 < lockLoss design (gCalls design (2 ^ 128) 0) ∧ 1 / 2 ^ 142 < lockLoss design (gCalls design (2 ^ 64) 0)

/-- **The forgery bound in figures.** Take a forger with at most `2^128` calls of each hash and `2^64` requests for votes. If
each reduction that `Unforgeable` names, for each key and each guess of a slot, has advantage at most `εM` against
ML-DSA-65's MLWE and `εS` against its SelfTargetMSIS, the forger wins with fewer than 9 honest finalize votes with chance at
most `1.005 · 1025 · 2^20 (εM + εS) + 2^-129` plus `2^-205` a call of `G`. The factor is `2^30.01`. -/
def DesignBound : Prop := ∀ (o₀ : design.S.Off) (𝒜 : Adversary design) (qH qG qV : ℕ) (εM εS : ℝ),
  (∀ a, (𝒜 a).Calls Move.isH qH) → (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  qH ≤ 2 ^ 128 → qG ≤ 2 ^ 128 → qV ≤ 2 ^ 64 → 0 ≤ εM → 0 ≤ εS →
  (∀ κ < 2 ^ 20, ∀ guess, World.rom.mlwe65 (toKey row.widths (Core.embedWith o₀ guess (toCore κ 𝒜))) ≤ εM) →
  (∀ κ < 2 ^ 20, ∀ guess, World.rom.stmsis65 (toSis row.widths (Core.embedWith o₀ guess (toCore κ 𝒜))) ≤ εS) →
  chance design fewFinal 𝒜 ≤ 1.005 * 1025 * 2 ^ 20 * (εM + εS) + 1 / 2 ^ 129 + (qG + 58 * qV + 25 * 2 ^ 20) / 2 ^ 205

/-- **The weaker bound in figures**, for fewer than 9 honest notarize votes, which gives no finality. No slot is guessed,
so the factor is `1.004 · 2^20` and the statistical terms are under `2^-139`. -/
def DesignBoundNotarize : Prop := ∀ (o₀ : design.S.Off) (𝒜 : Adversary design) (qH qG qV : ℕ) (εM εS : ℝ),
  (∀ a, (𝒜 a).Calls Move.isH qH) → (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  qH ≤ 2 ^ 128 → qG ≤ 2 ^ 128 → qV ≤ 2 ^ 64 → 0 ≤ εM → 0 ≤ εS →
  (∀ κ < 2 ^ 20, World.rom.mlwe65 (toKey row.widths (Core.embed o₀ (toCore κ 𝒜))) ≤ εM) →
  (∀ κ < 2 ^ 20, World.rom.stmsis65 (toSis row.widths (Core.embed o₀ (toCore κ 𝒜))) ≤ εS) →
  chance design fewNotarize 𝒜 ≤ 1.004 * 2 ^ 20 * (εM + εS) + 1 / 2 ^ 139 + (qG + 58 * qV + 25 * 2 ^ 20) / 2 ^ 205

/-! ## The control: a known key -/
/-- The row's signer with the share 0. -/
abbrev known : Signer := { row.signer with share := .pure 0 }
/-- The design with that signer. -/
abbrev knownKey : Setting := setting (2 ^ 20) known xDesign
/-- A block of view 0. -/
def M0 : Bytes := List.replicate 8 0
/-- The forger fixes key 0 with no offset, so that the key vector is 0, and signs under it with `z = 0`. -/
def signAlone : Adversary knownKey := fun a => do
  let _ ← call (Move.key 0 0 0)
  let sig ← ShortLived.Witness.zeroSig (fun x => call (Move.hash x)) a (Core.formatted 0 M0)
  pure ⟨0, M0, 0, sig⟩
/-- **The games can be won, and the reduction carries the win.** The setting is valid. With three calls of `H`, none of `G`
and no vote, the forger wins the views game for sure under both rules of consent, and so does the reduction `toCore 0` in
the core. The loss of the locks plays no part. -/
def KnownKeyWins : Prop := knownKey.Valid ∧
  (∀ a, (signAlone a).Calls Move.isH 3 ∧ (signAlone a).Calls Move.isG 0 ∧ (signAlone a).Calls Move.isVote 0) ∧
  chance knownKey fewFinal signAlone = 1 ∧ chance knownKey fewNotarize signAlone = 1 ∧
  Core.chance known Core.consentAnswer (toCore 0 signAlone) = 1 ∧
  Core.chance known Core.consentBind (toCore 0 signAlone) = 1 ∧
  lockLoss knownKey (gCalls knownKey 0 0) ≤ 1 / 2 ^ 180

/-! ## Proofs: the setting and the loss -/
theorem row_mem : row ∈ Rows.rows := List.head_mem _
theorem cap_eq : row.signer.cap = 1024 := rfl

theorem valid_of (U : ℕ) (S : Signer) (hS : 1 ≤ S.cap) : (setting U S xDesign).Valid := by
  have h := Locks.Witness.sizes_design.2
  exact ⟨show 3 * 8 + 1 ≤ 25 by decide, h.corrupt.antisymm (by decide), h.inj, h.ne, show 1 ≤ 5 by decide,
    show 5 ≤ 5 by decide, show 5 ≤ 25 - 2 * 8 by decide, show 25 + 5 < 8380417 by decide, hS⟩
theorem designValid : DesignValid := valid_of _ _ (by rw [cap_eq]; norm_num)

theorem card_F9 : (Fintype.card F9 : ℝ) = 8380417 ^ 9 := by
  rw [← Nat.card_eq_fintype_card, Locks.Witness.sizes_design.1]; norm_num [Common.q]

theorem loss_eq (U : ℕ) (S : Signer) (x : Fin 25 → F9) (Q : ℕ) : lockLoss (setting U S x) Q =
    2 * (Q : ℝ) / 8380417 ^ 9 + (Q : ℝ) ^ 2 / (8380417 ^ 9) ^ 2 + Q / 2 ^ 255 + (Q : ℝ) ^ 2 / 2 ^ 512 := by
  rw [← card_F9]; rfl

theorem loss_mono (St : Setting) {Q Q' : ℕ} (h : Q ≤ Q') : lockLoss St Q ≤ lockLoss St Q' := by
  have : (Q : ℝ) ≤ Q' := by exact_mod_cast h
  unfold lockLoss; gcongr

theorem loss_le (U : ℕ) (S : Signer) (x : Fin 25 → F9) (Q : ℕ) (h : Q ≤ 2 ^ 200) :
    lockLoss (setting U S x) Q ≤ Q / 2 ^ 205 := by
  have hQ : (Q : ℝ) ≤ 2 ^ 200 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h2 : (Q : ℝ) ^ 2 ≤ Q * 2 ^ 200 := by rw [sq]; gcongr
  rw [loss_eq]
  calc _ ≤ 2 * (Q : ℝ) / 8380417 ^ 9 + Q * 2 ^ 200 / (8380417 ^ 9) ^ 2 + Q / 2 ^ 255 + Q * 2 ^ 200 / 2 ^ 512 := by gcongr
    _ = Q * (2 / 8380417 ^ 9 + 2 ^ 200 / (8380417 ^ 9) ^ 2 + 1 / 2 ^ 255 + 2 ^ 200 / 2 ^ 512) := by ring
    _ ≤ Q * (1 / 2 ^ 205) := by gcongr; norm_num
    _ = Q / 2 ^ 205 := by ring

theorem le_loss (U : ℕ) (S : Signer) (x : Fin 25 → F9) (Q : ℕ) : (Q : ℝ) / 2 ^ 206 ≤ lockLoss (setting U S x) Q := by
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  rw [loss_eq]
  calc (Q : ℝ) / 2 ^ 206 = (Q : ℝ) * (1 / 2 ^ 206) := by ring
    _ ≤ (Q : ℝ) * (2 / 8380417 ^ 9) := mul_le_mul_of_nonneg_left (by norm_num) h0
    _ = 2 * (Q : ℝ) / 8380417 ^ 9 + 0 + 0 + 0 := by ring
    _ ≤ _ := by gcongr <;> positivity

theorem gCalls_design (qG qV : ℕ) : gCalls design qG qV = qG + 58 * qV + 25 * 2 ^ 20 := rfl

theorem lossSmall : LossSmall := by
  refine ⟨fun Q h => ⟨le_loss _ _ _ Q, loss_le _ _ _ Q h⟩, fun qG qV hG hV => ?_, fun qG qV hG hV => ?_, ?_, ?_⟩
  · refine (loss_mono design (Q' := 2 ^ 128 + 58 * 2 ^ 64 + 25 * 2 ^ 20) (by rw [gCalls_design]; gcongr)).trans ?_
    rw [loss_eq]; norm_num
  · refine (loss_mono design (Q' := 2 ^ 64 + 58 * 2 ^ 40 + 25 * 2 ^ 20) (by rw [gCalls_design]; gcongr)).trans ?_
    rw [loss_eq]; norm_num
  · rw [gCalls_design, loss_eq]; norm_num
  · rw [gCalls_design, loss_eq]; norm_num

/-! ## Proofs: the bounds in figures -/
theorem keyFactor_nonneg : 0 ≤ keyFactor row.signer row.widths (1 / 2 ^ 77) := by unfold keyFactor; positivity
theorem endFactor_nonneg : 0 ≤ endFactor row.signer row.widths (1 / 2 ^ 77) := by
  exact mul_nonneg keyFactor_nonneg (Real.exp_pos _).le

theorem short_le {q : ℕ} (hq : q ≤ 2 ^ 129) (B : ShortLived.Adversary row.signer) {εM εS : ℝ} (hM0 : 0 ≤ εM) (hS0 : 0 ≤ εS)
    (hM : World.rom.mlwe65 (toKey row.widths B) ≤ εM) (hS : World.rom.stmsis65 (toSis row.widths B) ≤ εS) :
    Core.shortBound row.signer row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) q B ≤ 1 / 2 ^ 800 + 1.004 * (εM + εS) := by
  obtain ⟨-, -, -, hk, he⟩ := Rows.rowsFit_core row row_mem
  have hq' : (q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  unfold Core.shortBound
  rw [cap_eq]
  have h1 : ((1024 : ℕ) : ℝ) * (q + 9 * (1024 : ℕ) + 12) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ ((1024 : ℕ) : ℝ) * (2 ^ 129 + 9 * (1024 : ℕ) + 12) * (16 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num
  have h2 := (mul_le_mul_of_nonneg_left hM keyFactor_nonneg).trans (mul_le_mul_of_nonneg_right hk hM0)
  have h3 := (mul_le_mul_of_nonneg_left hS endFactor_nonneg).trans (mul_le_mul_of_nonneg_right he hS0)
  linarith

theorem small_le {q : ℕ} (hq : q ≤ 2 ^ 129) : Core.small row.signer q ≤ 1 / 2 ^ 239 := by
  have hq' : (q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  unfold Core.small
  rw [cap_eq]
  calc _ ≤ (16 * ((1024 : ℕ) : ℝ) * (2 ^ 129 + 9 * (1024 : ℕ) + 16) + (2 ^ 129 + 9 * (1024 : ℕ) + 16) ^ 2 / 2 ^ 128) / 2 ^ 384 := by
        gcongr
    _ ≤ _ := by norm_num

theorem imageE_bounds : 0 ≤ Rows.imageE ∧ Rows.imageE ≤ 1 / 2 ^ 76 := by unfold Rows.imageE; constructor <;> norm_num

theorem loss_design {qG qV : ℕ} (hG : qG ≤ 2 ^ 128) (hV : qV ≤ 2 ^ 64) :
    lockLoss design (gCalls design qG qV) ≤ (qG + 58 * qV + 25 * 2 ^ 20) / 2 ^ 205 := by
  refine (loss_le _ _ _ _ (by rw [gCalls_design]; omega)).trans (le_of_eq ?_)
  rw [gCalls_design]; push_cast; norm_num

theorem designBound (h : Unforgeable) : DesignBound := by
  intro o₀ 𝒜 qH qG qV εM εS cH cG cV hH hG hV hM0 hS0 hM hS
  have hq : qH + 4 * qV ≤ 2 ^ 129 := by omega
  obtain ⟨e0, e1⟩ := imageE_bounds
  refine (h design row.widths _ _ _ _ designValid (Rows.rowsFit_core row row_mem).1 e0
    (Rows.rowsImageNear_core row row_mem) (by positivity) o₀ 𝒜 qH qG qV cH cG cV).trans ?_
  refine add_le_add ?_ (loss_design hG hV)
  have hb := Rows.rowsBudget_core row row_mem
  have hs := small_le hq
  set b : ℝ := 1 / 2 ^ 800 + 1.004 * (εM + εS) with hbdef
  have b0 : 0 ≤ b := by positivity
  calc _ ≤ ∑ _κ ∈ range (2 ^ 20), (b + ∑ _n ∈ range 1024, ((1 + 1 / 2 ^ 76) * b + 1 / 2 ^ 200) +
        (((1024 : ℕ) : ℝ) + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239)) := by
        refine sum_le_sum fun κ hκ => ?_
        have hκ := mem_range.1 hκ
        refine add_le_add (add_le_add (short_le hq _ hM0 hS0 (hM κ hκ none) (hS κ hκ none)) (sum_le_sum fun n _ => ?_)) ?_
        · have := short_le hq _ hM0 hS0 (hM κ hκ (some n)) (hS κ hκ (some n))
          refine add_le_add ((mul_le_mul_of_nonneg_left this (by linarith)).trans ?_) le_rfl
          gcongr
        · exact mul_le_mul_of_nonneg_left (add_le_add hb hs) (by positivity)
    _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, hbdef]
        push_cast
        have : (0 : ℝ) ≤ εM + εS := by positivity
        generalize εM + εS = ε at *
        have k1 : (2 : ℝ) ^ 20 * (1.004 + 1024 * ((1 + 1 / 2 ^ 76) * 1.004)) ≤ 1.005 * 1025 * 2 ^ 20 := by norm_num
        have k2 : (2 : ℝ) ^ 20 * (1 / 2 ^ 800 + 1024 * ((1 + 1 / 2 ^ 76) * (1 / 2 ^ 800) + 1 / 2 ^ 200) +
          (1024 + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239)) ≤ 1 / 2 ^ 129 := by norm_num
        have := mul_le_mul_of_nonneg_right k1 this
        nlinarith

theorem designBoundNotarize (h : UnforgeableNotarize) : DesignBoundNotarize := by
  intro o₀ 𝒜 qH qG qV εM εS cH cG cV hH hG hV hM0 hS0 hM hS
  have hq : qH + 4 * qV ≤ 2 ^ 129 := by omega
  refine (h design row.widths _ _ designValid (Rows.rowsFit_core row row_mem).1 o₀ 𝒜 qH qG qV cH cG cV).trans ?_
  refine add_le_add ?_ (loss_design hG hV)
  have hb := Rows.rowsBudget_core row row_mem
  have hs := small_le hq
  calc _ ≤ ∑ _κ ∈ range (2 ^ 20), ((1 / 2 ^ 800 + 1.004 * (εM + εS)) + 1 / 2 ^ 160 + (1 : ℝ) / 2 ^ 239) := by
        refine sum_le_sum fun κ hκ => ?_
        have hκ := mem_range.1 hκ
        exact add_le_add (add_le_add (short_le hq _ hM0 hS0 (hM κ hκ) (hS κ hκ)) hb) hs
    _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        have k2 : (2 : ℝ) ^ 20 * (1 / 2 ^ 800 + 1 / 2 ^ 160 + 1 / 2 ^ 239) ≤ 1 / 2 ^ 139 := by norm_num
        nlinarith

/-! ## Proofs: the known key -/
open ShortLived.Witness (fixed_bind fixed_pure fixed_sample fixed_call fixed_map sure zeroSig zeroAt accepts_zero)

instance (St : Setting) (z : Point St) : Countable z.Ans := by
  rcases z with x | z
  · infer_instance
  · cases z <;> infer_instance

theorem view_M0 : viewOf M0 = 0 := rfl
theorem image_rot_zero (A : Mat) : image A (ShortLived.rotP 0 0) = 0 := by
  simp only [ShortLived.rotP, rot_zero]; exact image_zero A

theorem alone_views (few : State knownKey → Bytes → Prop)
    (hf : ∀ s : State knownKey, (∀ i v, s.v1 i v = none) → (∀ i v, s.v3 i v = none) → few s M0) :
    chance knownKey few signAlone = 1 := by
  refine sure _ fun g => ?_
  have e : ∀ x, fixed g (hashH x : O knownKey Out) = .pure (g (.h x)) := fun _ => rfl
  have h0 : (0 : ℕ) < knownKey.U ∧ (State.empty : State knownKey).keys 0 = none := ⟨by norm_num, rfl⟩
  have hv : knownKey.view M0 / knownKey.L = 0 := Nat.zero_div _
  simp only [game, signAlone, zeroSig, digest, serve_seq, serve_call, serve_pure, step, if_pos h0, fixed_bind, fixed_sample,
    fixed_map, fixed_pure, PMF.pure_bind, PMF.bind_bind, e, image_rot_zero, add_zero, valid, update_self]
  have := fun a => accepts_zero e a (Core.formatted 0 M0)
  simp only [zeroAt, ShortLived.Witness.muAt] at this
  simp only [this, PMF.pure_bind, hv, h0.1, true_and, PMF.bind_const]
  exact (congrArg _ (funext fun _ => congrArg PMF.pure (eq_true (hf _ (fun _ _ => rfl) fun _ _ => rfl)))).trans
    (PMF.bind_const _ _)

theorem alone_core (consent : (ℕ → Option Core.Slot) → Bytes → Prop) (hc : consent (fun _ => none) M0) :
    Core.chance known consent (toCore 0 signAlone) = 1 := by
  rw [Core.chance, Pr, law_eq_lazy]
  refine sure _ fun g => ?_
  have e : ∀ x, fixed g (call x : ShortLived.Prg Out) = .pure (g x) := fun _ => rfl
  have h0 : (0 : ℕ) < knownKey.U ∧ (State.empty : State knownKey).keys 0 = none := ⟨by norm_num, rfl⟩
  simp only [Core.game, toCore, signAlone, zeroSig, digest, serve_seq, serve_call, serve_pure, serve_map, serve_sample, redStep,
    ne_eq, not_true_eq_false, if_false, if_pos h0, tabHost, Core.step, Views.lift, step, hashH, via_map, via_call, ofPoint,
    pure_bind, bind_map_left, map_pure, bind_assoc, map_bind,
    fixed_bind, fixed_sample, fixed_map, fixed_pure, PMF.pure_bind, PMF.bind_bind, e, image_rot_zero, add_zero, Core.wins]
  have := fun a => accepts_zero e a (Core.formatted 0 M0)
  simp only [zeroAt, ShortLived.Witness.muAt] at this
  simp only [this, PMF.pure_bind, hc]
  simp

theorem knownKeyWins : KnownKeyWins := by
  refine ⟨valid_of _ _ (show 1 ≤ 1024 by norm_num), fun a => ⟨?_, ?_, ?_⟩, alone_views _ fun s _ h => ?_,
    alone_views _ fun s h _ => ?_,
    alone_core _ (by simp [Core.consentAnswer]), alone_core _ (by simp [Core.consentBind]), ?_⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl,
      fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · simp [fewFinal, h, Setting.D]
  · simp [fewNotarize, h, Setting.D]
  · refine (loss_le _ _ _ _ (show 25 * 2 ^ 20 ≤ 2 ^ 200 by norm_num)).trans ?_
    show ((25 * 2 ^ 20 : ℕ) : ℝ) / 2 ^ 205 ≤ _
    norm_num
end Freshet.Witness.Design

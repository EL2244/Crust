import Nunatak.Engine.Proof.Laws.DeliveryDefs
import Nunatak.Engine.Proof.Laws.CoordLaws
/-! # The rounding fixes the top part of a fresh nonce

On each coordinate of a fresh nonce, the rounding is the top part of the hidden piece plus a value that reads its low part
and the two known pieces alone, modulo 8. So the low part and the rounding fix the top part, and every rounding is met by
one top part. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac}

theorem cast_top_inj : ∀ α α' : Fin 8, ((α.val : ℕ) : ZMod 8) = ((α'.val : ℕ) : ZMod 8) → α = α' := by decide

theorem cast_top_surj : ∀ z : ZMod 8, ∃ α : Fin 8, ((α.val : ℕ) : ZMod 8) = z := by decide

theorem sum_swap (a b c : ℕ) : b + a + c + 1 = a + (b + c + 1) := by omega

theorem sum_assoc (a b c : ℕ) : a + b + c + 1 = a + (b + c + 1) := by omega

namespace Setting
variable (S : Setting F M)

/-- The indices of the two known pieces of a fresh nonce on one coordinate, plus one. -/
def knownSum (k : Fin cap) (c : Fin 1280) : ℕ :=
  index 8 16 ((S.own S.sid).nonce k c) + index 8 16 ((S.seedC S.sid).nonce k c) + 1

theorem seeds_two_eq (ω : Hidden M) : S.seeds ω 2 = S.seedC := by
  unfold seeds
  rw [if_neg (by generalize S.i = j; revert j; decide), if_pos rfl]

/-- The rounding of a coordinate of a fresh nonce reads the hidden piece there and the two known indices. -/
theorem rnd_fresh (x : Fin cap → NoncePiece) (k : Fin cap) (c : Fin 1280) :
    rnd 8 16 (S.freshPieces x k 0 c) (S.freshPieces x k 1 c) (S.freshPieces x k 2 c) =
      (((index 8 16 (x k c) + S.knownSum k c) / 2 ^ 16 : ℕ) : ZMod 8) := by
  have hx : (S.hiddenSeed (shell x 0 : Hidden M) S.sid).nonce = x := S.hidden_nonce _
  unfold freshPieces rnd knownSum
  rw [S.seeds_two_eq]
  rcases S.cases_i with ⟨h0, -, -⟩ | ⟨h1, -⟩
  · rw [(S.seeds_of_zero _ h0).1, (S.seeds_of_zero _ h0).2, hx]
    exact congrArg (fun n : ℕ => ((n / 2 ^ 16 : ℕ) : ZMod 8)) (sum_swap _ _ _)
  · rw [(S.seeds_of_one _ h1).1, (S.seeds_of_one _ h1).2, hx]
    exact congrArg (fun n : ℕ => ((n / 2 ^ 16 : ℕ) : ZMod 8)) (sum_assoc _ _ _)

/-- **The rounding is a shift in the top part.** -/
theorem rnd_top (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (x : Fin cap → NoncePiece) (k : Fin cap)
    (c : Fin 1280) :
    rnd 8 16 (S.freshPieces x k 0 c) (S.freshPieces x k 1 c) (S.freshPieces x k 2 c) =
      (((2 ^ 16 * (e (x k c)).1.val / q + S.knownSum k c) / 2 ^ 16 : ℕ) : ZMod 8) + (((e (x k c)).2.val : ℕ) : ZMod 8) := by
  have h := (index_symm hSp e he (e (x k c)).1 (e (x k c)).2).1
  rw [Prod.mk.eta, e.symm_apply_apply] at h
  rw [S.rnd_fresh, h, ← Nat.cast_add, add_right_comm, Nat.add_mul_div_left _ _ (by norm_num)]

/-- **The low parts and the rounding fix a fresh nonce's hidden piece.** -/
theorem top_unique (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) {x x' : Fin cap → NoncePiece}
    {k : Fin cap} (hlow : ∀ c, (e (x k c)).1 = (e (x' k c)).1)
    (hg : gOf (S.freshPieces x k) = gOf (S.freshPieces x' k)) : x k = x' k := by
  funext c
  have h := congrFun hg c
  simp only [gOf] at h
  rw [S.rnd_top hSp e he x k c, S.rnd_top hSp e he x' k c, hlow c] at h
  exact e.injective (Prod.ext (hlow c) (cast_top_inj _ _ (add_left_cancel h)))

/-- **Every rounding is met** by some top part, for every low part. -/
theorem top_exists (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (k : Fin cap) (c : Fin 1280) (ξ : Fin q)
    (z : ZMod 8) : ∃ α : Fin 8, rnd 8 16 (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 0 c)
      (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 1 c) (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 2 c) = z := by
  obtain ⟨α, hα⟩ := cast_top_surj (z - (((2 ^ 16 * ξ.val / q + S.knownSum k c) / 2 ^ 16 : ℕ) : ZMod 8))
  refine ⟨α, ?_⟩
  rw [S.rnd_top hSp e he, e.apply_symm_apply, hα, add_sub_cancel]

/-- The nonce pieces of nonceAt have the roundings g at the plan's fresh nonces. -/
theorem gOf_nonceAt (hSp : Facts.Split) (e : ZMod (8 * q) ≃ Fin q × Fin 8)
    (he : ∀ x, ((e x).1 : ℕ) = Facts.lowOf 8 x ∧ ((e x).2 : ℕ) = Facts.topOf 8 x) (g : Fin cap → Vec 5 (ZMod 8))
    (ξ : Fin cap → Fin 1280 → Fin q) (u : NonceRest S → Fin 8) {k : Fin cap} (hk : k.val < S.rq.plan.fresh) :
    gOf (S.freshPieces (S.nonceAt e g ξ u) k) = g k := by
  funext c
  have hex := S.top_exists hSp e he k c (ξ k c) (g k c)
  have hs := hex.choose_spec
  rw [S.rnd_fresh] at hs
  show rnd 8 16 _ _ _ = _
  rw [S.rnd_fresh, ← hs]
  simp only [nonceAt, dif_pos hk, topFor, dif_pos hex]
end Setting
end Nunatak.Engine.Laws

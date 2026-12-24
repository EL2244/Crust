import Nunatak.Proof.Protocol.Hosts
import Common.Tools.Ring
/-! # Redrawing the hidden MAC keys

In a batch whose roles make `P*` a corrupt signer, the MAC keys under which that signer's own values are checked are held by
the honest signer alone. A redraw replaces them by fresh keys that give the same tags: `χ` is moved by a uniform `δ` and each
mask `K` by `-δ` times its value; `Δ` is drawn afresh and `β` moved so that the tag on `η` stays. This file defines the
redraw and shows that it keeps every check of a true value. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators

variable {M : EtaMac}

/-! ## Linearity -/

theorem applyChi_add_left (χ δ : Chi) (v : ModPair) : applyChi (χ + δ) v = applyChi χ v + applyChi δ v := by
  funext r; simp only [applyChi, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, Finset.sum_add_distrib]; ring

theorem applyChi_add_right (χ : Chi) (v w : ModPair) : applyChi χ (v + w) = applyChi χ v + applyChi χ w := by
  funext r; simp only [applyChi, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib]; ring

theorem applyChi_zero_left (v : ModPair) : applyChi 0 v = 0 := by
  funext r; simp [applyChi]

theorem applyChi_zero_right (χ : Chi) : applyChi χ 0 = 0 := by
  funext r; simp [applyChi]

/-- `applyChi χ` as an additive map. -/
def keysChiHom (χ : Chi) : ModPair →+ Tag where
  toFun := applyChi χ
  map_zero' := applyChi_zero_right χ
  map_add' := applyChi_add_right χ

theorem applyChi_sub_right (χ : Chi) (v w : ModPair) : applyChi χ (v - w) = applyChi χ v - applyChi χ w :=
  map_sub (keysChiHom χ) v w

theorem applyChi_zsmul_right (χ : Chi) (m : ℤ) (v : ModPair) : applyChi χ (m • v) = m • applyChi χ v :=
  map_zsmul (keysChiHom χ) m v

theorem applyChi_sum_right {ι : Type} (s : Finset ι) (χ : Chi) (v : ι → ModPair) :
    applyChi χ (∑ k ∈ s, v k) = ∑ k ∈ s, applyChi χ (v k) := map_sum (keysChiHom χ) v s

theorem keyPart_add_chal (c c' : Fin 256 → ℤ) (s : ModPair) : keyPart (c + c') s = keyPart c s + keyPart c' s := by
  simp only [keyPart, add_scale, smul_add, neg_add, Prod.mk_add_mk]

theorem keyPart_zero (s : ModPair) : keyPart 0 s = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [keyPart, zero_scale]

/-- `keyPart · s` as an additive map. -/
def keyPartHom (s : ModPair) : (Fin 256 → ℤ) →+ ModPair where
  toFun c := keyPart c s
  map_zero' := keyPart_zero s
  map_add' c c' := keyPart_add_chal c c' s

/-- The key part is linear in the challenge: `Σ_k c_k (8 X^k s₁, -16 X^k s₂) = (8 c s₁, -16 c s₂)`. -/
theorem keyPart_sum_single (c : Fin 256 → ℤ) (s : ModPair) : ∑ k, c k • keyPart (Pi.single k 1) s = keyPart c s := by
  have e : c = ∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e]
  change _ = keyPartHom s (∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ))
  rw [map_sum]; simp only [map_zsmul]; rfl

/-! ## The redraw -/

section Redraw
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- The signer whose own values are checked under keys that the adversary lacks: `P*`, if it is a corrupt signer under the
roles. -/
def hiddenAt (roles : Roles) : Option Signer := if c.At roles 1 then some 0 else if c.At roles 2 then some 1 else none

/-- A batch key moved by `d`: `χ + d`, and each `K_k` less `d` times its value. -/
def shiftKey (d : Chi) (s : ModPair) (κ : BatchKey) : BatchKey :=
  (κ.1 + d, fun k => κ.2 k - applyChi d (keyPart (Pi.single k 1) s))

/-- The keys of a batch with its hidden key moved by `d`. -/
def shiftBKeys (d : Chi) (b : BatchRec) : Signer → BatchKey :=
  match hiddenAt c b.roles with
  | some i => update b.key i (shiftKey d (keyPieceAt piece b.roles (pieceOf i)) (b.key i))
  | none => b.key

/-- A batch with its hidden key moved by `d`. -/
def shiftBatch (d : Chi) (b : BatchRec) : BatchRec := { b with key := shiftBKeys c piece d b }

/-- The values `(ξ, ξ')` of signer `i` in an attempt on a nonce with pieces `X` and rounding `g`. -/
def attemptValues (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (i : Signer) : ModPair :=
  (xi (X (pieceOf i)), xi' A g (pieceOf i) (X (pieceOf i)) (P (pieceOf i)))

/-- The polynomial part of the tag on `η`: `Σ_j x_j Δ^(j+1)`. -/
def tagPoly (M : EtaMac) (e : Eta) (x : M.F) : M.F := ∑ j, M.encode e j * x ^ (j.val + 1)

/-- An attempt key moved by `d` and with `Δ` drawn afresh, keeping its tags on the values `v` and on `e`. -/
def shiftAttemptKey (d : Chi) (e0 : M.F) (v : ModPair) (e : Eta) (κ : AttemptKey M) : AttemptKey M :=
  (κ.1 - applyChi d (v.1, 0), κ.2.1 - applyChi d (0, v.2), e0, κ.2.2.2 + tagPoly M e κ.2.2.1 - tagPoly M e e0)

/-- The keys of an attempt on the nonce `n` with its hidden key moved. -/
def shiftKeys (d : Chi) (e0 : M.F) (n : NonceRec) (t : AttemptRec M) : Signer → AttemptKey M :=
  match hiddenAt c t.batch.roles with
  | some i => update t.key i (shiftAttemptKey d e0 (attemptValues A n.X n.g t.P i) (t.eta i) (t.key i))
  | none => t.key

/-- An attempt on the nonce `n` with its hidden keys moved. -/
def shiftAttempt (d : Chi) (e0 : M.F) (n : NonceRec) (t : AttemptRec M) : AttemptRec M :=
  { t with batch := shiftBatch c piece d t.batch, key := shiftKeys c A d e0 n t }

/-- A state with the hidden keys of batch `b` moved by `ds[b]` and `Δ` of attempt `j` set to `es[j]`. -/
def shiftState (ds : List Chi) (es : List M.F) (u : State M × Extra M) : State M × Extra M :=
  ({ u.1 with
      batches := u.1.batches.mapIdx fun b bb => shiftBatch c piece (ds.getD b 0) bb
      attempts := u.1.attempts.mapIdx fun j t => match u.1.nonces[t.nonce]? with
        | some n => shiftAttempt c A piece (ds.getD (u.2.batchOf.getD j 0) 0) (es.getD j 0) n t
        | none => t }, u.2)

/-- `n` independent uniform draws, as a list. -/
def listUnif (α : Type) [Fintype α] [Nonempty α] : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => (listUnif α n).bind fun l => (unif α).map fun x => l ++ [x]

/-- The redraw of the hidden keys: a uniform `d` for each batch and a uniform `Δ` for each attempt. -/
def redraw (u : State M × Extra M) : PMF (State M × Extra M) :=
  (listUnif Chi u.1.batches.length).bind fun ds =>
    (listUnif M.F u.1.attempts.length).map fun es => shiftState c A piece ds es u
end Redraw

/-! ## What the redraw keeps -/

section Keeps
variable {c : Corruption} {A : Mat} {piece : Party → ModPair}

@[simp] theorem shiftBatch_roles (d : Chi) (b : BatchRec) : (shiftBatch c piece d b).roles = b.roles := rfl
@[simp] theorem shiftBatch_keyTag (d : Chi) (b : BatchRec) : (shiftBatch c piece d b).keyTag = b.keyTag := rfl

theorem shiftBatch_of_none {d : Chi} {b : BatchRec} (h : hiddenAt c b.roles = none) : shiftBatch c piece d b = b := by
  simp [shiftBatch, shiftBKeys, h]

theorem shiftBatch_key_of_some {d : Chi} {b : BatchRec} {i : Signer} (h : hiddenAt c b.roles = some i) :
    (shiftBatch c piece d b).key = update b.key i (shiftKey d (keyPieceAt piece b.roles (pieceOf i)) (b.key i)) := by
  simp [shiftBatch, shiftBKeys, h]

theorem shiftAttempt_of_none {d : Chi} {e0 : M.F} {n : NonceRec} {t : AttemptRec M} (h : hiddenAt c t.batch.roles = none) :
    shiftAttempt c A piece d e0 n t = t := by
  simp [shiftAttempt, shiftKeys, shiftBatch_of_none h, h]

theorem shiftAttempt_key_of_some {d : Chi} {e0 : M.F} {n : NonceRec} {t : AttemptRec M} {i : Signer}
    (h : hiddenAt c t.batch.roles = some i) : (shiftAttempt c A piece d e0 n t).key =
      update t.key i (shiftAttemptKey d e0 (attemptValues A n.X n.g t.P i) (t.eta i) (t.key i)) := by
  simp [shiftAttempt, shiftKeys, h]

theorem combine_sub (c : Fin 256 → ℤ) (U V : Fin 256 → Tag) : combine c (U - V) = combine c U - combine c V := by
  simp only [combine, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem combine_applyChi (c : Fin 256 → ℤ) (d : Chi) (s : ModPair) :
    combine c (fun k => applyChi d (keyPart (Pi.single k 1) s)) = applyChi d (keyPart c s) := by
  rw [← keyPart_sum_single c s, applyChi_sum_right]
  simp only [combine, applyChi_zsmul_right]

/-- Under the redraw, the expected tag moves by `d` times the distance from the true value. -/
theorem expectedTag_shift {d : Chi} {e0 : M.F} {n : NonceRec} {t : AttemptRec M} {i : Signer}
    (h : hiddenAt c t.batch.roles = some i) (ch : Fin 256 → ℤ) (v : ModPair) :
    expectedTag (shiftAttempt c A piece d e0 n t) ch i v = expectedTag t ch i v +
      applyChi d (v - (attemptValues A n.X n.g t.P i + keyPart ch (keyPieceAt piece t.batch.roles (pieceOf i)))) := by
  have hk := shiftAttempt_key_of_some (A := A) (piece := piece) (d := d) (e0 := e0) (n := n) h
  have hb := shiftBatch_key_of_some (piece := piece) (d := d) h
  simp only [expectedTag]
  rw [hk, show (shiftAttempt c A piece d e0 n t).batch = shiftBatch c piece d t.batch from rfl, hb]
  simp only [update_self, shiftKey, shiftAttemptKey]
  have e1 : (fun k => (t.batch.key i).2 k - applyChi d (keyPart (Pi.single k 1) (keyPieceAt piece t.batch.roles (pieceOf i)))) =
      (t.batch.key i).2 - fun k => applyChi d (keyPart (Pi.single k 1) (keyPieceAt piece t.batch.roles (pieceOf i))) := rfl
  rw [e1, combine_sub, combine_applyChi, applyChi_add_left, applyChi_sub_right, applyChi_add_right]
  have e2 : applyChi d (attemptValues A n.X n.g t.P i) =
      applyChi d ((attemptValues A n.X n.g t.P i).1, 0) + applyChi d (0, (attemptValues A n.X n.g t.P i).2) := by
    rw [← applyChi_add_right]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [e2]; abel

/-- Under the redraw, the tag on the attempt's own `η` stays. -/
theorem etaTag_shift {d : Chi} {e0 : M.F} {n : NonceRec} {t : AttemptRec M} {i : Signer}
    (h : hiddenAt c t.batch.roles = some i) :
    M.tag ((shiftAttempt c A piece d e0 n t).key i).2.2 (t.eta i) = M.tag (t.key i).2.2 (t.eta i) := by
  rw [shiftAttempt_key_of_some h]
  simp only [update_self, shiftAttemptKey, EtaMac.tag, tagPoly]
  ring

/-- Keys of the other signer do not move. -/
theorem shiftAttempt_key_ne {d : Chi} {e0 : M.F} {n : NonceRec} {t : AttemptRec M} {i : Signer}
    (h : hiddenAt c t.batch.roles ≠ some i) :
    (shiftAttempt c A piece d e0 n t).key i = t.key i ∧ (shiftAttempt c A piece d e0 n t).batch.key i = t.batch.key i := by
  cases h' : hiddenAt c t.batch.roles with
  | none => rw [shiftAttempt_of_none h']; exact ⟨rfl, rfl⟩
  | some i' =>
    have hi : i ≠ i' := fun e => h (e ▸ h')
    refine ⟨?_, ?_⟩
    · rw [shiftAttempt_key_of_some h', update_of_ne hi]
    · rw [show (shiftAttempt c A piece d e0 n t).batch = shiftBatch c piece d t.batch from rfl,
        shiftBatch_key_of_some h', update_of_ne hi]
end Keeps
end Nunatak.Protocol

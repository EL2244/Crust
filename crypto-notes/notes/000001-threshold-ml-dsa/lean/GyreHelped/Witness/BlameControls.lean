import GyreHelped.Witness.BlameGuess
/-! # Public blame: controls for the rules that the model takes as ideal

Controls remove the rules of the design (`ideas/across/certificates.md`) one at a time and see a claim fail.
The model here takes those rules as ideal, so each control is a statement about what the judge or the tests would do if the
ideal step were replaced by the step without the rule.

* **The coordinator's key test** (`GyreHelped.Witness.BlameKeyless.keyless_frames`, with its step
  `GyreHelped.Witness.BlameGuess.frames_after`). A coordinator that took a corrupt holder's message whose tag share for an
  honest holder is false, without testing it under its own key, is named by the judge on the sum that it then forms, with
  chance 1 in the game. With the test, this happens only when a guess of its tag hits, with chance `q^-r` (`guess_frames`).
* **The root of a checker's seed** (`root_control`). The judge reads the seed that the batch recorded, since the commitment
  is ideal. A judge that read the seed which the accuser opens, with no comparison against the committed root, names an
  honest holder on its true message, for a seed that differs from the committed one in one pad.
* **The leaf test** (`leaf_control`). The corrections are computed for the keys that the checkers' seeds give, since the
  helpers' work is ideal. If the coordinator's corrections were computed for another key, as when a helper holds points of a
  key that its leaf does not match, an honest holder's true message of the digits misses the coordinator's test by the other
  key's difference applied to the holder's coins, and the judge names that holder whenever this is not zero.
* **The row test** (`row_control`, `row_control_one`). The loading of the key is ideal, so each public `δⱼ` is true. If a
  corrupt holder loaded a false `δⱼ`, every message computed from the public values would pass the coordinator's test, and
  the sum of the nonce row would pass every holder's test, yet the sum would differ from `ψ = ξ + 8 c s₁` by `8 c λⱼ e` for
  the error `e` of the load (`row_control`). With one holder, the challenge `1` and an error of `1` in one coefficient,
  the difference is not zero (`row_control_one`). -/
noncomputable section
namespace GyreHelped.Witness.BlameControls
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness.BlameRun (rowChal_idem shareTag_rowChal)
open scoped BigOperators

variable {N r : ℕ}

/-! ## The root of a checker's seed -/

/-- A judge that evaluates the coordinator's test under the key `co` and the pads `pads` that the certificate opens, where the
design's judge first checks the opened seed against the committed root. On other statements it is the judge. -/
def judgeOpened (Γ : Setting N) (st : State N r) (co : CoordBatch N r) (pads : CoordAtt N r) : Stmt N r → Option (Party N)
  | .share b a row c j m =>
    if Valid Γ st (.share b a row c j m) ∧ ∃ B t, find st b a = some (B, t) ∧ j ∈ B.S ∧
        m.2.2 ≠ shareTag { B with co := co } { t with co := pads } j row c m.1 m.2.1 then some (some j) else none
  | x => judge Γ st x

/-- **Control for the root.** Let holder `j` have sent its true message for a row, on true public values. The judge, which
reads the recorded seed, names nobody on it. A judge that reads the seed that the accuser opens names `j`, for the seed
whose pad for `j`'s row is moved by one value. -/
theorem root_control {Γ : Setting N} {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq}
    {X' : Row → Vec 6 Fq} (hf : find st b a = some (B, t)) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') {j : Fin N} (hj : j ∈ B.S) (row : Row)
    (hs : t.sent j row = some (message B t j row (t.chalOf Γ j))) (hr : 0 < r) :
    judge Γ st (.share b a row (rowChal row (t.chalOf Γ j)) j (message B t j row (t.chalOf Γ j))) = none ∧
      ∃ pads : CoordAtt N r, judgeOpened Γ st B.co pads
        (.share b a row (rowChal row (t.chalOf Γ j)) j (message B t j row (t.chalOf Γ j))) = some (some j) := by
  set c := t.chalOf Γ j with hc
  have pass : shareTag B t j row (rowChal row c) (message B t j row c).1 (message B t j row c).2.1 =
      (message B t j row c).2.2 := by
    rw [shareTag_rowChal]; exact shareTag_message hpub hatt hj row c
  refine ⟨if_neg ?_, ?_⟩
  · rintro ⟨_, B', t', hf', _, hne⟩
    rw [hf] at hf'
    cases hf'
    exact hne pass.symm
  · set ε : Tag r := Pi.single ⟨0, hr⟩ 1 with hε
    refine ⟨update t.co j (update (t.co j) row (t.co j row + ε)), if_pos ⟨Or.inr ⟨B, t, hf, hs, rfl⟩, B, t, hf, hj, ?_⟩⟩
    have e : shareTag { B with co := B.co } { t with co := update t.co j (update (t.co j) row (t.co j row + ε)) } j row
        (rowChal row c) (message B t j row c).1 (message B t j row c).2.1 =
        shareTag B t j row (rowChal row c) (message B t j row c).1 (message B t j row c).2.1 + ε := by
      simp only [shareTag, update_self]
      abel
    rw [e, pass]
    intro h
    have h' := congrFun (add_eq_left.1 h.symm) ⟨0, hr⟩
    simp [hε] at h'

/-! ## The leaf test -/

theorem mac_sub_key (K K' : Key r) (x : Vec 6 Fq) : mac (K - K') x = mac K x - mac K' x := by
  funext l; simp [mac, sub_mul, Finset.sum_sub_distrib]

theorem macTags_sub_key (K K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (u : Fin N → Tag r) :
    macTags (K - K') S u = macTags K S u - macTags K' S u := by
  funext l; simp [macTags, sub_mul, Finset.sum_sub_distrib]

/-- **Control for the leaf test.** Let the coordinator's corrections of an attempt be computed for the key `co'`, while its
seed gives `B.co`. Then holder `j`'s true message of the digits misses the coordinator's test by the difference of the keys
applied to `j`'s mask and tag shares. -/
theorem leaf_control {B : Batch N r} {t : Attempt N r} {X' : Row → Vec 6 Fq} (co' : CoordBatch N r)
    (hatt : t.pub = attPub { B with co := co' } t.sg t.co X') {j : Fin N} (hj : j ∈ B.S) :
    shareTag B t j .digits 0 (message B t j .digits 0).1 (message B t j .digits 0).2.1 - (message B t j .digits 0).2.2 =
      mac (B.co.key - co'.key) ((t.sg j).dealt .digits).1 +
        macTags (B.co.tagKey - co'.tagKey) B.S ((t.sg j).dealt .digits).2.1 := by
  have hc : rowChal Row.digits (0 : Fin 256 → ℤ) = 0 := rowChal_ne (by decide) 0
  have hcomb : ∀ U : Fin 256 → Tag r, combine 0 U = 0 := fun U => by simp [combine]
  have hcorr : t.pub.corr0 j .digits = mac co'.key ((t.sg j).dealt .digits).1 +
      macTags co'.tagKey B.S ((t.sg j).dealt .digits).2.1 + t.co j .digits - ((t.sg j).dealt .digits).2.2 := by
    simp [hatt, attPub, hj]
  have htags : macTags B.co.tagKey B.S (message B t j .digits 0).2.1 =
      macTags B.co.tagKey B.S ((t.sg j).dealt .digits).2.1 :=
    macTags_congr _ fun i hi => by simp [message, hi, hc, hcomb]
  simp only [shareTag, hc, htags, hcorr, hcomb, mac_sub_key, macTags_sub_key]
  simp only [message, hc, hcomb, zero_scale, smul_zero, toRow_zero, add_zero, sub_zero]
  abel

/-- With the message signed, a nonzero difference makes the judge name the honest holder. -/
theorem leaf_frames {Γ : Setting N} {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} {X' : Row → Vec 6 Fq}
    (co' : CoordBatch N r) (hf : find st b a = some (B, t)) (hatt : t.pub = attPub { B with co := co' } t.sg t.co X')
    {j : Fin N} (hj : j ∈ B.S) (hs : t.sent j .digits = some (message B t j .digits 0))
    (hne : mac (B.co.key - co'.key) ((t.sg j).dealt .digits).1 +
      macTags (B.co.tagKey - co'.tagKey) B.S ((t.sg j).dealt .digits).2.1 ≠ 0) :
    judge Γ st (.share b a .digits 0 j (message B t j .digits 0)) = some (some j) := by
  have hc : rowChal Row.digits (t.chalOf Γ j) = 0 := rowChal_ne (by decide) _
  refine if_pos ⟨Or.inr ⟨B, t, hf, hs, hc.symm⟩, B, t, hf, hj, fun h => hne ?_⟩
  rw [← leaf_control co' hatt hj, ← h, sub_self]

/-! ## The row test -/

/-- **Control for the row test.** Let holder `j₀` have loaded its share with the error `e`, so that the public values are those
of the shares `sh + e` at `j₀`. Then each message computed from them on the nonce row passes the coordinator's test, their
sum passes each holder's test, and the sum is the one of the shares `sh` moved by `8 c λⱼ₀ e`. -/
theorem row_control {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X' : Row → Vec 6 Fq} (j₀ : Fin N)
    (e : Vec 5 Fq) (hpub : B.pub = loadPub B.S B.sg B.co (sh + Pi.single j₀ e)) (hatt : t.pub = attPub B t.sg t.co X')
    (hj₀ : j₀ ∈ B.S) (c : Fin 256 → ℤ) :
    (∀ j ∈ B.S, shareTag B t j .nonce c (message B t j .nonce c).1 (message B t j .nonce c).2.1 =
      (message B t j .nonce c).2.2) ∧
    (∀ i ∈ B.S, sumTag B t i .nonce c (t.pub.handed .nonce + ∑ j ∈ B.S, (message B t j .nonce c).1) =
      ∑ j ∈ B.S, (message B t j .nonce c).2.1 i) ∧
    t.pub.handed .nonce + ∑ j ∈ B.S, (message B t j .nonce c).1 =
      (X' .nonce + toRow (8 • scale c (∑ j ∈ B.S, Layer.weight B.S j • sh j))) +
        toRow (8 • scale c (Layer.weight B.S j₀ • e)) := by
  refine ⟨fun j hj => shareTag_message hpub hatt hj .nonce c, fun i hi => sumTag_messages hpub hatt hi .nonce c, ?_⟩
  rw [sum_messages hpub hatt .nonce c]
  have hr : rowChal Row.nonce c = c := if_pos rfl
  have hs : ∑ j ∈ B.S, Layer.weight B.S j • (sh + Pi.single j₀ e : Fin N → Vec 5 Fq) j =
      ∑ j ∈ B.S, Layer.weight B.S j • sh j + Layer.weight B.S j₀ • e := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h => absurd hj₀ h)]
    simp
  rw [hr, hs, scale_add, smul_add, toRow_add, add_assoc]

/-- The error of `row_control` is not zero in a small case: one holder, the challenge `1` and an error of `1` in the first
coefficient move the sum of the nonce row by `8` in that coefficient. -/
theorem row_control_one (S : Finset (Fin 1)) (hS : S = univ) :
    toRow (8 • scale (Pi.single 0 1) (Layer.weight S 0 • (Pi.single 0 1 : Vec 5 Fq))) ≠ 0 := by
  have hw : Layer.weight S 0 = 1 := by
    subst hS
    unfold Layer.weight; rw [Finset.univ_unique]; exact Finset.prod_eq_one fun i hi => by simp at hi
  rw [hw, one_smul, one_scale]
  intro h
  have h0 := congrFun h 0
  simp [toRow] at h0
  revert h0
  decide

end GyreHelped.Witness.BlameControls

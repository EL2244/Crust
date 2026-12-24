import Stateless.Proof.Draw
import Stateless.Proof.Hides
import Common.Tools.Mean
/-! # A uniform view

The proof of the property `Uniform` of the generic core (Lemma 4, second part). The lacking nonce piece is drawn among those
with the rounding `g`, a set of `q^1280` points. On that set `ψ` and the rounding fix the piece, by coverage of the nonce,
and then `(w₁, ψ')` fix `b` and the dither (`early_inj`). So the map from the draw to the view is one to one between sets of
the same size, and a uniform draw gives a uniform view. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (NoncePiece View cOf given_unif_eq unif_map_inj)
open scoped BigOperators ENNReal

theorem update_at {α : Type} {n : ℕ} (X : Party → Fin n → α) (J : Party) (x : Fin n → α) (j : Party) (i : Fin n) :
    update X J x j i = update (fun j => X j i) J (x i) j := by
  by_cases h : j = J
  · subst h; simp
  · simp [h]

/-- The rounding of a nonce, place by place. -/
theorem gOf_update (X : Party → NoncePiece) (J : Party) (x : NoncePiece) (i : Fin (5 * 256)) :
    gOf (update X J x) i = roundNonce (update (fun j => X j i) J (x i)) := by
  simp only [gOf]
  congr 1
  funext j
  exact update_at X J x j i

section Hidden
/- Coverage, in `Proof.Cover`: the roundings and the sums modulo `q` fix the lacking pieces, and a rounding of the nonce
comes from `q^1280` lacking pieces. -/
variable (hw : ∀ (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)) {x y : ZMod (16 * q)},
    roundW x0 (update X J x) = roundW x0 (update X J y) →
      ∑ j, ((update X J x j).val : Fq) = ∑ j, ((update X J y j).val : Fq) → x = y)
  (hn : ∀ (J : Party) (X : Party → ZMod (8 * q)) {x y : ZMod (8 * q)},
    roundNonce (update X J x) = roundNonce (update X J y) →
      ∑ j, ((update X J x j).val : Fq) = ∑ j, ((update X J y j).val : Fq) → x = y)
  (hc : ∀ (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)), #{x : NoncePiece | gOf (update X J x) = g} = q ^ 1280)
include hw hn

/-- **The view fixes the lacking nonce piece and the lacking draw**, for nonce pieces with one rounding. -/
theorem view_inj (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Party → AttemptPiece) (mu : Bytes) :
    Injective fun p : {x : NoncePiece // gOf (update X J x) = g} × (Vec 6 Fq × Vec 6 (Fin 16)) =>
      viewOn H A s J (update X J p.1.1) P mu p.2.1 p.2.2 := by
  rintro ⟨⟨x, hx⟩, bu⟩ ⟨⟨x', hx'⟩, bu'⟩ h
  simp only at h
  have hxx : x = x' := by
    funext i
    have hr := congrArg Prod.fst h
    have hψ := congrArg (fun v : View => v.2.2 i) h
    simp only [viewOn, viewOf] at hψ hr
    rw [hr] at hψ
    have hs : ∑ j, ((update (fun j => X j i) J (x i) j).val : Fq) = ∑ j, ((update (fun j => X j i) J (x' i) j).val : Fq) := by
      simp only [← update_at]
      linear_combination hψ
    refine hn J (fun j => X j i) ?_ hs
    rw [← gOf_update, ← gOf_update, hx, hx']
  subst hxx
  have hbu : bu = bu' := early_inj hw H A s J (update X J x) P mu (by
    have := congrArg (fun v : View => (v.1, v.2.1)) h
    simpa only [update_idem] using this)
  rw [hbu]
include hc

/-- **Uniform**: on a uniform `b` the view is uniform, whatever the key, the hash and the adversary's choices. -/
theorem uniform_of : prep.Uniform := by
  intro H A s k g P mu
  obtain ⟨J, X⟩ := k
  obtain ⟨F, hFdef⟩ : ∃ F : Finset NoncePiece, F = univ.filter fun x => gOf (update X J x) = g := ⟨_, rfl⟩
  have hF : Fintype.card {x // x ∈ F} = q ^ 1280 := by rw [Fintype.card_coe, hFdef]; exact hc J X g
  have : Nonempty {x // x ∈ F} := by
    rw [← Fintype.card_pos_iff, hF]; positivity
  have hmem : ∀ x, x ∈ F ↔ gOf (update X J x) = g := fun x => by rw [hFdef]; simp
  let V : {x // x ∈ F} × (Vec 6 Fq × Vec 6 (Fin 16)) → View := fun p =>
    viewOn H A s J (update X J p.1.1) P mu p.2.1 p.2.2
  have hd : drawGiven J X g = (unif {x // x ∈ F}).map Subtype.val := by
    have hp : (fun x : NoncePiece => gOf (update X J x) = g) = fun x => x ∈ F := funext fun x => propext (hmem x).symm
    rw [drawGiven_given, hp]
    convert given_unif_eq (fun x : NoncePiece => x ∈ F)
  have e : (unif (Vec 6 Fq)).bind (prep.view H A s (J, X) g P mu) =
      (unif ({x // x ∈ F} × (Vec 6 Fq × Vec 6 (Fin 16)))).map V := by
    change (unif (Vec 6 Fq)).bind (fun b => (drawGiven J X g).bind fun x => (unif (Vec 6 (Fin 16))).map fun u =>
      viewOn H A s J (update X J x) P mu b u) = _
    rw [hd]
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map]
    rw [mean_unif_prod, mean_comm]
    refine mean_congr _ fun x _ => ?_
    rw [mean_unif_prod]
  rw [e]
  have inj : Injective V := by
    intro a b h
    have := view_inj hw hn H A s J X g P mu (a₁ := (⟨a.1.1, (hmem a.1.1).1 a.1.2⟩, a.2))
      (a₂ := (⟨b.1.1, (hmem b.1.1).1 b.1.2⟩, b.2)) h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  refine unif_map_inj inj ?_
  rw [Fintype.card_prod, hF]
  simp only [View, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring
end Hidden
end Stateless

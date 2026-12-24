import Rime.Mldsa87.Proof.BoxJoinLaw
import Rime.Mldsa87.Proof.BoxJoinRel
open Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
theorem share_cover (s : Pair) (i : Fin ρ.n) (E : Pieces ρ W) (S : SignerSet (Gs ρ W)) :
    shareOf (cover C' s i E) i S = (if i ∉ C'.1 then ρ.L / #(S.1 \ C'.1) else 0) • scaled s + shareOf (update E C' 0) i S := by
  have z : scaled 0 = 0 := by ext i <;> simp [scaled]
  simp only [shareOf, ← add_sum_erase _ _ (mem_univ C'), update_self, z, smul_zero, zero_add]
  congr 1
  · unfold cover; split_ifs <;> simp_all [Stamped.setting]
  · refine sum_congr rfl fun C hC => ?_
    unfold cover; split_ifs <;> simp [update_of_ne (ne_of_mem_erase hC)]
theorem sum_shares (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) (hw : ∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) (s : Pair)
    (S : SignerSet (Gs ρ W)) (E : Fin ρ.n → Pieces ρ W) :
    ∑ j ∈ honest S, shareOf (cover C' s j (E j)) j S = ρ.L • scaled s + ∑ j ∈ honest S, shareOf (update (E j) C' 0) j S := by
  rw [sum_congr rfl fun j _ => share_cover C' s j (E j) S, sum_add_distrib, ← sum_smul]
  congr 2
  have a : (honest S).filter (· ∉ C'.1) = S.1 \ C'.1 := by
    ext i; simp only [honest, mem_filter, mem_sdiff]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x => h.2 (hC x)⟩, h.2⟩⟩
  rw [← sum_filter, a, sum_const, smul_eq_mul]
  have hS : #S.1 = ρ.t := S.2
  have hC' : #C'.1 = ρ.t - 1 := C'.2
  have l₁ := le_card_sdiff C'.1 S.1
  have l₂ := card_le_card (sdiff_subset (s := S.1) (t := C'.1))
  have l₃ := card_le_card (sdiff_subset_sdiff (subset_univ S.1) (subset_refl C'.1))
  have l₄ := card_le_univ S.1
  rw [card_univ_sdiff, Fintype.card_fin] at l₃
  rw [Fintype.card_fin] at l₄
  change _ ≤ ρ.n - _ at l₃; change _ ≤ ρ.n at l₄; change #S.1 = ρ.t at hS; change #C'.1 = ρ.t - 1 at hC'
  exact Nat.mul_div_cancel' (hw _ (by omega) (le_min (by omega) (by omega)))
theorem sum_elim_images (a : Slot ρ W) (img : Fin W.qC → Img ρ) (k : Fin ρ.K) :
    (a.sum fun n => (img n).images k) = ∑ j ∈ honest a.S, ((a.mates j).elim Img.mute img).images k := by
  unfold Slot.sum; refine sum_congr rfl fun j _ => ?_
  cases a.mates j <;> rfl
theorem sum_law (hV : 0 < ρ.V) (hD : ρ.L ≠ 0) (hDq : (ρ.L : Fq) ≠ 0) (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1)
    (hw : ∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) (s : Front ρ W (Wait ρ W)) (sh : Fin ρ.n → Option (Pieces ρ W))
    (hs : s.shares = fun i => (sh i).map (cover C' s.k.s i)) (a : Slot ρ W) (tk : Fin W.qC) (i : Fin ρ.n) (hl : i ∈ honest a.S)
    (hi : a.mates i = some tk) (R : Fin ρ.m → Pair) (d : Tops ρ) (himg : s.x.img tk = .lead R d)
    (hpl : ∀ j ∈ honest a.S, j ≠ i → ∃ n R' w, a.mates j = some n ∧ s.x.img n = .plain R' w)
    (hload : ∀ j ∈ honest a.S, (sh j).isSome) (hfull : ∀ j ∈ honest a.S, (a.mates j).isSome) (k : Fin ρ.K) (u : Digits ρ)
    (c : Challenge) : sumOf O s a k u c = ((dataOf C' s sh tk a i).law O k u c).map fun Z =>
      modq Z.1 + scale c ((ρ.L : Fq)⁻¹ • modq (dataOf C' s sh tk a i).a.e.1) + a.mixed s.x.img u := by
  let E (j : Fin ρ.n) : Pieces ρ W := (sh j).getD 0
  let e : Pair := ∑ j ∈ honest a.S, shareOf (update (E j) C' 0) j a.S
  have hN : ∑ j ∈ honest a.S, s.share j a.S = ρ.L • scaled s.k.s + e := by
    rw [← sum_shares C' ht hC hw s.k.s a.S E]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hload j hj)
    simp only [Front.share, hs, hx, Option.map_some, Option.getD_some, E]
  have hfa : a.full s.x.img tk = some d := by
    rw [Slot.full, himg]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa using hfull⟩
  let W' (j : Fin ρ.n) : Vec 8 Fq := ((a.mates j).elim Img.mute s.x.img).images k
  have hY : ∀ j ∈ honest a.S, j ≠ i → ∀ v, ((a.mates j).elim Img.mute s.x.img).cell O s.k.A k u v ↔ v = W' j := by
    intro j hj hne v
    obtain ⟨n, R', w, hm, hp⟩ := hpl j hj hne
    simp only [W', hm, Option.elim_some, hp, Img.cell, Img.images]
  have hP : (a.sum fun n => (s.x.img n).images k) = ∑ j ∈ (honest a.S).erase i, W' j := by
    rw [sum_elim_images, ← add_sum_erase _ _ hl]
    simp only [hi, Option.elim_some, himg, Img.images, Pi.zero_apply, zero_add]
    rfl
  let cs : Pair := (scale c s.k.s.1, scale c s.k.s.2)
  have split : (fun z : Pair => modq z.1 + a.mixed s.x.img u + scale c ((ρ.L : Fq)⁻¹ • modq (ρ.L • scaled s.k.s + e).1)) =
      (fun Z : Pair => modq Z.1 + scale c ((ρ.L : Fq)⁻¹ • modq e.1) + a.mixed s.x.img u) ∘ Equiv.addRight cs := by
    funext z
    simp only [comp_apply, Equiv.coe_addRight]
    rw [add_right_comm, value_split hDq c s.k.s e z]
  unfold sumOf released
  rw [if_neg (by decide), hN, split, ← PMF.map_comp]
  congr 1
  rw [shift_law (h := #(honest a.S)) s.k.A c (card_pos.2 ⟨i, hl⟩) hV hD s.k.s e]
  · rfl
  · intro y
    rw [ev_iff hl _ W' hY s.k.A y]
    simp only [Ideal.Data.offset, dataOf, Opener.cell, hfa, Option.getD_some, Img.cell, hi, Option.elim_some, himg, hP]
    rw [Constants.image_add, Lemmas.OneRound.Lat.image_scale]
    constructor <;> intro h <;> convert h using 2 <;> abel
  · obtain ⟨v, hv⟩ := encode_onto (d k)
    obtain ⟨Z, hZ⟩ := Constants.image_surjective s.k.A (v + mix u (O.gad s.k.A) + (scale c (image s.k.A s.k.s) +
      ∑ j ∈ (honest a.S).erase i, W' j))
    refine ⟨Z, ?_⟩
    simp only [Ideal.Data.offset, dataOf, Opener.cell, hfa, Option.getD_some, hP, hZ]
    convert hv using 2; abel
end Rime.Mldsa87.Box.Join

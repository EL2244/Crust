import Refine.MoulinMajorityFull.Proof.PackedProgReadyGame
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} (γ : ℕ → Broadcast G)

theorem zipIdx_map_get {α β : Type} (l : List α) (f : α × ℕ → β) (u : ℕ) :
    (l.zipIdx.map f)[u]? = (l[u]?).map fun c => f (c, u) := by
  rw [List.getElem?_map]
  rcases h : l[u]? with _ | c
  · simp [List.getElem?_eq_none_iff.1 h]
  · have hu : u < l.length := (List.getElem?_eq_some_iff.1 h).1
    simp [List.getElem?_eq_getElem (by simpa using hu), (List.getElem?_eq_some_iff.1 h).2]

theorem less_tail (r : Broadcast G) (n : ℕ) (x : ℕ → Affine) {j : ℕ} (hj : Packed.ahead t n ≤ j) :
    (less t r n x)[j]? = ((claimsAt t n)[j - Packed.ahead t n]?).map fun c => ⟨c.pairs, c.v - x (j - Packed.ahead t n), 0⟩ := by
  unfold less
  rw [List.getElem?_append_right (by rw [leading_len]; exact hj), leading_len, zipIdx_map_get]
theorem less_lead (r : Broadcast G) (n : ℕ) (x : ℕ → Affine) {j : ℕ} (hj : j < Packed.ahead t n) :
    (less t r n x)[j]? = (leading t r n)[j]? := by
  unfold less
  rw [List.getElem?_append_left (by rw [leading_len]; exact hj)]

def givenAt (t : MoulinMajority.Task G) (e j : ℕ) : ℕ := j - if e = 6 then polysPerVector t else 0

theorem check_tail (ht : Ok t) {e j : ℕ} (h4 : 4 ≤ e) (h10 : e ≤ 10) (hj : Packed.ahead t e ≤ j) (hjs : j < openedIn t e) :
    checkAt t γ e j = [let x := (showsAt t (γ 3) e)[j]?.getD noClaim
      ⟨x.pairs, x.l - given t false e (givenAt t e j), 0⟩] := by
  have hlen := claims_len ht.facts coins_prof (n := e) (by simp; omega)
  have hu : j - Packed.ahead t e < (claimsAt t e).length := by
    rw [hlen, if_neg (by omega)]; simp only [openedIn, if_neg (show e ≠ 11 by omega)] at hjs; omega
  obtain ⟨c, hc⟩ : ∃ c, (claimsAt t e)[j - Packed.ahead t e]? = some c := ⟨_, List.getElem?_eq_getElem hu⟩
  simp only [checkAt, if_neg (show e ≠ 3 by omega), checkedAt, showsAt,
    if_pos (show e < 11 by omega), less_tail _ _ _ hj, hc, Option.map_some, Option.getD_some, List.cons.injEq, and_true]
  congr 1
  simp only [out, givenAt]
  have hi : (if e = 5 then polysPerVector t + (j - Packed.ahead t e) else j - Packed.ahead t e) = j - if e = 6 then polysPerVector t else 0 := by
    simp only [Packed.ahead] at hj ⊢
    by_cases h5 : e = 5
    · simp [h5] at hj ⊢; omega
    · by_cases h6 : e = 6 <;> simp [h5, h6] at hj ⊢
  rw [hi]; abel

theorem check_lead {e j : ℕ} (he : e = 5 ∨ e = 6) (hj : j < polysPerVector t) :
    checkAt t γ e j = [(showsAt t (γ 3) e)[j]?.getD noClaim] := by
  have ha : j < Packed.ahead t e := by simp only [Packed.ahead, if_pos he]; exact hj
  have h3 : e ≠ 3 := by omega
  simp only [checkAt, if_neg h3, checkedAt, showsAt, if_pos (show e < 11 by omega), less_lead _ _ _ ha]

theorem check_eleven (ht : Ok t) {j : ℕ} (hj : j < openedIn t 11) :
    checkAt t γ 11 j = [let x := (showsAt t (γ 3) 11)[j]?.getD noClaim
      ⟨x.pairs, x.l, fun s => (got t γ s j).2⟩] := by
  have hlen := claims_len ht.facts coins_prof (n := 11) (by simp)
  have hu : j < (claimsAt t 11).length := by
    rw [hlen]; simp only [openedIn, Packed.ahead] at hj; simpa using hj
  simp only [checkAt, if_neg (show (11 : ℕ) ≠ 3 by omega), checkedAt, showsAt, if_neg (show ¬ (11 : ℕ) < 11 by omega)]
  rw [zipIdx_map_get, List.getElem?_map, List.getElem?_eq_getElem hu]
  rfl

theorem shows_three {j : ℕ} (hj : j < roots t) :
    (showsAt t (γ 3) 3)[j]?.getD noClaim = ⟨[(plainValue t j, plainValue t j)], 0, 0⟩ := by
  simp [showsAt, hj]
end Refine.MoulinMajorityFull.Packed

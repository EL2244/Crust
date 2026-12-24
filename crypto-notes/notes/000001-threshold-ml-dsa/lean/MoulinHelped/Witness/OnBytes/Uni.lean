import MoulinHelped.Witness.OnBytes.UniSet
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness
variable {m r : ℕ}

def rosterOfShape (x : FitShape m) (c : Fin r) : ℕ := 3 * (m + (enum m r (x, c)).val)

theorem shapeOf_at (x : FitShape m) (c : Fin r) : shapeOf m r (m + (enum m r (x, c)).val) = x.1 := by
  have h : m ≤ m + (enum m r (x, c)).val ∧ m + (enum m r (x, c)).val - m < shapes m r := ⟨by omega, by simp⟩
  rw [shapeOf, dif_pos h]
  have e : (⟨m + (enum m r (x, c)).val - m, h.2⟩ : Fin (shapes m r)) = enum m r (x, c) := Fin.ext (by simp)
  rw [e, Equiv.symm_apply_apply]

theorem mem_C_iff (j : Party (uniSetup m r)) :
    j ∈ (uniSetup m r).corrupt ↔ m ≤ j.val / 256 ∧ (shapeOf m r (j.val / 256)).places[j.val % 256]? = some none := by
  rw [show (uniSetup m r).corrupt = univ.filter fun j => corrupt m r j.val from rfl, mem_filter]
  simp only [mem_univ, true_and, corrupt]

theorem host_at (j : Party (uniSetup m r)) (hb : ¬ j.val / 256 < m) {i : Fin m}
    (h : (shapeOf m r (j.val / 256)).places[j.val % 256]? = some (some i)) : ((uniKit m r).host j).val = 256 * i.val := by
  rw [uni_host_val]; unfold hostNat; rw [if_neg hb, h]

theorem shaped_at (x : FitShape m) (c : Fin r) : Shaped (uniKit m r) (hostSeat m r) (rosterOfShape x c) x.1 := by
  set q := (enum m r (x, c)).val with hq
  have hq' : q < shapes m r := (enum m r (x, c)).2
  have d3 : rosterOfShape x c / 3 = m + q := by simp only [rosterOfShape]; omega
  have m3 : rosterOfShape x c % 3 = 0 := by simp only [rosterOfShape]; omega
  have hs : rosterOfShape x c % 3 = 0 ∧ m ≤ rosterOfShape x c / 3 := ⟨m3, by omega⟩
  have hsh : shapeOf m r (rosterOfShape x c / 3) = x.1 := by rw [d3]; exact shapeOf_at x c
  have hb : rosterOfShape x c / 3 < m + shapes m r := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show (if _ then _ else _) = _; rw [if_pos hs, hsh]
  · show (if _ then _ else _) = _; rw [if_pos hs, hsh]
  · show (if _ then _ else _) = _; rw [if_pos hs, hsh]
  · rw [sort_on _ hb, List.map_ofFn]
    have hl : len m r (rosterOfShape x c / 3) (rosterOfShape x c % 3) = x.1.places.length := by
      unfold len size; rw [if_pos m3, if_neg (by omega), hsh]
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hl])
    intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_map]
    have hi : i < x.1.places.length := by rwa [List.length_map] at h2
    set j := seatAt (m := m) (r := r) (rosterOfShape x c) hb ⟨i, by rw [hl]; exact hi⟩ with hj
    have jd : j.val / 256 = m + q := by rw [hj, seatAt_div, d3]
    have hst : start m r (rosterOfShape x c / 3) (rosterOfShape x c % 3) = 0 := by unfold start; rw [if_pos m3]
    have jm : j.val % 256 = i := by
      rw [hj, seatAt_mod, hst]; simp
    have hp : (shapeOf m r (j.val / 256)).places[j.val % 256]? = some x.1.places[i] := by
      rw [jd, jm, shapeOf_at]; exact List.getElem?_eq_getElem hi
    show (if j ∈ (uniSetup m r).corrupt then none else some ((uniKit m r).host j)) = _
    cases hx : x.1.places[i] with
    | none =>
      rw [hx] at hp
      rw [if_pos ((mem_C_iff j).2 ⟨by omega, hp⟩)]
      rfl
    | some h =>
      rw [hx] at hp
      rw [if_neg (fun hc => by have := ((mem_C_iff j).1 hc).2; rw [hp] at this; simp at this)]
      congr 1
      apply Fin.ext
      rw [host_at j (by omega) hp]
      rfl

theorem universal' : Universal := by
  intro m r
  refine ⟨uniSetup m r, uniKit m r, hostSeat m r, uni_kit_ok, rfl, hostSeat_inj, uni_host_fixed, fun x hx => ?_⟩
  refine ⟨univ.image (fun c : Fin r => rosterOfShape ⟨x, hx⟩ c), ?_, ?_⟩
  · rw [card_image_of_injective]
    · simp
    · intro a b h
      simp only [rosterOfShape] at h
      have := (enum m r).injective (Fin.ext (by omega) : enum m r (⟨x, hx⟩, a) = enum m r (⟨x, hx⟩, b))
      exact (Prod.mk.inj this).2
  · intro ρ hρ
    obtain ⟨c, -, rfl⟩ := mem_image.1 hρ
    exact shaped_at ⟨x, hx⟩ c
end MoulinHelped.ByteMove.Wit

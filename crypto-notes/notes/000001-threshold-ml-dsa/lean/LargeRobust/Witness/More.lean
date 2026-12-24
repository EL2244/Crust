import LargeRobust.Witness.Met
import LargeRobust.Witness.Blame

/-! # Further plays on the true code, and a witness for candidates -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open LargeTables (Profile)
variable {p : Profile} {W : Wires p} {C C' S : Finset p.Party} {msg : Bytes} {h : p.Party} {c : Chal} {H : Bytes → Out} {key : Key} {Q : ℕ}

/-- The premises of Candidates are met and the count is tight, at N = 4, f = 1 and d = 2. -/
theorem candidates_met : let y : Fin 4 → ℚ := fun j => if j = 0 then 2 else 0; let P : ℚ[X] := (.X - .C 2) * (.X - .C 3)
    4 - 1 ≤ #({0, 1, 2} : Finset (Fin 4)) ∧ P.natDegree ≤ 2 ∧ (∀ j ∉ ({0} : Finset (Fin 4)), y j = (0 : ℚ[X]).eval ((counting 4).x j)) ∧
    (∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), y j = P.eval ((counting 4).x j)) ∧ P ≠ 0 ∧ #(({0, 1, 2} : Finset (Fin 4)) ∩ {0}) = 4 - 1 - 2 := by
  refine ⟨by decide, Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]), fun j hj => by simpa using hj, ?_,
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _), by decide⟩
  simp [counting]; norm_num

/-- At a refusal one honest holder votes pass on a false polynomial with the value 1. Beside f corrupt holders this vote counts f + 1, so only the N - f votes of (E4)
hold the refused response back. -/
theorem false_pass (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) (hC : #C = p.f) (pos : 1 ≤ p.f) :
    let R : W.E[X] := through W.ptsE W.slotE C' 0 + .C (W.slotE - W.ptsE.x h)⁻¹ * (.X - .C (W.ptsE.x h))
    Plays C C' H key Q (upToRelease (W := W) C C' S msg h ++ (burns C S (held S msg h) S ++
      [fun B => .dispute h (held S msg h B) univ, fun B => .pass h (held S msg h B) R])) fun B V =>
      ∃ v : View W, v.chal = some c ∧ ¬ V.Bit v.kit (W.tr (V.value key v.attempt v.kit c)) ∧ .pass v R ∈ B.votes h ∧ B.All h v.list (.burnt v) ∧
        B.Counts C ({h} ∪ C) (p.f + 1) (.pass v R) := by
  intro R
  have s := setting b hS hh
  have hc := (mem_sdiff.1 hh).2
  have g := through_spec s.slot.2 C' (0 : W.E)
  have u : W.slotE - W.ptsE.x h ≠ 0 := (s.slot.2 h).ne_zero
  have deg : R.natDegree ≤ p.f := (Polynomial.natDegree_add_le ..).trans (max_le (g.1.trans s.card)
    ((Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_sub_C_le _).trans pos)))
  have val : R.eval W.slotE = 1 := by simp [R, g.2.1, inv_mul_cancel₀ u]
  refine Leads.plays <| toRelease s e False fun B V a no => burntThird s (big b) rfl a fun B' a' => ?_
  set v : View W := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c))) with hv
  have bn := burnt_after (C := C) (o := third C S msg c (V.base.coins 0) (through W.pts W.slot C' (V.value key 0 0 c))) (v := v)
  have l₀ : B'.lists h 0 = some v := by
    rw [a'.lists]; simp only [if_neg hc, third, if_pos hh, Own.burn, Own.vote, Own.markAll, hv, sent_lists]
  have m : B'.All h v.list (.burnt v) := a'.all.2 (bn h hc).1
  refine .gives (B' := { B' with told := update B'.told h (insert v (B'.told h)) }) a'.key (by
    rw [held, l₀]; exact gives_tell nofun m (a'.counts fun j hj => (bn j hj).2)) ?_
  refine .gives (B' := Book.vote { B' with told := update B'.told h (insert v (B'.told h)) } h (.pass v R)) a'.key (by
    rw [held, show Book.lists _ h 0 = some v from l₀]
    refine gives_pass (by simp) m (fun R' => by change _ ∉ B'.votes h; rw [a'.votes]; exact no_pass hc R') deg (.inl val) (.inl ?_)
    rw [Option.getD_some, hv, number_through s]; erw [if_neg no.1]; simp [R, g.2.2]) (.nil ⟨v, rfl, no.1, by simp [Book.vote], m, ?_, fun i hi => ?_⟩)
  · rw [card_union_of_disjoint (disjoint_singleton_left.2 hc), card_singleton, hC]; omega
  · rw [mem_singleton.1 ((mem_union.1 (mem_sdiff.1 hi).1).resolve_right (mem_sdiff.1 hi).2)]; simp [Book.vote]

/-- One honest signer sends Release on a false P that meets its point, and burns on it. Beside f corrupt holders this vote counts f + 1, so only the N - f votes of (E2)
hold back the bit on a false polynomial. -/
theorem false_burn (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) (hC : #C = p.f) (pos : 1 ≤ p.f) :
    Plays C C' H key Q (upToNumber (W := W) C S msg h id ++ [fun B => .release h 0 (truth C' B + (.X - .C (W.pts.x h))), fun B => .burn h (held S msg h B) ∅]) fun B V =>
      ∃ v : View W, ∃ P ∈ v.poly, P.eval W.slot = V.value key v.attempt v.kit c + (W.slot - W.pts.x h) ∧ IsUnit (W.slot - W.pts.x h) ∧ B.All h v.list (.burnt v) ∧
        B.Counts C ({h} ∪ C) (p.f + 1) (.burn v) := by
  have s := setting b hS hh
  refine Leads.plays <| toNumber s e True id fun B V a _ => ?_
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  have hc := (mem_sdiff.1 s.last).2
  set P' := through W.pts W.slot C' (V.value key 0 0 c) + (.X - .C (W.pts.x h)) with hP
  set v : View W := viewOf S msg c (V.base.coins 0) (some P') with hv
  have deg : P'.natDegree ≤ p.f := (Polynomial.natDegree_add_le ..).trans (max_le (g.1.trans s.card) ((Polynomial.natDegree_X_sub_C_le _).trans pos))
  have z : own B h = _ := (a.own h).trans (if_pos s.last)
  have a₁ := a.changed (changes_send (v := v) z)
  refine .gives (B' := B.send h v) a.key (by
    rw [truth_eq a.records]
    exact gives_release (S := S) (msg := msg) (t := V.base.coins 0) (by rw [a.lists, second, if_pos s.last]; exact sent_lists ..)
      (.inl (a.all.2 (joined_marks (by rw [second, if_pos s.last]; rfl)))) (.inr ⟨_, by rw [a.records]; exact update_self .., _, rfl, rfl, rfl⟩) deg (by simp [hP, g.2.2])) ?_
  have l₁ : (B.send h v).lists h 0 = some v := by rw [a₁.lists, update_self]; exact sent_lists ..
  have a₂ := a₁.changed (changes_burn (v := v) ((a₁.own h).trans (update_self ..)))
  refine .gives (B' := ((B.send h v).burning h v).2) a₁.key (by
    rw [held, l₁]; exact gives_burn (.inl ⟨nofun, l₁, a₁.all.2 (joined_marks (by rw [update_self]; rfl))⟩)) (.nil ⟨v, P', rfl, ?_, s.slot.1 h, ?_, ?_, fun i hi => ?_⟩)
  · simp [hP, g.2.1, hv, viewOf, View.attempt, View.kit, listOf]
  · exact a₂.all.2 (by rw [update_self]; exact (burn_burnt _).1)
  · rw [card_union_of_disjoint (disjoint_singleton_left.2 hc), card_singleton, hC]; omega
  · rw [mem_singleton.1 ((mem_union.1 (mem_sdiff.1 hi).1).resolve_right (mem_sdiff.1 hi).2), a₂.votes, update_self]; exact (burn_burnt _).2

/-- A dispute on d₃ after missing messages: one signer alone has sent Release, and all others burn on f + 1 votes and their own points. -/
theorem missing_release (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) (hC : #C = p.f) (sub : C ⊆ S) :
    Plays C C' H key Q (upToNumber (W := W) C S msg h id ++ ((fun B => .release h 0 (truth C' B)) :: (fun B => .burn h (held S msg h B) ∅) ::
      ((Cᶜ.erase h).toList.map (fun j B => .burn j (held S msg h B) ({h} ∪ C)) ++ []))) fun B _ =>
      ∃ v : View W, v.poly ≠ none ∧ B.Quorum C (.burn v) ∧ ∀ j ≠ h, v ∉ B.called j := by
  have s := setting b hS hh
  refine Leads.plays <| toNumber s e True id fun B V a _ => ?_
  have g := through_spec s.slot.1 C' (V.value key 0 0 c)
  have hc := (mem_sdiff.1 s.last).2
  set P' := through W.pts W.slot C' (V.value key 0 0 c) with hP
  set v : View W := viewOf S msg c (V.base.coins 0) (some P') with hv
  have deg : P'.natDegree ≤ p.f := g.1.trans s.card
  have z : own B h = _ := (a.own h).trans (if_pos s.last)
  have a₁ := a.changed (changes_send (v := v) z)
  refine .gives (B' := B.send h v) a.key (by
    rw [truth_eq a.records]
    exact gives_release (S := S) (msg := msg) (t := V.base.coins 0) (by rw [a.lists, second, if_pos s.last]; exact sent_lists ..)
      (.inl (a.all.2 (joined_marks (by rw [second, if_pos s.last]; rfl)))) (.inr ⟨_, by rw [a.records]; exact update_self .., _, rfl, rfl, rfl⟩) deg (g.2.2 h)) ?_
  have l₁ : (B.send h v).lists h 0 = some v := by rw [a₁.lists, update_self]; exact sent_lists ..
  have a₂ := a₁.changed (changes_burn (v := v) ((a₁.own h).trans (update_self ..)))
  refine .gives (B' := ((B.send h v).burning h v).2) a₁.key (by
    rw [held, l₁]; exact gives_burn (.inl ⟨nofun, l₁, a₁.all.2 (joined_marks (by rw [update_self]; rfl))⟩)) ?_
  refine Leads.loop a₂ _ (fun j => (second C S msg c (V.base.coins 0) j).burn v) _ (fun j hj B' o' a' z out _ => ?_) fun B' a' => .nil ⟨v, nofun, ⟨_, a'.counts fun j hj => ?_⟩, fun j ne => ?_⟩
  · obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have z := z.trans ((update_of_ne ne ..).trans (update_of_ne ne ..))
    have oh := (out h (notMem_erase _ _)).trans (update_self ..)
    rw [held_eq (x := o' h) (v := v) (by rw [oh]; simp only [Own.burn, Own.vote, Own.markAll, hv, sent_lists]) B' (a'.lists h)]
    refine ⟨_, _, gives_burn' ?_ (.inr ⟨union_subset (singleton_subset_iff.2 (mem_sdiff.1 s.last).1) sub,
      by rw [card_union_of_disjoint (disjoint_singleton_left.2 hc), card_singleton, hC]; omega, fun i hi => ?_⟩) deg (.inl (g.2.2 j)), changes_burn ((a'.own j).trans z)⟩
    · by_cases m : j ∈ S
      · have z := z.trans (if_pos (mem_sdiff.2 ⟨m, mem_compl.1 hj⟩))
        exact .inl ⟨by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩
      · exact .inr (a'.witness s.size (z.trans (outside (mem_sdiff.2 ⟨hj, m⟩))) _)
    · rw [mem_singleton.1 ((mem_union.1 (mem_sdiff.1 hi).1).resolve_right (mem_sdiff.1 hi).2), a'.votes, oh]; exact .inl rfl
  · by_cases m : j = h
    · subst m; simp only [notMem_erase, if_false, update_self]; exact .inl rfl
    · simp only [mem_erase.2 ⟨m, mem_compl.2 hj⟩, if_true]; exact .inl rfl
  · rw [a'.called]
    simp only [update_of_ne ne, second, stocks]
    split_ifs <;> simp [Own.burn, Own.vote, Own.markAll, Own.send, joined, Own.fresh, Own.blank, hv, viewOf]

end LargeRobust.Witness

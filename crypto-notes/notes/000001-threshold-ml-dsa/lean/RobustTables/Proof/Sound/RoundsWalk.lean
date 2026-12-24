import RobustTables.Proof.Sound.RoundsViews

/-! # Progress: the record of a list stays true over a request -/
noncomputable section
namespace RobustTables.Sound.Rounds
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z}
  {w : X.Walk} {toss : Toss} {D : List Fp} {n : ℕ} {new : List Chal} {m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags}

theorem padded_beside {l : Listing p} (b : Beside Z l u u') (v : View p) (chals : List Chal) (j : p.Party) :
    padded C C' key g u'.2.2.1.desk u'.2.2.2 v chals j = padded C C' key g u.2.2.1.desk u.2.2.2 v chals j := by
  simp only [padded, terms, b.setting, b.values]
theorem laid_beside {l l' : Listing p} (b : Beside Z l u u') (h : Laid u.2.2.1.desk l') : Laid u'.2.2.1.desk l' := by
  unfold Laid at *; rwa [b.named]
theorem pickAt_kept {V V' : Vault p} {l : Listing p} (k : Kept l V V') {i : ℕ} {c : Chal} (h : PickAt key g V l toss i c) : PickAt key g V' l toss i c := by
  obtain ⟨x, y, r, h1, h2, h3⟩ := h
  exact ⟨x, y, r, h1, k.2.2 _ _ h2, h3⟩
theorem chained_beside {l : Listing p} (b : Beside Z l u u') (h : Chained C C' g w u.2.2.1.desk) : Chained C C' g w u'.2.2.1.desk := by
  simpa only [Chained, chainAt, seedOf, b.setting] using h
theorem walking_beside (h : Walking C C' key g Z toss D w u) (b : Beside Z w.view.list u u') (h1 : Holding C w.view w.chals u'.2.2.1)
    (h2 : Opened C w.view w.chals u'.2.2.1) : Walking C C' key g Z toss D w u' :=
  { h with
    laid := laid_beside b h.laid, holding := h1, opened := h2
    opens := fun j hj => by rw [padded_beside b]; exact h.opens j hj
    last := by rw [b.setting]; exact h.last
    fixed := by rw [b.fixed]; exact h.fixed
    picks := fun k hk => pickAt_kept (b.kept _) (h.picks k hk)
    refused := fun k hk => (h.refused k hk).kept (b.kept _) }
theorem walking_quiet (h : Walking C C' key g Z toss D w u) (q : Quiet g Z u u') : Walking C C' key g Z toss D w u' :=
  walking_beside h (q.beside _) (by rw [q.held]; exact h.holding) (by rw [q.held]; exact h.opened)

theorem due_gate (j l) : (due w toss D n m j).1 l = if sent (more w.view toss (D, n)) = 0 ∧ 0 < done (more w.view toss (D, n)) ∧ l ∈ w.view.list.signers then
    (m j).1.1.1 l else 0 := rfl
theorem due_mask (j) (i : Fin 16) : (due w toss D n m j).2.1 i = if Masked (more w.view toss (D, n)) i then (m j).1.1.2.1 i else 0 := rfl
theorem due_guard (j l) : (due w toss D n m j).2.2.1 l = if sent (more w.view toss (D, n)) < done (more w.view toss (D, n)) ∧ l ∈ keepers w.view.list.signers then
    (m j).1.1.2.2.1 l else 0 := rfl
theorem total_gate (l) : (total w toss D n m).1 l = ∑ j ∈ w.view.list.signers, (due w toss D n m j).1 l := by
  simp only [total, Prod.fst_sum, Finset.sum_apply]
theorem total_mask (i) : (total w toss D n m).2.1 i = ∑ j ∈ w.view.list.signers, (due w toss D n m j).2.1 i := by
  simp only [total, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
theorem total_guard (l) : (total w toss D n m).2.2.1 l = ∑ j ∈ w.view.list.signers, (due w toss D n m j).2.2.1 l := by
  simp only [total, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
theorem total_unmasked {i : Fin 16} (h : ¬ Masked (more w.view toss (D, n)) i) : (total w toss D n m).2.1 i = 0 := by
  simp only [total_mask, due_mask, if_neg h, sum_const_zero]
theorem after_coin (j) : ((after w toss D n new m).opens j).1 = (w.opens j).1 := add_zero _
theorem after_gate (j l) : ((after w toss D n new m).opens j).2.1 l = (w.opens j).2.1 l + (due w toss D n m j).1 l := rfl
theorem after_mask (j i) : ((after w toss D n new m).opens j).2.2.1 i = (w.opens j).2.2.1 i + (due w toss D n m j).2.1 i := rfl
theorem after_guard (j) (i : Fin 16) : ((after w toss D n new m).opens j).2.2.2.1 i =
    (w.opens j).2.2.2.1 i + if i.val = sent (more w.view toss (D, n)) then (due w toss D n m j).2.2.1 else 0 := rfl

theorem below_spread (h : ℕ) (v : View p) (a b c) : below h (spread (X := X) (.step v) (a, b, c, 0)) = spread (.step v) (a, b, c, 0) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  exact ite_self _
/-- The open entries of an honest message are its padded terms. -/
theorem spread_due {W : Desk X.R} {V : Vault p} {chals : List Chal} {j : p.Party} (s : Stepped C C' key g W V (more w.view toss (D, n)) chals j (m j)) :
    spread (.step (more w.view toss (D, n))) ((due w toss D n m j).1, (due w toss D n m j).2.1, (due w toss D n m j).2.2.1, 0) =
      below (done w.view) (spread (.step (more w.view toss (D, n)))
        (paddedAt C C' key g W V (g.secrets w.view.list) chals j (.step (more w.view toss (D, n))))) := by
  obtain ⟨e1, e2, e3⟩ := s.terms
  have a1 : (due w toss D n m j).1 = (paddedAt C C' key g W V (g.secrets w.view.list) chals j (.step (more w.view toss (D, n))) : Terms X.R).1 := by
    funext l; rw [due_gate, e1]; simp only [paddedAt, Label.gather]; split <;> rfl
  have a2 : (due w toss D n m j).2.1 = (paddedAt C C' key g W V (g.secrets w.view.list) chals j (.step (more w.view toss (D, n))) : Terms X.R).2.1 := by
    funext l; rw [due_mask, e2]; simp only [paddedAt, Label.gather]; split <;> rfl
  have a3 : (due w toss D n m j).2.2.1 = (paddedAt C C' key g W V (g.secrets w.view.list) chals j (.step (more w.view toss (D, n))) : Terms X.R).2.2.1 := by
    funext l; rw [due_guard, e3]; simp only [paddedAt, Label.gather]; split <;> rfl
  rw [a1, a2, a3]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  show (0 : p.Party → X.R.K) = if i.val < done w.view then _ else 0
  split
  · funext l
    refine (if_neg fun h => ?_).symm
    have := h.1.1; rw [sent_more] at this; omega
  · rfl

theorem numbers_after (h : Walking C C' key g Z toss D w u) (i : Fin 16) :
    ∑ j ∈ w.view.list.signers, ((after w toss D n new m).opens j).2.2.1 i = (w.view.steps.flatMap (·.1) ++ D ++ reply w toss D n m).getD i 0 := by
  obtain ⟨n1, n2, n3⟩ := h.numbers
  have len : (w.view.steps.flatMap (·.1) ++ D).length = w.chals.length := by rw [List.length_append]; omega
  have d : done (more w.view toss (D, n)) = w.chals.length := by rw [done_more, h.length]
  simp only [after_mask, sum_add_distrib, n3, ← total_mask]
  by_cases c : i.val < w.chals.length
  · rw [total_unmasked fun k => by have := k.1; omega, add_zero, List.getD_append _ (reply w toss D n m) _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by omega), zero_add, List.getD_append_right _ _ _ _ (by omega), len]
    by_cases c' : i.val < w.chals.length + n
    · rw [List.getD_eq_getElem _ _ (by simp only [reply, List.length_map, List.length_range']; omega)]
      simp only [reply, List.getElem_map, List.getElem_range']
      refine congrArg _ (Fin.ext ?_)
      rw [ofNat_val (by omega)]; omega
    · rw [List.getD_eq_default _ _ (by simp only [reply, List.length_map, List.length_range']; omega)]
      refine total_unmasked fun k => c' ?_
      have := k.2
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← h.length] at this
      exact this

theorem walking_after (ps : PaddedStep) (h : Walking C C' key g Z toss D w u) (hh : w.height = done w.view) (b : Beside Z w.view.list u u')
    (hn : new.length = n) (len : w.chals.length + n ≤ w.view.list.positions.length)
    (picks : ∀ k < n, PickAt key g u.2.2.2 w.view.list toss (w.chals.length + k) (new.getD k 0))
    (h1 : Holding C (more w.view toss (D, n)) (w.chals ++ new) u'.2.2.1) (h2 : Opened C (more w.view toss (D, n)) (w.chals ++ new) u'.2.2.1)
    (s : ∀ j ∈ w.view.list.signers \ C, Stepped C C' key g u'.2.2.1.desk u'.2.2.2 (more w.view toss (D, n)) (w.chals ++ new) j (m j)) :
    Walking C C' key g Z toss (reply w toss D n m) (after w toss D n new m) u' := by
  have P j := (ps p X C C' key u'.2.2.1.desk u'.2.2.2 g j).2 w.view toss (D, n) w.chals new h.toss_eq h.length
  have d : done (more w.view toss (D, n)) = w.chals.length := by rw [done_more, h.length]
  have le : done w.view ≤ w.chals.length := by rw [h.length]; exact done_le _
  have sum : ((more w.view toss (D, n)).steps.map (·.2)).sum = w.chals.length + n := by
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← h.length]
  obtain ⟨n1, n2, -⟩ := h.numbers
  refine { form := h.form, laid := laid_beside b h.laid, within := ⟨sum.trans_le len, h.within.2⟩, holding := h1, height := ?_, opens := fun j hj => ?_
           last := ?_, fixed := by rw [b.fixed]; exact h.fixed, opened := h2, toss_eq := fun _ => rfl, length := ?_, picks := fun k hk => ?_, low := ?_
           refused := fun k hk => (h.refused k hk).kept (b.kept _), shut := fun j => ?_, coin := ?_, numbers := ⟨?_, ?_, fun i => ?_⟩
           gates := fun e j => ?_, guards := fun i hi j => ?_ }
  · show w.height ≤ done (more w.view toss (D, n)); omega
  · show w.opens j + _ = below w.height (padded C C' key g _ _ (more w.view toss (D, n)) (w.chals ++ new) j)
    rw [(P j).1, After.below_add, padded_beside b, ← h.opens j hj, spread_due (s j hj), hh]
  · refine (Nat.eq_zero_or_pos w.height).imp id fun pos j hj => ?_
    show w.last j = Setting.chain C' _ (bodyView (more w.view toss (D, n)) (w.height - 1)) _ (.ofNat 16 (w.height - 1)) j
    rw [(P j).2.2.2 _ (by omega), b.setting]
    exact (h.last.resolve_left pos.ne') j hj
  · show (w.chals ++ new).length = _
    rw [List.length_append, hn]; exact sum.symm
  · show PickAt key g _ w.view.list toss k ((w.chals ++ new).getD k 0)
    refine pickAt_kept (b.kept _) ?_
    by_cases c : k < w.chals.length
    · rw [List.getD_append _ _ _ _ c]; exact h.picks k c
    · have hk' : k < (w.chals ++ new).length := hk
      rw [List.length_append] at hk'
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have := picks (k - w.chals.length) (by omega)
      rwa [show w.chals.length + (k - w.chals.length) = k by omega] at this
  · show sent (more w.view toss (D, n)) ≤ w.height; rw [sent_more, hh]
  · show below w.height (w.opens j + _) = w.opens j + _
    rw [After.below_add, h.shut, below_spread]
  · simp only [after_coin]; exact h.coin
  · show ((w.view.steps ++ [(D, n)]).flatMap (·.1)).length = done (more w.view toss (D, n))
    simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]; omega
  · show _ + done (more w.view toss (D, n)) = (w.chals ++ new).length
    simp only [reply, List.length_map, List.length_range', List.length_append]; omega
  · refine (numbers_after h i).trans ?_
    show _ = ((w.view.steps ++ [(D, n)]).flatMap (·.1) ++ _).getD _ _
    simp only [List.flatMap_append, List.flatMap_singleton]
  · have e' : done (more w.view toss (D, n)) = 0 := e
    funext l
    rw [after_gate, h.gates (by omega), due_gate, if_neg fun k => by omega]; exact add_zero _
  · have hi' : done (more w.view toss (D, n)) ≤ i := hi
    rw [after_guard, h.guards i (by omega), zero_add]
    split
    · funext l; rw [due_guard, if_neg fun k => by omega]; rfl
    · rfl

end RobustTables.Sound.Rounds

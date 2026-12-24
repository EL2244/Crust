import Rime.Estimates.Repair.Proof.ToolLastRel
import Rime.Estimates.Repair.Proof.ToolLastSolve
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

variable (K L D) in
abbrev finS : Bool → Sv K L D → ℝ≥0∞ := fun r t => indB (r && t.2.2.2.1 && !t.2.2.2.2)
variable (K L D) in
abbrev finW (v j : ℕ) : Bool → St K L D → ℝ≥0∞ := fun r t => indB (r && !t.2.2.1 && decide (Done v j t.1))
theorem upd_at {Z : Type} {V : Z → Type} {T : Tab V} {z z' : Z} {v : V z'} (h : T z' = some v) (ne : z ≠ z')
    (w : Option (V z)) : update T z w z' = some v := by
  rw [update_of_ne ne.symm]; exact h
abbrev Two' (lv : L) (dj : D) : L ⊕ L × D → Prop := fun z => z = .inl lv ∨ z = .inr (lv, dj)
theorem after {v j : ℕ} {β : Bool} {x : Dig} {m u : Key} {lv : L} {dj : D} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {TS TW : Tb L D} {f : Bool} {e : List (ℕ × ℕ)}, Done v j s → s.again lv dj ≠ none →
    s.given lv (inp K β x m u).2.1 ≠ none → lv ∈ s.keys → s.keys.idxOf lv = v → TW (.inl lv) = some x →
    Agree (Two' lv dj) TW TS →
    val (solving K a b v j (opener K x m)) (finS K L D) p (s, TS, inp K β x m u, true, f) =
      val (world K a b (unifAt v j β) true) (finW K L D v j) p (s, TW, f, e) := by
  induction p with
  | ret r => intro s TS TW f e hd hm hg hl hi hx hT; simp [finS, finW, hd]
  | draw p k ih =>
    intro s TS TW f e hd hm hg hl hi hx hT
    simp only [val_draw]; exact congrArg _ (funext fun w => ih w hd hm hg hl hi hx hT)
  | ask z k ih =>
    intro s TS TW f e hd hm hg hl hi hx hT
    have ne (l : L) (h : l ≠ lv) : ¬ Two' (D := D) lv dj (.inl l) := by simp [Two', h]
    have ne' (l : L) (d : D) (h : l ≠ lv) : ¬ Two' lv dj (.inr (l, d)) := by simp [Two', h]
    have nl (l : L) (h : l ≠ lv) : (Sum.inl l : L ⊕ L × D) ≠ .inl lv := by simpa using h
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, solving, world]
    · by_cases g : l ∈ s.keys ∨ s.keys.length < a
      · rw [if_pos g, if_pos g]
        have gr := grows_add s l
        have hl' := (gr.1 lv hl).1
        have hi' : (s.add l).keys.idxOf lv = v := (gr.1 lv hl).2.trans hi
        by_cases el : l = lv
        · subst el
          rw [if_pos ((idx_add_iff hl hi).mpr rfl), tab_some _ hx, PMF.pure_map, avg_pure, avg_pure]
          exact ih _ (gr.done hd) hm hg hl' hi' hx hT
        · rw [if_neg (fun h => el ((idx_add_iff hl hi).mp h)), avg_map, avg_map]
          exact avg_tab_same _ (hT _ (ne l el)).symm _ _ (fun w _ => ih _ (gr.done hd) hm hg hl' hi' hx hT)
            (fun _ w => ih _ (gr.done hd) hm hg hl' hi' (upd_at hx (nl l el) (some w)) (hT.update _ _))
      · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ hd hm hg hl hi hx hT
    · rcases ha : s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · rw [if_pos g, if_pos g]
          obtain ⟨l', hl', hi', hc'⟩ := hd
          have e' : l' = lv := (idx_iff hl hi hl').mp hi'
          subst e'
          have nc : ¬(s.keys.idxOf l = v ∧ s.count l = j) := by
            rintro ⟨h1, h2⟩; have := (idx_iff hl hi g.1).mp h1; subst this; omega
          rw [if_neg nc]
          have gr (q : K.CT × Key) := grows_made s (l, d, q)
          have hm' (q : K.CT × Key) : ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).again l' dj ≠ none := by
            rw [again_snoc_ne hm]; exact hm
          have hg' (q : K.CT × Key) :
              ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).given l' (inp K β x m u).2.1 ≠ none := by
            rw [given_snoc_ne hg]; exact hg
          have hd' (q : K.CT × Key) : Done v j ({ s with made := s.made ++ [(l, d, q)] } : Book K L D) :=
            (gr q).done ⟨l', hl', hi', hc'⟩
          by_cases el : l = l'
          · subst el
            have u1 : unifAt v j β (s.keys.idxOf l) (s.count l) = false := by
              simp only [unifAt, hi, decide_eq_false_iff_not]; omega
            have u2 : ¬(s.keys.idxOf l < v ∨ s.keys.idxOf l = v ∧ s.count l < j) := by rw [hi]; omega
            have nd : ¬ Two' l dj (.inr (l, d)) := fun h => h.elim (by simp) fun h => hm (by
              simp only [Sum.inr.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ha)
            rw [if_pos hi, PMF.pure_bind, tab_some _ hx, PMF.pure_bind]
            simp only [avg_map, u1, u2, if_false, Bool.false_eq_true, inp]
            exact avg_tab_same _ (hT _ nd).symm _ _ (fun w _ => ih _ (hd' _) (hm' _) (hg' _) hl hi hx hT)
              (fun _ w => ih _ (hd' _) (hm' _) (hg' _) hl hi (upd_at hx (by simp) (some w)) (hT.update _ _))
          · have hi2 : s.keys.idxOf l ≠ v := fun h => el ((idx_iff hl hi g.1).mp h)
            rw [if_neg hi2]
            simp only [avg_map, avg_bind', unifAt, hi2, false_and, or_false, decide_eq_true_eq]
            refine avg_tab_same _ (hT _ (ne l el)).symm _ _ (fun w1 _ => ?_) (fun _ w1 => ?_)
            · exact avg_tab_same _ (hT _ (ne' l d el)).symm _ _ (fun w2 _ => ih _ (hd' _) (hm' _) (hg' _) hl hi hx hT)
                (fun _ w2 => ih _ (hd' _) (hm' _) (hg' _) hl hi (upd_at hx (by simp) (some w2)) (hT.update _ _))
            · exact avg_tab_same _ ((hT.update _ _) _ (ne' l d el)).symm _ _
                (fun w2 _ => ih _ (hd' _) (hm' _) (hg' _) hl hi (upd_at hx (nl l el) (some w1)) (hT.update _ _))
                (fun _ w2 => ih _ (hd' _) (hm' _) (hg' _) hl hi (upd_at (upd_at hx (nl l el) (some w1)) (by simp) (some w2))
                  ((hT.update _ _).update _ _))
        · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ hd hm hg hl hi hx hT
      · simp only [avg_pure]; exact ih _ hd hm hg hl hi hx hT
    · by_cases g : l ∈ s.keys
      · rw [if_pos g, if_pos g]
        simp only [↓reduceIte]
        have gr := grows_seen s (l, ct)
        rcases hgv : s.given l ct with _ | q
        · by_cases el : l = lv
          · subst el
            have hne : ct ≠ (inp K β x m u).2.1 := fun h => hg (h ▸ hgv)
            rw [if_pos hi, tab_some _ hx, PMF.pure_map, avg_pure, avg_pure]
            simp only [opener, inp] at hne ⊢
            rw [if_neg hne]; simp only [Option.isNone_some, Bool.or_false]
            exact ih _ (gr.done hd) hm hg hl hi hx hT
          · rw [if_neg (fun h => el ((idx_iff hl hi g).mp h)), avg_map, avg_map]
            exact avg_tab_same _ (hT _ (ne l el)).symm _ _ (fun w _ => ih _ (gr.done hd) hm hg hl hi hx hT)
              (fun _ w => ih _ (gr.done hd) hm hg hl hi (upd_at hx (nl l el) (some w)) (hT.update _ _))
        · simp only [avg_pure]; exact ih _ (gr.done hd) hm hg hl hi hx hT
      · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ hd hm hg hl hi hx hT
end Rime.Estimates.Repair.Last

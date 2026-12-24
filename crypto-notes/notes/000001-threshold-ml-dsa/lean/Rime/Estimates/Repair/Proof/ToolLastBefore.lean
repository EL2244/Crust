import Rime.Estimates.Repair.Proof.ToolLastAfter
import Rime.Estimates.Repair.Proof.ToolLastMid
import Rime.Estimates.Repair.Proof.ToolLastSdead
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem unifAt_self (v j : ℕ) (β : Bool) : unifAt v j β v j = !β := by cases β <;> simp [unifAt]
theorem before {v j : ℕ} {β : Bool} {x : Dig} {lv : L} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {TS TW : Tb L D} {f : Bool} {e : List (ℕ × ℕ)}, One v j lv s → TW (.inl lv) = some x →
    Agree (· = .inl lv) TW TS → (∀ l d, s.again l d = none → TW (.inr (l, d)) = none) →
    avg (unif (Key × Key)) (fun w => val (solving K a b v j (opener K x w.1)) (finS K L D) p (s, TS, inp K β x w.1 w.2, false, f)) =
      val (world K a b (unifAt v j β) true) (finW K L D v j) p (s, TW, f, e) := by
  induction p with
  | ret r =>
    intro s TS TW f e ho hx hT hF
    have nd : ¬ Done v j s := fun ⟨l, hl, hi, hc⟩ => by
      have := (idx_iff ho.1 ho.2.1 hl).mp hi; subst this; have := ho.2.2; omega
    simp [finS, finW, nd, indB, avg_const]
  | draw p k ih =>
    intro s TS TW f e ho hx hT hF
    simp only [val_draw]; rw [avg_comm]; exact congrArg _ (funext fun c => ih c ho hx hT hF)
  | ask z k ih =>
    intro s TS TW f e ho hx hT hF
    obtain ⟨hl, hi, hc⟩ := ho
    have nl (l : L) (h : l ≠ lv) : (Sum.inl l : L ⊕ L × D) ≠ .inl lv := by simpa using h
    have nr (l : L) (d : D) : ¬ ((Sum.inr (l, d) : L ⊕ L × D) = .inl lv) := by simp
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, solving, world]
    · by_cases g : l ∈ s.keys ∨ s.keys.length < a
      · simp only [if_pos g]
        by_cases el : l = lv
        · subst el
          simp only [if_pos ((idx_add_iff hl hi).mpr rfl), tab_some _ hx, PMF.pure_map, avg_pure, inp_fst]
          exact ih _ (one_add ⟨hl, hi, hc⟩ _) hx hT hF
        · simp only [if_neg (fun h => el ((idx_add_iff hl hi).mp h)), avg_map]
          exact avg_tab_avg _ _ (hT _ (nl l el)).symm _ _ (fun w _ => ih _ (one_add ⟨hl, hi, hc⟩ _) hx hT hF)
            (fun _ w => ih _ (one_add ⟨hl, hi, hc⟩ _) (upd_at hx (nl l el) (some w)) (hT.update _ _)
              (fun l' d' h => upd_none (hF l' d' h) (by simp) _))
      · simp only [if_neg g, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF
    · rcases ha : s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · simp only [if_pos g]
          by_cases el : l = lv
          · subst el
            by_cases hcj : s.count l = j
            · have h1 : s.keys.idxOf l = v ∧ s.count l = j := ⟨hi, hcj⟩
              have hq (w : Key × Key) : ((K.enc (K.gen x).1 w.1).1, if unifAt v j β (s.keys.idxOf l) (s.count l) = true
                  then w.2 else (K.enc (K.gen x).1 w.1).2) = (inp K β x w.1 w.2).2 := by
                rw [hi, hcj, unifAt_self]; cases β <;> rfl
              simp only [if_pos h1, avg_pure, tab_some _ hx, PMF.pure_bind, tab_none _ (hF l d ha), avg_map, Lasting.law, hq]
              refine congrArg _ (funext fun w => ?_)
              have := after (a := a) (b := b) (v := v) (j := j) (β := β) (x := x) (m := w.1) (u := w.2) (lv := l) (dj := d)
                (k (some (inp K β x w.1 w.2).2)) (s := { s with made := s.made ++ [(l, d, (inp K β x w.1 w.2).2)] }) (TS := TS)
                (f := f || decide ((inp K β x w.1 w.2).2.1 ∈ s.met l))
                (e := if (K.enc (K.gen x).1 w.1).1 ∈ s.met l ∨
                  K.dec (K.gen x).2 (K.enc (K.gen x).1 w.1).1 ≠ (K.enc (K.gen x).1 w.1).2 then (List.idxOf l s.keys, s.count l) :: e else e)
                (done_snoc ⟨hl, hi, hc⟩ hcj _) again_snoc_self given_snoc_self hl hi
                (upd_at (z := Sum.inr (l, d)) hx (by simp) (some w))
                (agree_grow (B := Two' l d) hT (Sum.inr (l, d)) (some w) (fun y h => Or.inl h) (Or.inr rfl))
              exact this
            · have h1 : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hcj h.2
              have hlt : s.count l < j := lt_of_le_of_ne hc hcj
              have u1 : unifAt v j β (s.keys.idxOf l) (s.count l) = true := by simp [unifAt, hi, hlt]
              have u2 : s.keys.idxOf l < v ∨ s.keys.idxOf l = v ∧ s.count l < j := .inr ⟨hi, hlt⟩
              simp only [if_neg h1, if_pos hi, PMF.pure_bind, tab_some _ hx, avg_map, inp_fst, u1, if_pos u2, ↓reduceIte]
              refine avg_tab_avg _ _ (hT _ (nr l d)).symm _ _ ?_ ?_
              · exact fun w _ => ih _ (one_made ⟨hl, hi, hc⟩ (fun _ => hlt) _) hx hT (fun l' d' h => hF l' d' (again_snoc h).1)
              · exact (fun _ w => ih _ (one_made ⟨hl, hi, hc⟩ (fun _ => hlt) _) (upd_at hx (by simp) (some w)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _))
          · have hi2 : s.keys.idxOf l ≠ v := fun h => el ((idx_iff hl hi g.1).mp h)
            have h1 : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hi2 h.1
            have om := one_made (d := d) ⟨hl, hi, hc⟩ (fun h => absurd h el)
            simp only [if_neg h1, if_neg hi2, unifAt, hi2, false_and, or_false, decide_eq_true_eq, ↓reduceIte]
            simp only [avg_bind', avg_map]
            refine avg_tab_avg _ _ (hT _ (nl l el)).symm _ _ (fun w1 _ => ?_) (fun _ w1 => ?_)
            · exact avg_tab_avg _ _ (hT _ (nr l d)).symm _ _
                (fun w2 _ => ih _ (om _) hx hT (fun l' d' h => hF l' d' (again_snoc h).1))
                (fun _ w2 => ih _ (om _) (upd_at hx (by simp) (some w2)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _))
            · exact avg_tab_avg _ _ ((hT.update _ _) _ (nr l d)).symm _ _
                (fun w2 _ => ih _ (om _) (upd_at hx (nl l el) (some w1)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (by simp) _))
                (fun _ w2 => ih _ (om _) (upd_at (upd_at hx (nl l el) (some w1)) (by simp) (some w2)) ((hT.update _ _).update _ _)
                  (fun l' d' h => upd_none (upd_none (hF l' d' (again_snoc h).1) (by simp) _) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _))
        · simp only [if_neg g, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF
      · simp only [avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF
    · by_cases g : l ∈ s.keys
      · simp only [if_pos g, ↓reduceIte]
        rcases hgv : s.given l ct with _ | q
        · by_cases el : l = lv
          · subst el
            simp only [if_pos hi, tab_some _ hx, PMF.pure_map, avg_pure]
            rw [← ih _ (one_seen ⟨hl, hi, hc⟩ _) hx hT hF]
            refine avg_congr_on _ fun w _ => ?_
            by_cases hct : ct = (K.enc (K.gen x).1 w.1).1
            · simp only [opener, if_pos hct, Option.isNone_none, Bool.or_true]
              rw [solving_dead _ (.inl rfl)]
              refine (solving_dead _ (.inr ⟨rfl, l, hl, hi, ?_⟩)).symm
              simp only [Book.met, List.mem_append, List.mem_map, List.mem_filter]
              exact .inr ⟨(l, ct), ⟨List.mem_cons_self, by simp⟩, hct⟩
            · simp only [opener, if_neg hct, Option.isNone_some, Bool.or_false]
          · simp only [if_neg (fun h => el ((idx_iff hl hi g).mp h)), avg_map]
            exact avg_tab_avg _ _ (hT _ (nl l el)).symm _ _ (fun w _ => ih _ (one_seen ⟨hl, hi, hc⟩ _) hx hT hF)
              (fun _ w => ih _ (one_seen ⟨hl, hi, hc⟩ _) (upd_at hx (nl l el) (some w)) (hT.update _ _)
                (fun l' d' h => upd_none (hF l' d' h) (by simp) _))
        · simp only [avg_pure]; exact ih _ (one_seen ⟨hl, hi, hc⟩ _) hx hT hF
      · simp only [if_neg g, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF
end Rime.Estimates.Repair.Last

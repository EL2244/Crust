import Rime.Estimates.Repair.Proof.ToolLastAfter
import Rime.Estimates.Repair.Proof.ToolLastMid
import Rime.Estimates.Repair.Proof.ToolLastSlipHost
import Rime.Proof.Tools.PrimPairTop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem avg_tab_le {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T T' : Tab V} (h : T z = T' z)
    (G G' : V z × Tab V → ℝ≥0∞) (same : ∀ v, T z = some v → G (v, T) ≤ G' (v, T'))
    (new : T z = none → ∀ v, G (v, update T z (some v)) ≤ G' (v, update T' z (some v))) :
    avg (tab ν z T) G ≤ avg (tab ν z T') G' := by
  unfold tab; rw [← h]
  cases e : T z with
  | none => simp only [Option.elim, avg_map]; exact avg_mono _ fun v => new e v
  | some v => simp only [Option.elim, avg_pure]; exact same v e
theorem avg_tab_avg_le {ω Z : Type} {V : Z → Type} (μ : PMF ω) (ν : (z : Z) → PMF (V z)) {z : Z} {T T' : Tab V}
    (h : T z = T' z) (G : V z × Tab V → ℝ≥0∞) (G' : ω → V z × Tab V → ℝ≥0∞)
    (same : ∀ v, T z = some v → G (v, T) ≤ avg μ (fun w => G' w (v, T')))
    (new : T z = none → ∀ v, G (v, update T z (some v)) ≤ avg μ (fun w => G' w (v, update T' z (some v)))) :
    avg (tab ν z T) G ≤ avg μ (fun w => avg (tab ν z T') (G' w)) := by
  rw [avg_comm]; exact avg_tab_le ν h G _ same new
theorem avg_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (g : α → ℝ≥0∞) :
    avg (unif (α × β)) (fun p => g p.1) = avg (unif α) g := by
  rw [avg_prod]; simp only [avg_const]
theorem nmem_if {e : List (ℕ × ℕ)} {p q : ℕ × ℕ} {P : Prop} [Decidable P] (h : q ∉ e) (ne : p ≠ q) :
    q ∉ (if P then p :: e else e) := by
  split_ifs
  · exact fun m => (List.mem_cons.mp m).elim (fun m => ne m.symm) h
  · exact h
theorem slip_mid {v j : ℕ} {x : Dig} {lv : L} (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    ∀ {s : Book K L D} {TS TW : Tb L D} {f : Bool} {e : List (ℕ × ℕ)} {c : List K.CT}, One v j lv s →
    TW (.inl lv) = some x → Agree (· = .inl lv) TW TS → (∀ l d, s.again l d = none → TW (.inr (l, d)) = none) →
    (v, j) ∉ e →
    val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) p (s, TW, f, e) ≤
      val (slipping K a b v j) (fun _ t => slipFin K x t.2.2.2) p (s, TS, x, c) := by
  induction p with
  | ret r => intro s TS TW f e c ho hx hT hF he; simp [he, indB]
  | draw p k ih =>
    intro s TS TW f e c ho hx hT hF he
    simp only [val_draw]; exact avg_mono _ fun w => ih w ho hx hT hF he
  | ask z k ih =>
    intro s TS TW f e c ho hx hT hF he
    obtain ⟨hl, hi, hc⟩ := ho
    have nl (l : L) (h : l ≠ lv) : (Sum.inl l : L ⊕ L × D) ≠ .inl lv := by simpa using h
    have nr (l : L) (d : D) : ¬ ((Sum.inr (l, d) : L ⊕ L × D) = .inl lv) := by simp
    rcases z with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [val_ask, slipping, world]
    · by_cases g : l ∈ s.keys ∨ s.keys.length < a
      · rw [if_pos g, if_pos g]
        by_cases el : l = lv
        · subst el
          rw [if_pos ((idx_add_iff hl hi).mpr rfl), tab_some _ hx, PMF.pure_map, avg_pure, avg_pure]
          exact ih _ (one_add ⟨hl, hi, hc⟩ _) hx hT hF he
        · rw [if_neg (fun h => el ((idx_add_iff hl hi).mp h)), avg_map, avg_map]
          exact avg_tab_le _ (hT _ (nl l el)) _ _ (fun w _ => ih _ (one_add ⟨hl, hi, hc⟩ _) hx hT hF he)
            (fun _ w => ih _ (one_add ⟨hl, hi, hc⟩ _) (upd_at hx (nl l el) (some w)) (hT.update _ _)
              (fun l' d' h => upd_none (hF l' d' h) (by simp) _) he)
      · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF he
    · rcases ha : s.again l d with _ | q
      · by_cases g : l ∈ s.keys ∧ s.count l < b
        · rw [if_pos g, if_pos g]
          by_cases el : l = lv
          · subst el
            by_cases hcj : s.count l = j
            · have hd (q : K.CT × Key) := done_snoc (d := d) ⟨hl, hi, hc⟩ hcj q
              rw [if_pos hi, PMF.pure_bind, tab_some _ hx, PMF.pure_bind, tab_none _ (hF l d ha),
                tab_none _ ((hT _ (nr l d)).symm.trans (hF l d ha))]
              simp only [avg_map, world_const _ (hd _), slip_const _ (hd _), if_pos (And.intro hi hcj), avg_const]
              rw [hi, hcj]
              refine le_of_eq ?_
              have hpt (m : Key × Key) : indB (decide ((v, j) ∈ (if (K.enc (K.gen x).1 m.1).1 ∈ s.met l ∨
                  K.dec (K.gen x).2 (K.enc (K.gen x).1 m.1).1 ≠ (K.enc (K.gen x).1 m.1).2 then (v, j) :: e else e))) =
                  indB (decide ((K.enc (K.gen x).1 m.1).1 ∈ s.met l ∨
                    K.dec (K.gen x).2 (K.enc (K.gen x).1 m.1).1 ≠ (K.enc (K.gen x).1 m.1).2)) := by
                split_ifs with h <;> simp [he, h]
              simp only [hpt]
              exact avg_fst (fun m => indB (decide ((K.enc (K.gen x).1 m).1 ∈ s.met l ∨
                K.dec (K.gen x).2 (K.enc (K.gen x).1 m).1 ≠ (K.enc (K.gen x).1 m).2)))
            · have hlt : s.count l < j := lt_of_le_of_ne hc hcj
              have np : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hcj h.2
              have ne : (s.keys.idxOf l, s.count l) ≠ (v, j) := fun h => np (Prod.mk.inj h)
              have om := one_made (d := d) ⟨hl, hi, hc⟩ (fun _ => hlt)
              rw [if_pos hi, PMF.pure_bind, tab_some _ hx, PMF.pure_bind]
              simp only [avg_map, if_neg np, Bool.false_eq_true, ↓reduceIte]
              exact avg_tab_le _ (hT _ (nr l d)) _ _
                (fun w _ => ih _ (om _) hx hT (fun l' d' h => hF l' d' (again_snoc h).1) (nmem_if he ne))
                (fun _ w => ih _ (om _) (upd_at hx (by simp) (some w)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _) (nmem_if he ne))
          · have hi2 : s.keys.idxOf l ≠ v := fun h => el ((idx_iff hl hi g.1).mp h)
            have np : ¬(s.keys.idxOf l = v ∧ s.count l = j) := fun h => hi2 h.1
            have ne : (s.keys.idxOf l, s.count l) ≠ (v, j) := fun h => np (Prod.mk.inj h)
            have om := one_made (d := d) ⟨hl, hi, hc⟩ (fun h => absurd h el)
            rw [if_neg hi2]
            simp only [avg_map, avg_bind', if_neg np, Bool.false_eq_true, ↓reduceIte]
            refine avg_tab_le _ (hT _ (nl l el)) _ _ (fun w1 _ => ?_) (fun _ w1 => ?_)
            · exact avg_tab_le _ (hT _ (nr l d)) _ _
                (fun w2 _ => ih _ (om _) hx hT (fun l' d' h => hF l' d' (again_snoc h).1) (nmem_if he ne))
                (fun _ w2 => ih _ (om _) (upd_at hx (by simp) (some w2)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _) (nmem_if he ne))
            · exact avg_tab_le _ ((hT.update _ _) _ (nr l d)) _ _
                (fun w2 _ => ih _ (om _) (upd_at hx (nl l el) (some w1)) (hT.update _ _)
                  (fun l' d' h => upd_none (hF l' d' (again_snoc h).1) (by simp) _) (nmem_if he ne))
                (fun _ w2 => ih _ (om _) (upd_at (upd_at hx (nl l el) (some w1)) (by simp) (some w2))
                  ((hT.update _ _).update _ _)
                  (fun l' d' h => upd_none (upd_none (hF l' d' (again_snoc h).1) (by simp) _) (fun e => (again_snoc h).2 (by
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _) (nmem_if he ne))
        · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF he
      · simp only [avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF he
    · by_cases g : l ∈ s.keys
      · simp only [if_pos g, Bool.false_eq_true, ↓reduceIte]
        by_cases el : l = lv
        · subst el
          rw [if_pos hi, tab_some _ hx, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
          exact ih _ (one_seen ⟨hl, hi, hc⟩ _) hx hT hF he
        · rw [if_neg (fun h => el ((idx_iff hl hi g).mp h)), PMF.map_comp, avg_map, avg_map]
          exact avg_tab_le _ (hT _ (nl l el)) _ _ (fun w _ => ih _ (one_seen ⟨hl, hi, hc⟩ _) hx hT hF he)
            (fun _ w => ih _ (one_seen ⟨hl, hi, hc⟩ _) (upd_at hx (nl l el) (some w)) (hT.update _ _)
              (fun l' d' h => upd_none (hF l' d' h) (by simp) _) he)
      · simp only [if_neg g, avg_pure]; exact ih _ ⟨hl, hi, hc⟩ hx hT hF he
end Rime.Estimates.Repair.Last

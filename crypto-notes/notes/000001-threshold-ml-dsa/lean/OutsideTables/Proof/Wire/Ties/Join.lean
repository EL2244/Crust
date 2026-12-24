import OutsideTables.Proof.Wire.Ties.Rare

/-! # The step from screens to the code of the translator, from its parts -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (until_bad blur_test)
open MoulinTables.Wire.Locks (keeps_drawn leaves_bind leaves_all)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}

/-! ## Until a guess is true -/
theorem coupled_on {α β : Type} {Rel : α → β → Prop} {Q : β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') (h : ∀ b ∈ μ'.support, Q b) :
    Coupled (fun a b => Rel a b ∧ Q b) 1 0 μ μ' := fun F F' h1 hF => by
  refine (c F (fun b => if Q b then F' b else 1) h1 fun a b r => ?_).trans_eq ?_
  · split_ifs with q
    exacts [hF a b ⟨r, q⟩, h1 a]
  · rw [mean_congr (g' := F') _ fun b hb => if_pos (h b hb)]
theorem rowed_eq (x : Post R) (s : Board R × Side R) :
    rowed C Cs cap x s = mid C Cs cap x s ∨ ∃ (γ : Type) (g : Code R γ), rowed C Cs cap x s = g >>= fun _ => mid C Cs cap x s := by
  rcases x with _ | _ | _ | _ | _ | ⟨j, _ | _ | _ | _ | ⟨l, i, π, v⟩⟩ | _ | _
  case send.respond =>
    rw [rowed]
    split_ifs
    exacts [.inr ⟨_, _, rfl⟩, .inl rfl]
  all_goals exact .inl rfl
theorem rowed_log (x : Post R) (s : Board R × Side R) :
    Leaves (fun r => r.2.2.log = ((asked x).foldl Side.hear s.2).log) (rowed C Cs cap x s) := by
  obtain e | ⟨_, g, e⟩ := rowed_eq (C := C) (Cs := Cs) (cap := cap) x s <;> rw [e]
  exacts [mid_log x s, leaves_bind (leaves_all _) fun _ _ => mid_log x s]
theorem second_log (x : Post R) (s : Board R × Side R) :
    Leaves (fun r => r.2.2.log = ((asked x).foldl Side.hear s.2).log) (second C Cs cap x s) := by
  unfold second
  split_ifs
  exacts [leaves_bind (leaves_all _) fun _ _ => rowed_log x s, rowed_log x s]
theorem bad_risk (s : (Board R × Side R) × Cells R) : ind (Bad s.1.2.log s.2) ≤ risk s := by
  by_cases b : Bad s.1.2.log s.2
  swap
  · rw [ind_neg b]; exact zero_le
  obtain ⟨g, m, e⟩ := b
  suffices ∀ (l : List (Guess R)) K, g ∈ l → K (.inl g.1) = some g.2 → ∀ r ∈ (lawWith (ro (Fine.law R)) (anyTrue l) K).support, r.1 by
    rw [risk, Blur.lazy_ro, ← mean_ind_true, mean_map]
    exact (ind_le_one _).trans (le_mean _ fun r hr => (ind_pos (this _ _ m e r hr)).ge)
  intro l
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons a l ih =>
    intro K m e r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
      rw [key, lawWith_call] at hw
      exact .inl ((mem_ro _ hw).2 _ e)
    · exact .inr (ih _ m (keeps_drawn hx e) y hy)
theorem swap_of (a : SwapCalls) (b : SwapHand) (c : SwapEarly) (d : SwapQuiet) (e : SwapAnswer) (f : SwapRespond) : Swap := fun p R C Cs cap E g => by
  have all (x : Post R) : Agree C Cs cap x fun _ => True := by
    cases x with
    | hand => exact b p R C Cs cap _ g trivial
    | send j l =>
      intro B K B' S F h n _
      by_cases k : Last C Cs cap B j l
      · cases l
        exacts [d p R C Cs cap j _ g trivial B K B' S F h n k, d p R C Cs cap j _ g trivial B K B' S F h n k, d p R C Cs cap j _ g trivial B K B' S F h n k,
          e p R C Cs cap j _ g trivial B K B' S F h n k, f p R C Cs cap j _ g trivial B K B' S F h n k]
      · exact c p R C Cs cap j l g B K B' S F h n k
    | _ => exact a p R C Cs cap _ g trivial
  have := until_bad (h := under (ro (Cell.law R)) (first C Cs cap)) (h' := under (ro (Fine.law R)) (second C Cs cap))
    (Rel := fun s t => Rel C Cs cap s.1 s.2 t.1.1 t.1.2 t.2) (Bad := fun t => Bad t.1.2.log t.2) (fun x s t h n => ?_) (fun x t k r hr => ?_) E
    (s := ({}, fun _ => none)) (t := (({}, {}), fun _ => none)) (.inr rel_start)
  · refine this.trans ?_
    rw [mean_add]
    exact add_le_add le_rfl (mean_mono _ fun r _ => bad_risk r.2)
  · refine Coupled.map ((coupled_on (all x _ _ _ _ _ h n trivial) (lawWith_leaves (second_log x t.1) _)).mono (fun r r' k => ?_) le_rfl le_rfl)
    exact k.1.imp (fun z => by rw [← k.2] at z; exact z) fun z => ⟨z.1, z.2.2⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨z, m, w⟩ := k
    exact ⟨z, by rw [show y.1.2.2.log = _ from lawWith_leaves (second_log x t.1) _ y hy]; exact log_hears _ _ z m, keeps_drawn hy w⟩

/-! ## Reads that are ignored -/
theorem blur_first (x : Post R) (B : Board R) : Blur (Cell.law R) (board C Cs cap (screenForm C Cs) x B) (first C Cs cap x B) := by
  have k : Blur (Cell.law R) (board C Cs cap (screenForm C Cs) x B)
      (board C Cs cap (screenForm C Cs) x B >>= fun r => after C Cs cap B x >>= fun _ => pure r) := by
    conv_lhs => rw [← bind_pure (board C Cs cap (screenForm C Cs) x B)]
    exact Blur.right _ fun r => (Blur.drop _ _).symm
  unfold first
  split_ifs
  exacts [k.trans (Blur.drop _ _).symm, k]
theorem blur_second (x : Post R) (s : Board R × Side R) : Blur (Fine.law R) (second C Cs cap x s) (mid C Cs cap x s) := by
  have k : Blur (Fine.law R) (rowed C Cs cap x s) (mid C Cs cap x s) := by
    obtain e | ⟨_, g, e⟩ := rowed_eq (C := C) (Cs := Cs) (cap := cap) x s <;> rw [e]
    exacts [Blur.refl _, Blur.drop _ _]
  unfold second
  split_ifs
  exacts [(Blur.drop _ _).trans k, k]
theorem win_first (E : Caller R Prop) : win (board C Cs cap (screenForm C Cs)) E ≤ win (first C Cs cap) E :=
  Blur.run blur_first {} (fun _ => none) Prop E ind ind_le_one
theorem win_second (E : Caller R Prop) : win' (second C Cs cap) E ≤ win' (mid C Cs cap) E :=
  Blur.run blur_second ({}, {}) (fun _ => none) Prop E ind ind_le_one
theorem lose_second (E : Caller R Prop) : lose (second C Cs cap) E = lose (mid C Cs cap) E :=
  blur_test blur_second E ({}, {}) (fun _ => none) fun r => anyTrue r.2.2.log
theorem odds_win (h : Host R) (E : Caller R Prop) : odds h E = (win h E).toReal := by
  rw [odds, Blur.lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, mean_lawWith_serve]; rfl

theorem stepTies_of (a : Swap) (b : Moves) (c : Rare) : StepTies := fun p R C C' Cs cap ε ε' E g u fine calls => by
  have G : Given C Cs := ⟨fine.ok, fine.card ▸ card_le_card fine.sub, fine.few⟩
  have pos : 0 ≤ ε := le_trans (by positivity) fine.rings.large.1
  have r := c p R C Cs cap E ε ε' g u fine.rings calls
  have s := a p R C Cs cap E G
  rw [lose_second] at s
  rw [odds_win, odds_win]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) ?_
  refine (win_first E).trans (s.trans (add_le_add ((win_second E).trans (b p R C Cs cap E G)) (r.trans ?_)))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rfl

end OutsideTables.Wire.Ties

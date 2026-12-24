import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunBase
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunWatchWipe
-- A copy of `MoulinUnaided.Proof.Shared.RunWatch`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {event : α → U.σ → Prop}
theorem real_le_watched {C : U.σ → U.σ → Prop} (hU : Alike H event C)
    (A : Att F α) (u : U.σ) : earns H U ρ S (real ρ) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earns H U ρ S (watched ρ S π) (fun f _ u => if event f u then 1 else 0) A .empty u := by
  refine earns_couple (Lost := fun _ => False) (T := fun w u w' u' => (w = w'.wipe ∧ w'.Deafs) ∧ C u u')
    (fun _ _ _ h _ => h) (fun _ _ _ h => h.elim) ?_ ?_ A ⟨⟨rfl, fun _ h => nomatch h⟩, hU.refl u⟩
  · rintro f w u w' u' ⟨-, hu⟩
    split_ifs with h h'
    exacts [le_rfl, absurd (hU.event f u u' hu h) h', zero_le, le_rfl]
  · rintro x _ u w u' ⟨⟨rfl, hw⟩, hu⟩ g g' hg -
    refine paired_on hU hw x u u' hu (fun r => g r.1.1 r.1.2 r.2) (fun r => g' r.1.1 r.1.2 r.2) ?_
    rintro ⟨r, v⟩ ⟨r', v'⟩ t t' ⟨e, hv⟩ ht
    dsimp only at e hv ⊢
    exact e ▸ hg r v t v' t' ⟨hv, ht⟩
variable (ρ S) in
def _root_.Moulin.Engine.World.LostOn (w : World G) (i : ℕ) : Prop :=
  ∃ a ∈ w.runs[i]?, a.Leads ∧ ∃ kept ∈ a.kept, ¬ (scene ρ (S a.dg.1) a.dg.1).Sound a.sums a.first a.rest kept
variable (ρ S) in
def _root_.Moulin.Engine.World.SpoiltOn (w : World G) : Prop := ∃ i, w.LostOn ρ S i ∧ ∀ a ∈ w.runs[i]?, a.wait = none
variable {w : World G} {a : Run G} {c : ℕ}
theorem Moves.spoilt {μ : Mode F} {x w'} (hm : Moves ρ S μ x w w') (h : w.SpoiltOn ρ S) : w'.SpoiltOn ρ S := by
  obtain ⟨i, ⟨a, ha, hl⟩, hw⟩ := h
  obtain ⟨b, hb, hab⟩ := hm.grows.runs i a ha
  obtain rfl := hab.done (hw a ha)
  exact ⟨i, ⟨b, hb, hl⟩, fun a' ha' => by rw [Option.mem_def, hb] at ha'; cases ha'; exact hw _ ha⟩
theorem spoilt_settle (hc : c < w.runs.length) (p : Steps G (Kept G)) : Paired H (U := U) Eq
    (fun r r' => r.2.SpoiltOn ρ S ∨ r = r') (w.settle (watched ρ S π) c a p) (w.settle (hybrid ρ S π 0) c a p) := by
  rw [settle_eq, settle_eq]
  refine (Paired.advance _ p.run).map ?_
  rintro ((_ | kept) | _) _ ⟨rfl, -⟩
  · exact .inr rfl
  · have h0 : ¬ (watched (F := F) ρ S π).stops a kept := id
    by_cases h : (hybrid (F := F) ρ S π 0).stops a kept
    · have hc' : (w.after (watched (F := F) ρ S π) c a (.inl (some kept))).2.runs[c]? =
          some { a with wait := none, kept := kept } := by
        simp only [World.after, if_neg h0]; exact List.getElem?_set_self hc
      exact .inl ⟨c, ⟨_, hc', h.1, kept, rfl, h.2⟩, fun b hb => by rw [Option.mem_def, hc'] at hb; cases hb; rfl⟩
    · exact .inr (by simp only [World.after, if_neg h0, if_neg h])
  · exact .inr rfl
theorem spoilt_answer (x : Move F) : Paired H (U := U) Eq (fun r r' => r.2.SpoiltOn ρ S ∨ r = r')
    (Moulin.Engine.answer ρ s (watched ρ S π) x w) (Moulin.Engine.answer ρ s (hybrid ρ S π 0) x w) := by
  have same {β : Type} (p : Mid F (β × World G)) : Paired H (U := U) Eq (fun r r' => r.2.SpoiltOn ρ S ∨ r = r') p p :=
    fun u u' hu g g' hg => Paired.refl p u u' hu g g' fun b b' t t' hb => hg b b' t t' (.inr hb)
  cases x with
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [Moulin.Engine.answer_start _ _ _ hs, Moulin.Engine.answer_start _ _ _ hs]
      refine (Paired.advance _ _).bind ?_
      rintro (x | _) _ ⟨rfl, -⟩
      · exact spoilt_settle (by simp [World.push]) _
      · exact same _
    · rw [Moulin.Engine.answer_start_not _ _ _ hs, Moulin.Engine.answer_start_not _ _ _ hs]; exact same _
  | reply c r held off =>
    by_cases hw : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [Moulin.Engine.answer_reply_idle _ _ _ _ _ _ hw, Moulin.Engine.answer_reply_idle _ _ _ _ _ _ hw]; exact same _
    push Not at hw
    obtain ⟨a, ha, hw⟩ := hw
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw, Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw]
    refine .ite Iff.rfl (fun _ => ?_) fun _ => same _
    have hc : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    refine Paired.bind (S := fun y y' => y = y' ∧ y'.2.runs = w.runs) ?_ ?_
    · refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, rfl⟩
      unfold World.four
      cases w.fours.lookup a.dg.near with
      | some g => exact .pure ⟨rfl, rfl⟩
      | none => exact (Paired.refl _).map fun g g' hg => hg ▸ ⟨rfl, rfl⟩
    · rintro y _ ⟨rfl, hy⟩
      exact spoilt_settle (hy ▸ hc) _
  | _ => exact same _
theorem spoilt_on (x : Move F) : Paired H (U := U) Eq (fun r r' => r.2.SpoiltOn ρ S ∨ r = r')
    (answer ρ S (watched ρ S π) x w) (answer ρ S (hybrid ρ S π 0) x w) := by
  by_cases hp : Peeks w x
  · cases x with
    | coin e d => rw [answer_early _ _ _ hp, answer_early _ _ _ hp]; exact .pure (.inr rfl)
    | _ => exact hp.elim
  · rw [answer_late _ _ _ hp, answer_late _ _ _ hp]; exact spoilt_answer x
theorem watched_le (A : Att F α) (u : U.σ) :
    earns H U ρ S (watched ρ S π) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earns H U ρ S (hybrid ρ S π 0) (fun f _ u => if event f u then 1 else 0) A .empty u +
      ∑ i ∈ range ρ.nb, earns H U ρ S (watched ρ S π) (fun _ w _ => if w.LostOn ρ S i then 1 else 0) A .empty u := by
  calc _ ≤ earns H U ρ S (watched ρ S π) (fun f w u => (if event f u ∧ ¬ w.SpoiltOn ρ S then 1 else 0) +
        ∑ i ∈ range ρ.nb, if w.LostOn ρ S i then 1 else 0) A .empty u := ?_
    _ ≤ _ := ?_
  · refine earns_mono (I := fun w => w.Sane ρ) (fun _ _ _ h hm => hm.sane h) (fun f w u hw => ?_) A sane_empty u
    by_cases hs : w.SpoiltOn ρ S
    · obtain ⟨i, hi, -⟩ := hs
      have hn : i ∈ range ρ.nb := by
        obtain ⟨a, ha, -⟩ := hi
        exact mem_range.2 ((List.getElem?_eq_some_iff.1 ha).1.trans_le hw.length)
      refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) hn))
      rw [if_pos hi]; split_ifs <;> simp
    · exact le_add_right (by simp [hs])
  · rw [earns_add]
    refine add_le_add ?_ (Moulin.Base.mean_sum _ _ _).le
    refine earns_couple (Lost := World.SpoiltOn ρ S) (T := fun w u w' u' => w = w' ∧ u = u') (fun _ _ _ h hm => hm.spoilt h)
      (fun _ _ _ h => if_neg fun h' => h'.2 h) ?_ ?_ A ⟨rfl, rfl⟩
    · rintro f w u _ _ ⟨rfl, rfl⟩
      split_ifs with h h'
      exacts [le_rfl, absurd h.1 h', zero_le, le_rfl]
    · rintro x w u _ _ ⟨rfl, rfl⟩ g g' hg h0
      refine spoilt_on x u u rfl (fun r => g r.1.1 r.1.2 r.2) (fun r => g' r.1.1 r.1.2 r.2) ?_
      rintro b b' t _ (hb | rfl) rfl
      · exact (h0 _ _ _ hb).le.trans zero_le
      · exact hg _ _ _ _ _ ⟨rfl, rfl⟩
end MoulinUnaided.Engine.Shared

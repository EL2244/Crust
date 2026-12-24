import Ml87.Glaze.Moulin.Proof.Engine.RunInv
import Ml87.Glaze.Moulin.Proof.Engine.RunWatchWipe
-- A copy of `Moulin.Proof.Engine.RunWatch`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G} {event : α → U.σ → Prop}
theorem real_le_watched {base coins takes} {lay} (hU : IdealRules H U base coins takes lay) (he : ∀ f w c, event f (coins w c) ↔ event f w)
    (A : Att F α) (u : U.σ) : earns H U ρ s (real ρ s) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earns H U ρ s (watched ρ s π) (fun f _ u => if event f u then 1 else 0) A .empty u := by
  refine earns_couple (Lost := fun _ => False) (T := fun w u w' u' => (w = w'.wipe ∧ w'.Deafs) ∧ Recoined base coins u u')
    (fun _ _ _ h _ => h) (fun _ _ _ h => h.elim) ?_ ?_ A ⟨⟨rfl, fun _ h => nomatch h⟩, _, (hU.set u []).2.2.1.symm, rfl⟩
  · rintro f w u w' _ ⟨-, c, rfl, -⟩
    simp only [he, le_refl]
  · rintro x _ u w u' ⟨⟨rfl, hw⟩, hu⟩ g g' hg -
    refine paired_answer hU hw x u u' hu (fun r => g r.1.1 r.1.2 r.2) (fun r => g' r.1.1 r.1.2 r.2) ?_
    rintro ⟨r, v⟩ ⟨r', v'⟩ t t' ⟨e, hv⟩ ht
    dsimp only at e hv ⊢
    exact e ▸ hg r v t v' t' ⟨hv, ht⟩
variable (ρ s) in
def World.Lost (w : World G) (i : ℕ) : Prop :=
  ∃ a ∈ w.runs[i]?, a.Leads ∧ ∃ kept ∈ a.kept, ¬ (scene ρ s a.dg.1).Sound a.sums a.first a.rest kept
variable (ρ s) in
def World.Spoilt (w : World G) : Prop := ∃ i, w.Lost ρ s i ∧ ∀ a ∈ w.runs[i]?, a.wait = none
variable {w : World G} {a : Run G} {c : ℕ}
theorem World.Spoilt.moves {μ : Mode F} {x w'} (h : w.Spoilt ρ s) (hm : Moves ρ s μ x w w') : w'.Spoilt ρ s := by
  obtain ⟨i, ⟨a, ha, hl⟩, hw⟩ := h
  obtain ⟨b, hb, hab⟩ := hm.grows.runs i a ha
  obtain rfl := hab.done (hw a ha)
  exact ⟨i, ⟨b, hb, hl⟩, fun a' ha' => by rw [Option.mem_def, hb] at ha'; cases ha'; exact hw _ ha⟩
theorem spoilt_settle (hc : c < w.runs.length) (p : Steps G (Kept G)) : Paired H (U := U) Eq
    (fun r r' => r.2.Spoilt ρ s ∨ r = r') (w.settle (watched ρ s π) c a p) (w.settle (hybrid ρ s π 0) c a p) := by
  rw [settle_eq, settle_eq]
  refine (Paired.advance _ p.run).map ?_
  rintro ((_ | kept) | _) _ ⟨rfl, -⟩
  · exact .inr rfl
  · have h0 : ¬ (watched (F := F) ρ s π).stops a kept := id
    by_cases h : (hybrid (F := F) ρ s π 0).stops a kept
    · have hc' : (w.after (watched (F := F) ρ s π) c a (.inl (some kept))).2.runs[c]? =
          some { a with wait := none, kept := kept } := by
        simp only [World.after, if_neg h0]; exact List.getElem?_set_self hc
      exact .inl ⟨c, ⟨_, hc', h.1, kept, rfl, h.2⟩, fun b hb => by rw [Option.mem_def, hc'] at hb; cases hb; rfl⟩
    · exact .inr (by simp only [World.after, if_neg h0, if_neg h])
  · exact .inr rfl
theorem spoilt_answer (x : Move F) : Paired H (U := U) Eq (fun r r' => r.2.Spoilt ρ s ∨ r = r')
    (answer ρ s (watched ρ s π) x w) (answer ρ s (hybrid ρ s π 0) x w) := by
  have same {β : Type} (p : Mid F (β × World G)) : Paired H (U := U) Eq (fun r r' => r.2.Spoilt ρ s ∨ r = r') p p :=
    fun u u' hu g g' hg => Paired.refl p u u' hu g g' fun b b' t t' hb => hg b b' t t' (.inr hb)
  cases x with
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start _ _ _ hs, answer_start _ _ _ hs]
      refine (Paired.advance _ _).bind ?_
      rintro (x | _) _ ⟨rfl, -⟩
      · exact spoilt_settle (by simp [World.push]) _
      · exact same _
    · rw [answer_start_not _ _ _ hs, answer_start_not _ _ _ hs]; exact same _
  | reply c r held off =>
    by_cases hw : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle _ _ _ _ _ _ hw, answer_reply_idle _ _ _ _ _ _ hw]; exact same _
    push Not at hw
    obtain ⟨a, ha, hw⟩ := hw
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply _ _ _ _ _ _ ha hw, answer_reply _ _ _ _ _ _ ha hw]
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
theorem watched_le (A : Att F α) (u : U.σ) :
    earns H U ρ s (watched ρ s π) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earns H U ρ s (hybrid ρ s π 0) (fun f _ u => if event f u then 1 else 0) A .empty u +
      ∑ i ∈ range ρ.nb, earns H U ρ s (watched ρ s π) (fun _ w _ => if w.Lost ρ s i then 1 else 0) A .empty u := by
  calc _ ≤ earns H U ρ s (watched ρ s π) (fun f w u => (if event f u ∧ ¬ w.Spoilt ρ s then 1 else 0) +
        ∑ i ∈ range ρ.nb, if w.Lost ρ s i then 1 else 0) A .empty u := ?_
    _ ≤ _ := ?_
  · refine earns_mono (I := fun w => w.Sane ρ) (fun _ _ _ h hm => h.moves hm) (fun f w u hw => ?_) A sane_empty u
    by_cases hs : w.Spoilt ρ s
    · obtain ⟨i, hi, -⟩ := hs
      have hn : i ∈ range ρ.nb := by
        obtain ⟨a, ha, -⟩ := hi
        exact mem_range.2 ((List.getElem?_eq_some_iff.1 ha).1.trans_le hw.length)
      refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) hn))
      rw [if_pos hi]; split_ifs <;> simp
    · exact le_add_right (by simp [hs])
  · rw [earns_add]
    refine add_le_add ?_ (Base.mean_sum _ _ _).le
    refine earns_couple (Lost := World.Spoilt ρ s) (T := fun w u w' u' => w = w' ∧ u = u') (fun _ _ _ h hm => h.moves hm)
      (fun _ _ _ h => if_neg fun h' => h'.2 h) ?_ ?_ A ⟨rfl, rfl⟩
    · rintro f w u _ _ ⟨rfl, rfl⟩
      split_ifs with h h'
      exacts [le_rfl, absurd h.1 h', zero_le, le_rfl]
    · rintro x w u _ _ ⟨rfl, rfl⟩ g g' hg h0
      refine spoilt_answer x u u rfl (fun r => g r.1.1 r.1.2 r.2) (fun r => g' r.1.1 r.1.2 r.2) ?_
      rintro b b' t _ (hb | rfl) rfl
      · exact (h0 _ _ _ hb).le.trans zero_le
      · exact hg _ _ _ _ _ ⟨rfl, rfl⟩
end Moulin.Engine

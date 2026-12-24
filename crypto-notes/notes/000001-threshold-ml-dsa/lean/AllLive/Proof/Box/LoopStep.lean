import AllLive.Proof.Box.LoopMix
import AllLive.Proof.Box.Even
/-! # Calls that complete no session, on a state with no sums and on its mixture -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
open Rime.Core (avg_mul avg_mono avg_comm)
open scoped ENNReal
variable {r : Row} (C : Finset r.Party) (qs : ℕ) (E : ℝ≥0∞) (G : Bytes → Out) {β γ : Type}

def wt (s : Inner.State r) : ℝ≥0∞ := E ^ (qs - completed s)
def Below (d : Data r) (F F' : β × Both r → ℝ≥0∞) : Prop :=
  ∀ y t, F (y, d, eraseAll t) ≤ wt qs E (eraseAll t) * avg (mix C t) fun u => F' (y, d, u)
def Goal (x : Call r) (d : Data r) (t : Inner.State r) : Prop := ∀ F F', Below C qs E d F F' →
  avg (fixed G (staging C qs .even x (d, eraseAll t))) F ≤
    wt qs E (eraseAll t) * avg (mix C t) fun u => avg (fixed G (looping C qs x (d, u))) F'
variable {C qs E G} {d : Data r} {t σ : Inner.State r} {m : ℕ} {c u : Content r} {i : r.Party} {x : Call r}
theorem avg_congr {p : PMF β} {f f' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = f' b) : avg p f = avg p f' :=
  le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)
theorem fixed_map_sample (μ : PMF γ) (f : γ → β) : fixed G (f <$> sample μ : P β) = μ.map f := rfl
theorem erase_w (e : erase u = erase c) : u.w = c.w := show (erase u).w = (erase c).w from e ▸ rfl
theorem erase_flags (e : erase u = erase c) : u.flags = c.flags := show (erase u).flags = (erase c).flags from e ▸ rfl
theorem erase_asked (e : erase u = erase c) : u.asked = c.asked := show (erase u).asked = (erase c).asked from e ▸ rfl
theorem erase_get (hc : t.contents[m]? = some c) : (eraseAll t).contents[m]? = some (erase c) := by
  simp only [eraseAll, List.getElem?_map, hc, Option.map_some]
theorem mix_get (h : σ ∈ (mix C t).support) (hc : t.contents[m]? = some c) : ∃ u, σ.contents[m]? = some u ∧ erase u = erase c := by
  obtain ⟨l, hl, rfl⟩ := mem_mix h
  have := get_erase hl m; rw [hc] at this
  exact Option.map_eq_some_iff.1 this
theorem mix_none (h : σ ∈ (mix C t).support) (hc : t.contents[m]? = none) : σ.contents[m]? = none := by
  obtain ⟨l, hl, rfl⟩ := mem_mix h
  have := get_erase hl m; rw [hc] at this
  exact Option.map_eq_none_iff.1 this
theorem put_get (h : σ ∈ (mix C t).support) (hc : t.contents[m]? = some c) (u) : (put σ m u).contents[m]? = some u := by
  obtain ⟨v, hv, -⟩ := mix_get h hc
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hv).1
theorem put_put (u u' : Content r) : put (put σ m u) m u' = put σ m u' := by simp only [put, List.set_set]
theorem may_mix (h : σ ∈ (mix C t).support) (e : erase u = erase c) : May C qs σ u i ↔ May C qs (eraseAll t) (erase c) i := by
  obtain ⟨l, hl, rfl⟩ := mem_mix h
  have : Inner.Room qs l i ↔ Inner.Room qs (eraseAll t).contents i := by rw [← room_erase, hl]; rfl
  simp only [May, this, ← e]; rfl
theorem wt_put (hc : t.contents[m]? = some c) {c' : Content r} (h : c'.plan.isSome = c.plan.isSome) :
    wt qs E (eraseAll (put t m c')) = wt qs E (eraseAll t) := by
  have := completed_put (erase_get hc) (erase c') t.set
  simp only [erase, Option.isSome_map, h, add_left_inj] at this
  unfold wt; rw [← this]; congr 3; exact eraseAll_put c' t.set
theorem avg_mix_put' (hc : t.contents[m]? = some c) (c' : Content r) (Φ : Inner.State r → ℝ≥0∞) :
    avg (mix C (put t m c')) Φ = avg (redraw C t.A t.star t.rest c') fun u => avg (mix C t) fun σ => Φ (put σ m u) :=
  (avg_mix_put hc c' t.set Φ).trans (congrArg _ (funext fun _ => avg_congr fun σ h => by obtain ⟨l, -, rfl⟩ := mem_mix h; rfl))

theorem stay_step (μ : PMF x.Reply) (hL : fixed G (staging C qs .even x (d, eraseAll t)) = μ.map (·, d, eraseAll t))
    (hR : ∀ σ ∈ (mix C t).support, fixed G (looping C qs x (d, σ)) = μ.map (·, d, σ)) : Goal C qs E G x d t := fun F F' h => by
  rw [hL, avg_congr (p := mix C t) fun σ hσ => by rw [hR σ hσ, Rime.Core.avg_map], Rime.Core.avg_map,
    avg_comm (mix C t) μ fun σ b => F' (b, d, σ), ← avg_mul]
  exact avg_mono fun b => h b t
theorem refuse_step (v : x.Reply) (hL : staging C qs .even x (d, eraseAll t) = pure (v, d, eraseAll t))
    (hR : ∀ σ ∈ (mix C t).support, looping C qs x (d, σ) = pure (v, d, σ)) : Goal C qs E G x d t :=
  stay_step (.pure v) (by rw [hL, PMF.pure_map]; rfl) fun σ h => by rw [hR σ h, PMF.pure_map]; rfl
theorem put_step (hc : t.contents[m]? = some c) (μ : PMF γ) (ρ : γ → x.Reply) (U : γ → Content r → Content r)
    (hL : fixed G (staging C qs .even x (d, eraseAll t)) = μ.map fun b => (ρ b, d, put (eraseAll t) m (erase (U b c))))
    (red : ∀ b, redraw C t.A t.star t.rest (U b c) = (redraw C t.A t.star t.rest c).map (U b))
    (pl : ∀ b, (U b c).plan.isSome = c.plan.isSome)
    (hR : ∀ u ∈ (redraw C t.A t.star t.rest c).support, ∀ σ ∈ (mix C t).support,
      fixed G (looping C qs x (d, put σ m u)) = μ.map fun b => (ρ b, d, put σ m (U b u))) : Goal C qs E G x d t := fun F F' h => by
  rw [hL, avg_mix_self hc, avg_congr fun u hu => avg_congr fun σ hσ => by rw [hR u hu σ hσ, Rime.Core.avg_map], Rime.Core.avg_map,
    funext fun u => avg_comm (mix C t) μ _, avg_comm _ μ, ← avg_mul]
  refine avg_mono fun b => ?_
  have := h (ρ b) (put t m (U b c))
  rwa [wt_put hc (pl b), avg_mix_put' hc, red, Rime.Core.avg_map, show eraseAll (put t m (U b c)) = _ from eraseAll_put _ t.set] at this

theorem goal_f (y : Bytes) : Goal C qs E G (.f y) d t :=
  stay_step (fixed G (Inner.look (base (some d.1)) t.set y)) (by rw [staging_f, fixed_map]; rfl) fun σ h => by
    obtain ⟨l, -, rfl⟩ := mem_mix h
    exact (congrArg (fixed G) (staging_f (C := C) (qs := qs) (l := .even) y)).trans (fixed_map ..)
theorem goal_start (mu : Dig) : Goal C qs E G (.start mu) d t := fun F F' h => by
  have := h () { t with contents := t.contents ++ [fresh mu] }
  have e : eraseAll { t with contents := t.contents ++ [fresh mu] } = { eraseAll t with contents := (eraseAll t).contents ++ [fresh mu] } := by
    simp only [eraseAll, List.map_append]; rfl
  have w : wt qs E { eraseAll t with contents := (eraseAll t).contents ++ [fresh mu] } = wt qs E (eraseAll t) := by
    simp [wt, completed, fresh]
  rw [e, w, mix, Rime.Core.avg_map, avg_mixList_append _ _ (redraw_none rfl)] at this
  rw [staging_start, fixed_pure, avg_pure, mix, Rime.Core.avg_map]
  exact this.trans_eq (congrArg _ (congrArg _ (funext fun l => (avg_pure _ F').symm)))
theorem looping_flag (s : Both r) (y) : looping C qs (.flag m i y) s = staging C qs .even (.flag m i y) s := by
  obtain ⟨d, s⟩ := s
  simp only [looping, staging, Inner.answer, bit, reduceCtorEq, if_false]
  rcases s.contents[m]? with _ | c
  · rfl
  · dsimp only; split_ifs
    · rw [Functor.map_map]; rfl
    · rfl
theorem flagsLaw_erase (A A' : Mat) (y) : flagsLaw .even d A (erase c) i y = flagsLaw .even d A' c i y := by
  unfold flagsLaw erase
  cases c.plan with
  | none => simp only [Option.map_none, bit, reduceCtorEq, if_false]
  | some p => simp only [Option.map_some, bare]; congr 1; funext k; cases (p k).pick <;> rfl
theorem goal_flag (y) : Goal C qs E G (.flag m i y) d t := by
  rcases hc : t.contents[m]? with _ | c
  · exact refuse_step none (staging_flag_none (by simp [eraseAll, hc]) y) fun σ h => by
      rw [looping_flag, staging_flag_none (mix_none h hc)]
  by_cases h : (c.w i).isSome ∧ c.flags i = none
  · refine put_step hc (flagsLaw .even d t.A c i y) some (fun f u => flagged u i f) ?_ (fun f => ?_) (fun _ => rfl) fun u hu σ hσ => ?_
    · rw [staging_flag (erase_get hc), if_pos (show ((erase c).w i).isSome ∧ (erase c).flags i = none from h), fixed_map_sample,
        flagsLaw_erase _ t.A]
      congr 1; funext f; simp only [flagged, erase, Option.isNone_map]
    · unfold redraw
      rw [show Done C (flagged c i f) = Done C c from rfl]
      split_ifs
      · rw [PMF.pure_map]
      · rw [PMF.map_comp]; congr 1; funext z; simp only [comp, flagged, withSums, Option.isNone_map]
    · have e := erase_redraw hu
      have h' : (u.w i).isSome ∧ u.flags i = none := by
        rwa [erase_w e, erase_flags e]
      rw [looping_flag, staging_flag (put_get hσ hc u), if_pos h', fixed_map_sample, ← flagsLaw_erase t.A, e, flagsLaw_erase _ t.A]
      simp only [put_put]
  · refine refuse_step none ((staging_flag (erase_get hc) y).trans (if_neg h)) fun σ hσ => ?_
    obtain ⟨u, hu, e⟩ := mix_get hσ hc
    rw [looping_flag, staging_flag hu, if_neg]
    rwa [erase_w e, erase_flags e]

/-! ## Respond -/
def reply (C : Finset r.Party) (c : Content r) (want : Finset (Fin r.K)) : Sums r :=
  fun k => if k ∈ want ∧ c.Released C k then c.plan.bind fun p => (p k).sum else none
theorem looping_respond (hc : σ.contents[m]? = some c) (want) : looping C qs (.respond m i want) (d, σ) =
    if Asks c i want then pure (some (reply C (wanted c i want) want), d, put σ m (wanted c i want)) else pure (none, d, σ) := by
  simp only [looping, Inner.answer, hc]; split_ifs <;> rfl
theorem asks_erase (e : erase u = erase c) {want} : Asks u i want ↔ Asks c i want := by
  rw [Asks, Asks, erase_asked e, erase_flags e]
/-- The released sums have the distribution of those drawn ahead. -/
theorem sums_eq (f : Fine C t.lost (erase c)) (want) : each r.K (sumAt C .even d (eraseAll t) (erase c) want) =
    (sumsLaw C t.A t.star t.rest c).map fun z => reply C (withSums c z) want := by
  unfold sumsLaw
  cases hp : c.plan with
  | none =>
    have : sumAt C .even d (eraseAll t) (erase c) want = fun _ => PMF.pure none := by funext k; simp only [sumAt, erase, hp]; rfl
    rw [this, Rime.Core.each_pmf_pure, Option.elim, PMF.pure_map]
    congr 1; funext k; simp [reply, withSums, hp]
  | some p =>
    have e : (fun z => reply C (withSums c z) want) = fun z k => if k ∈ want ∧ c.Released C k then z k else none := by
      funext z k; simp only [reply, withSums, hp, Option.map_some, Option.bind_some]; rfl
    rw [e, Option.elim, ← Rime.Core.each_pmf_map _ fun k z => if k ∈ want ∧ c.Released C k then z else none]
    congr 1; funext k
    have pk : ((erase c).plan.bind fun p => (p k).pick) = (p k).pick := by simp only [erase, hp]; rfl
    unfold sumAt sumLaw
    rw [pk]
    cases hy : (p k).pick with
    | none => simp only [Option.elim, PMF.pure_map, ite_self]; rfl
    | some y =>
      rw [show (erase c).Released C k = c.Released C k from rfl]
      by_cases h : k ∈ want ∧ c.Released C k
      · have all : ∀ j ∉ C, (p k).bits j := fun j hj => by
          obtain ⟨w, hw, hk⟩ := h.2 j hj
          obtain ⟨b, hb, wb⟩ := f.asked j w hw
          have := (f.plan (fun k => bare (p k)) (by simp only [erase, hp]; rfl)).2.2.2 j b hb k (wb.2.2 k hk)
          simpa only [bare, hy, Option.isSome_some, if_true] using this
        simp only [if_pos h, Option.elim, if_pos all, reduceCtorEq, if_false]
        exact (PMF.map_id _).symm
      · simp only [if_neg h]; exact (PMF.map_const _ _).symm
theorem goal_respond {S} (hs : Inv C qs S d (eraseAll t)) (want) : Goal C qs E G (.respond m i want) d t := by
  rcases hc : t.contents[m]? with _ | c
  · exact refuse_step none (staging_respond_none (by simp [eraseAll, hc]) want) fun σ h => by
      simp only [looping, Inner.answer, mix_none h hc]; rfl
  by_cases h : Asks c i want
  swap
  · refine refuse_step none ((staging_respond (erase_get hc) want).trans (if_neg h)) fun σ hσ => ?_
    obtain ⟨u, hu, e⟩ := mix_get hσ hc
    rw [looping_respond hu, if_neg (mt (asks_erase e).1 h)]
  have fine := hs.fine _ (List.mem_of_getElem? (erase_get hc))
  have nd : ¬ Done C c := fine.not_done (fine.honest (want := want) h) h.1
  have left : fixed G (staging C qs .even (.respond m i want) (d, eraseAll t)) = (sumsLaw C t.A t.star t.rest c).map fun z =>
      (some (reply C (withSums (wanted c i want) z) want), d, put (eraseAll t) m (erase (wanted c i want))) := by
    rw [staging_respond (erase_get hc), if_pos (show Asks (erase c) i want from h), fixed_map_sample]
    have := sums_eq (d := d) (t := t) (c := wanted c i want) (fine.change (qs := qs) (s := eraseAll t) (.respond i want h)) want
    rw [show wanted (erase c) i want = erase (wanted c i want) from rfl, this, PMF.map_comp]; rfl
  have right (u) (e : erase u = erase c) (σ) (hσ : σ ∈ (mix C t).support) : fixed G (looping C qs (.respond m i want) (d, put σ m u)) =
      .pure (some (reply C (wanted u i want) want), d, put σ m (wanted u i want)) := by
    rw [looping_respond (put_get hσ hc u), if_pos ((asks_erase e).2 h), put_put]; rfl
  by_cases dn : Done C (wanted c i want)
  · intro F F' hF
    rw [left, avg_mix_self hc, redraw, if_neg nd, Rime.Core.avg_map, Rime.Core.avg_map, ← avg_mul]
    refine avg_mono fun z => ?_
    have := hF (some (reply C (withSums (wanted c i want) z) want)) (put t m (withSums (wanted c i want) z))
    rw [wt_put hc (by simp [withSums, wanted]), avg_mix_put' hc, redraw, if_pos (show Done C (withSums (wanted c i want) z) from dn), avg_pure,
      show eraseAll (put t m _) = _ from eraseAll_put _ t.set, erase_withSums] at this
    exact this.trans_eq (congrArg _ (avg_congr fun σ hσ => by rw [right _ (erase_withSums z) σ hσ, avg_pure]; rfl))
  · have no (u : Content r) (e : u.asked = (wanted c i want).asked) : reply C u want = fun _ => none := by
      funext k; refine if_neg fun q => dn fun j hj => ?_
      obtain ⟨w, hw, -⟩ := q.2 j hj; rw [← e, hw]; rfl
    refine put_step hc (.pure ()) (fun _ => some fun _ => none) (fun _ u => wanted u i want) ?_ (fun _ => ?_) (fun _ => rfl) fun u hu σ hσ => ?_
    · simp only [left, PMF.pure_map, fun z => no (withSums (wanted c i want) z) rfl]; exact PMF.map_const _ _
    · rw [redraw, redraw, if_neg dn, if_neg nd, PMF.map_comp]; rfl
    · have e := erase_redraw hu
      rw [right u e σ hσ, PMF.pure_map, no _ (by simp only [wanted, erase_asked e])]
end AllLive.Proof.Steps

import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Refused.Statement.Bearing
import Common.Threshold.Proof.Serve
/-! # A dealt key under static corruption: a forgery at level 0 under a born key counts on the log with voided commands

This file rests on the laws of programs alone, so that each tree can import it. -/
noncomputable section
namespace Common.Threshold.Refused.Dealt
open Classical Finset Function Common Common.Threshold Common.Threshold.Witness
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S}

def val (h : (x : O) → σ → PMF (RO x × σ)) (p : Prog O RO Prop) (s : σ) : ENNReal := (lawWith h p s).map Prod.fst True
theorem val_bind {h : (x : O) → σ → PMF (RO x × σ)} {I : β → Prop} {p : Prog O RO β} (u : Leaves I p) {k k' : β → Prog O RO Prop}
    (e : ∀ a, I a → ∀ s, val h (k a) s ≤ val h (k' a) s) (s) : val h (p.bind k) s ≤ val h (p.bind k') s := by
  induction p generalizing s with
  | ret a => exact e a u s
  | draw q f ih =>
    simp only [val, Prog.bind, lawWith, PMF.map_bind, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b (u b) s) _
  | ask x f ih =>
    simp only [val, Prog.bind, lawWith, PMF.map_bind, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r.1 (u r.1) r.2) _
theorem val_ret {h : (x : O) → σ → PMF (RO x × σ)} {P P' : Prop} (e : P → P') (s) : val h (.ret P) s ≤ val h (.ret P') s := by
  by_cases p : P
  · rw [eq_true p, eq_true (e p)]
  · simp [val, lawWith, PMF.pure_map, PMF.pure_apply, p]
theorem all (p : Prog O RO β) : Leaves (fun _ => True) p := by induction p <;> simp_all [Leaves]
theorem then_leaves {I : α → Prop} {J : β → Prop} (p : Prog O RO α) {k : α → Prog O RO β} (u : Leaves I p)
    (h : ∀ a, I a → Leaves J (k a)) : Leaves J (p >>= k) := leaves_bind p k (leaves_mono p u h)
theorem map_leaves {I : β → Prop} {f : α → β} (p : Prog O RO α) (h : ∀ a, I (f a)) : Leaves I (f <$> p) :=
  then_leaves p (all p) fun a _ => h a
theorem mem_voided {i run x o n} : .step i run x o n ∈ w.voided.events ↔ ∃ y, voided y = x ∧ .step i run y o n ∈ w.events := by
  refine List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun ⟨y, e, m⟩ => ⟨_, m, e ▸ rfl⟩⟩
  cases e <;> cases h
  exact ⟨_, rfl, m⟩
theorem corrupt_voided {i} : w.voided.Corrupt i ↔ w.Corrupt i := by
  refine List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  cases e <;> cases h
  exact m
/-- No party notes anything, and the corrupt machines are those of C. -/
def Quiet (C : Finset τ.Id) (g : Config S) : Prop := (∀ i run y, ¬ g.log.Noted i run y) ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C
theorem quiet_play (still : ∀ w i, ¬ M.corruptible w i) (mute : ∀ i run x c s, Leaves (fun r => r.1.2 = []) (S.step i run x c s))
    (C) (A : Adversary S α) : Leaves (fun r => Quiet C r.2) (M.play C A) := by
  refine then_leaves _ (all _) fun d _ => leaves_serve M.answer (Quiet C) (fun x g u => ?_) _ _
    ⟨fun i run y ⟨_, _, _, m, _⟩ => by simp at m, fun i => by simp [Log.Corrupt]⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => u
  · rw [Model.answer]
    split_ifs
    swap; · exact u
    have served {h : (y : O ⊕ S.Ask) → S.Shared → Prog O RO (Two RO S.Ans y × S.Shared)}
        {p : Prog (O ⊕ S.Ask) (Two RO S.Ans) ((S.Out × List (Note τ)) × S.State)} (v : Leaves (fun r => r.1.2 = []) p) (z) :
        Leaves (fun r => r.1.1.2 = []) (p.serve h z) := by
      induction p generalizing z with
      | ret a => exact v
      | draw q k ih => exact fun b => ih b (v b) z
      | ask x k ih => exact then_leaves _ (all _) fun r _ => ih r.1 (v r.1) r.2
    refine then_leaves _ (all _) fun c _ => then_leaves _ (served (mute i run x c _) _) fun r e => ⟨fun j n y ⟨a, b, l, m, t⟩ => ?_, fun j => ?_⟩
    · rcases List.mem_cons.1 m with m | m
      · cases m; rw [e] at t; cases t
      · exact u.1 j n y ⟨a, b, l, m, t⟩
    · exact Iff.trans (by simp [Log.Corrupt, Log.add]) (u.2 j)
  · rw [Model.answer, if_neg fun h => still _ _ h.1]; exact u
  · rw [Model.answer]
    split_ifs
    exacts [then_leaves _ (all _) fun _ _ => u, u]
/-- If the model bears the machines of C in each dealt holding, the goal at level 0 of the model that bears all corrupt
parties lies under the goal on the log with voided commands. -/
theorem bearing_le (still : ∀ w i, ¬ M.corruptible w i) (mute : ∀ i run x c s, Leaves (fun r => r.1.2 = []) (S.step i run x c s))
    {C : Finset τ.Id} (fit : ∀ (w : Log S) h, (∀ i, w.Corrupt i ↔ i ∈ C) → S.given w.pub h → M.Fit w h) (E : Env O RO) (A) :
    M.bearing.adv E C (M.bearing.unapproved 0) A ≤ M.adv E C (M.unapproved 0).voided A := by
  have play : M.bearing.play C A = M.play C A := by
    have : M.bearing.answer = M.answer := by funext x g; cases x <;> rfl
    simp only [Model.play, this]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [Env.law, PMF.bind_apply, Model.game, play]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right (val_bind (quiet_play still mute C A) (fun ⟨f, g⟩ u s => ?_) s) _
  simp only [Goal.voided, Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine val_bind (all _) (fun v _ s => val_ret (fun ⟨⟨a, b⟩, n⟩ => ?_) s) s
  have born : S.given g.log.pub f.origin := b.1.resolve_right fun ⟨_, _, _, _, _, _, _, t⟩ => u.1 _ _ _ t
  have none {h new} : ¬ M.Agreed g.log.voided false h new := by
    rintro ⟨aux, c, m, i, -, run, o, l, st⟩
    obtain ⟨y, e, -⟩ := mem_voided.1 st
    rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
    cases m
  refine ⟨⟨a, .inl born, fun h r => ?_⟩, fun h l ⟨r, x, c, m, i, e, run, o, k, st⟩ => ?_⟩
  · cases r with
    | first => exact fit g.log.voided _ (fun i => corrupt_voided.trans (u.2 i)) born
    | next _ ag => exact (none ag).elim
  · cases l with
    | next _ ag => exact none ag
    | first =>
      obtain ⟨y, ey, my⟩ := mem_voided.1 st
      rcases y with (_ | _ | _ | _ | _) | _ <;> cases ey
      exact n _ .first ⟨_, x, c, m, i, e, run, o, k, my⟩
end Common.Threshold.Refused.Dealt

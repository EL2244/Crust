import LargeTables.Proof.Join.Mid.ItemsPass
import LargeTables.Proof.Join.Mid.AttemptsLaw
import LargeTables.Proof.Join.Mid.Kits
import LargeTables.Proof.Join.Mid.First

/-! # The key is drawn first and items are drawn late -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
namespace Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {α : Type}

/-- Items are drawn for digests of passes only. -/
def Drawn (u : F.setting.Func × (F.Dg → Option (Items F))) : Prop := ∀ g, u.2 g ≠ none → ∃ i n, u.1.passed i n = some g
theorem pass_passed (i n e shift y) (f : F.setting.Func) :
    Lands (fun r => ∀ j k g, f.passed j k = some g → r.2.passed j k = some g) (adversary C C' (.pass i n e shift y) f) := by
  simp only [adversary]
  split
  · split
    · next c =>
      have put' (g) j k g' (h : f.passed j k = some g') : put f.passed i n (some g) j k = some g' := by
        by_cases e : j = i
        · subst e
          have : k ≠ n := fun e => by simp [e, c.1] at h
          simpa only [Setting.put, update_self, update_of_ne this] using h
        · simpa only [Setting.put, update_of_ne e] using h
      refine Lands.after _ fun g => ?_
      split
      · exact put' g
      · split
        · exact Lands.map (Lands.all _ fun _ => put' g)
        · exact fun _ _ _ h => h
    · exact fun _ _ _ h => h
  · exact fun _ _ _ h => h
theorem copy_passed (key : KeyOnly.Key) (z) (f : F.setting.Func) :
    Lands (fun r => ∀ j k g, f.passed j k = some g → r.2.passed j k = some g) (copyBy C C' X (setKey C' key) z f) := by
  by_cases hz : Mild z
  · rw [copy_mild hz]; exact (Lands.of_leaves (mild_passed hz f)).mono fun r h => by simp only [h]; exact fun _ _ _ h => h
  · rcases z with _ | z
    · exact absurd trivial hz
    · cases z with
      | pass i n e a y =>
        rw [copy_pass]
        refine Lands.map (((pass_passed i n e a y f).via _).mono fun r h => ?_)
        have : (changed (setKey C' key) f i n r.2).passed = r.2.passed := by
          simp only [changed]; split; split
          all_goals rfl
        simpa only [this] using h
      | _ => exact absurd trivial hz
theorem engineM_drawn (key : KeyOnly.Key) (z) (u) (h : Drawn u) : Lands (fun r => Drawn r.2) (engineM C C' X key z u) := by
  by_cases hz : ∀ i n, z ≠ .inl (.result i n)
  · rw [engineM_other key hz]
    exact Lands.map ((copy_passed key z u.1).mono fun r k g hg => let ⟨i, n, e⟩ := h g hg; ⟨i, n, k i n g e⟩)
  · push Not at hz
    obtain ⟨i, n, rfl⟩ := hz
    simp only [engineM]
    split
    · next g m e _ =>
      refine Lands.map (Lands.all _ fun a g' hg => ?_)
      by_cases e' : g' = g
      · exact ⟨i, n, e' ▸ e⟩
      · exact h g' (by simpa only [update_of_ne e'] using hg)
    · exact h
theorem middle_drawn (dealer key) (x : Move' F) (s : Mid F) (h : Drawn s.2) : Lands (fun r => Drawn r.2.2) (middle C C' N X ν dealer key x s) :=
  Lands.map (Lands.keeps (I := Drawn) (fun
    | .inl (.inl (.inl z)), u, hu => engineM_drawn key z u hu
    | .inl (.inl (.inr _)), _, hu | .inl (.inr _), _, hu | .inr _, _, hu => Lands.map (Lands.all _ fun _ => hu)) _ h)
theorem items_late (ok : Setup F X C C') (dealer : Bool) (key : KeyOnly.Key) (P : Acts F α) :
    ((fun r => (r.1, r.2.1)) <$> runK C C' N X ν dealer key P).Same ((fun r => (r.1, r.2.1)) <$> runM C C' N X ν dealer key P) := by
  have := (whole_fills C C' N ν (dealt := if dealer then some key else none) (M := key.1.2) (l := cells F) (fill := fillI C' key.2)
    (e := copyBy C C' X (setKey C' key)) (e' := engineM C C' X key)
    (fun s => Reach C C' X (star C' dealer key) (shownKey key) (s.1, s.2.1) ∧ Drawn s.2)
    (fun x s hs => ((middle_moves dealer key x s hs.1).mono fun _ m => hs.1.step ok (rewrites_setKey key) m).and (middle_drawn dealer key x s hs.2))
    (fun z u hz => items_mild key (by rcases z with _ | _ <;> first | trivial | exact hz.elim) (fun _ _ e => by subst e; exact hz) u)
    (fun u hu z => by
      by_cases hr : ∀ i n, z ≠ .inl (.result i n)
      · by_cases hz : Mild z
        · exact items_mild key hz hr _
        · rcases z with _ | z
          · exact absurd trivial hz
          · cases z with
            | pass =>
              refine items_pass lawAttempts lawKits ok hu.1 (fun g hg => ?_) _ _ _ _ _
              obtain ⟨i, n, e⟩ := hu.2 g hg
              obtain ⟨rid, B, -, b, b'⟩ := hu.1.1.passed i n g e
              obtain ⟨⟨x, ex, -⟩, -⟩ := hu.1.1.record rid B b
              exact Option.isSome_iff_ne_none.1 (hu.1.made_of ok (rewrites_setKey key) ⟨rid, B, x.2, b, ex, b'⟩)
            | _ => exact absurd trivial hz
      · push Not at hr
        obtain ⟨i, n, rfl⟩ := hr
        exact items_result ok hu.1 i n) P ({}, {}, fun _ => none) ⟨reach_first, fun _ h => absurd rfl h⟩).map fun r => (r.1, r.2.1)
  have first (c) : fillI C' key.2 c (({} : F.setting.Func), fun _ => none) = {} := by
    simp only [fillI]
    exact congrArg (fun m => ({ made := m } : F.setting.Func)) (funext fun g => madeI_none.2 rfl)
  simp only [map_bind, first, map_pure] at this
  refine (Prog.Same.sample_const (cells F) _).symm.trans (this.trans ?_)
  rw [map_eq_pure_bind]
  exact Prog.Same.right _ fun r => Prog.Same.sample_const _ _
theorem ideal_matrix {β : Type} (χ : PMF Pair) (f : Mat → O F β) : (sample (ideal χ) >>= fun key => f key.1.2).Same (sample (unif Mat) >>= f) := by
  intro σ k t
  refine ext_mean fun φ => ?_
  simp only [ideal, lawWith_sample_seq, mean_bind, mean_bind', mean_pure', mean_const, mean_unif_prod]
theorem keyLaw_split {β : Type} (f : KeyOnly.Key → O F β) :
    (sample (keyLaw F false) >>= f).Same (sample (unif Mat) >>= fun M => sample (drawnKey F) >>= fun c => f ((c.1, M), c.2)) := by
  intro σ k t
  refine ext_mean fun φ => ?_
  simp only [keyLaw, Bool.false_eq_true, if_false, drawnKey, ideal, lawWith_sample_seq, mean_bind, mean_bind', mean_pure', mean_unif_prod]
  exact mean_comm ..
end Over
open Over

theorem stepMid : StepMid := by
  intro p F X C C' N ν dealer α P ok
  cases dealer with
  | true => exact Prog.Same.right _ fun key => ((key_dealt ok key P).map _).trans (items_late ok true key P)
  | false =>
    let K (key : KeyOnly.Key) : O F (α × F.Home) := (fun r : α × F.Home × F.setting.Func => (r.1, r.2.1)) <$> runK C C' N X ν false key P
    let R (key : KeyOnly.Key) : O F (α × F.Home) := (fun r : α × Mid F => (r.1, r.2.1)) <$> runM C C' N X ν false key P
    let G (M : Mat) : O F (α × F.Home) := sample (drawnKey F) >>= fun c => K ((c.1, M), c.2)
    have a : (runL C C' N X ν false P).Same (sample (ideal Stock.key) >>= fun key => G key.1.2) := Prog.Same.right _ fun key => key_first lawFirst ok key P
    have b : (sample (unif Mat) >>= G).Same (sample (unif Mat) >>= fun M => sample (drawnKey F) >>= fun c => R ((c.1, M), c.2)) :=
      Prog.Same.right _ fun M => Prog.Same.right _ fun c => items_late ok false ((c.1, M), c.2) P
    exact a.trans ((ideal_matrix _ G).trans (b.trans (keyLaw_split R).symm))

end LargeTables.Run

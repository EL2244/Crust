import Ml87.Glaze.Centred.Game.Proof.Honest.Block
import Ml87.Glaze.Groups.Proof.Honest.Steps
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Sweep` for keys on small groups.
/-! # The honest run of the joined form: rounds, for any way to answer the calls of the check -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {Z σ α β γ : Type}

abbrev Both (Γ : Setting) (Z : Type) := (Party Γ.ρ → State Γ) × Z
def stepAt (A : Party Γ.ρ → Host Γ Z) (S : Finset (Party Γ.ρ)) (x : Command (types Γ) ⊕ In Γ) (i : Party Γ.ρ) :
    StateT (Both Γ Z) PMF (Option (Said Γ)) := fun w =>
  if i ∈ S then (step (A i) i x (w.1 i) w.2).map fun r => (some r.1, update w.1 i r.2.1, r.2.2) else .pure (none, w)
/-- One round: the members take their steps in order. -/
def sweep (A : Party Γ.ρ → Host Γ Z) (S : Finset (Party Γ.ρ)) (x : Command (types Γ) ⊕ In Γ) :
    StateT (Both Γ Z) PMF (Party Γ.ρ → Option (Said Γ)) := each _ (stepAt A S x)
variable {A : Party Γ.ρ → Host Γ Z} {S : Finset (Party Γ.ρ)} {x : Command (types Γ) ⊕ In Γ}
theorem sweep_cpl [Nonempty γ] (q : S → PMF γ) (Pre : S → State Γ → Z → Prop) (Post : S → γ → Said Γ → State Γ → Z → Prop) (I : Z → Prop)
    (Le : S → Z → Z → Prop)
    (one : ∀ (i : S) s z, I z → Pre i s z → Cpl (fun r a => Post i a r.1 r.2.1 r.2.2 ∧ I r.2.2 ∧ Le i z r.2.2) (step (A i) i x s z) (q i))
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ a y, Post j a y s z → Post j a y s z')
    {w : Both Γ Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r a => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i (a i) y (r.2.1 i) r.2.2) ∧ I r.2.2) (sweep A S x w) (pi q) := by
  rw [← restrict_each S q (.pure (Classical.arbitrary γ))]
  refine Cpl.map_right (Cpl.imp (cpl_each _ _ (fun i w => ∀ h : i ∈ S, Pre ⟨i, h⟩ (w.1 i) w.2)
    (fun i a y w => ∀ h : i ∈ S, ∃ y', y = some y' ∧ Post ⟨i, h⟩ a y' (w.1 i) w.2) (fun w => I w.2)
    (fun i w w' => (∀ j, j ≠ i → w'.1 j = w.1 j) ∧ (∀ h : i ∈ S, Le ⟨i, h⟩ w.2 w'.2) ∧ (i ∉ S → w'.2 = w.2))
    (fun i w hI hP => ?_) (fun i j w w' ne fr p h => ?_) (fun i j w w' a y ne fr p h => ?_) hI fun i h => hP ⟨i, h⟩)
    fun r a e => ⟨fun i => e.1 i i.2, e.2⟩)
  · by_cases h : i ∈ S
    · simp only [stepAt, if_pos h, dif_pos h]
      exact Cpl.map_left ((one ⟨i, h⟩ _ _ hI (hP h)).imp fun r a e =>
        ⟨fun _ => ⟨_, rfl, by simpa using e.1⟩, e.2.1, fun j ne => update_of_ne ne .., fun _ => e.2.2, fun f => (f h).elim⟩)
    · simp only [stepAt, if_neg h, dif_neg h]
      exact Coupled.pure ⟨fun f => (h f).elim, hI, fun _ _ => rfl, fun f => (h f).elim, fun _ => rfl⟩
  · rw [fr.1 j ne.symm]
    by_cases hi : i ∈ S
    · exact (keep ⟨i, hi⟩ ⟨j, h⟩ _ _ _ (fun e => ne (congrArg Subtype.val e)) (fr.2.1 hi)).1 (p h)
    · rw [fr.2.2 hi]; exact p h
  · obtain ⟨y', e, p⟩ := p h
    refine ⟨y', e, ?_⟩
    rw [fr.1 j ne.symm]
    by_cases hi : i ∈ S
    · exact (keep ⟨i, hi⟩ ⟨j, h⟩ _ _ _ (fun e => ne (congrArg Subtype.val e)) (fr.2.1 hi)).2 _ _ p
    · rw [fr.2.2 hi]; exact p
/-- A round with no draw. -/
theorem sweep_all (Pre : S → State Γ → Z → Prop) (Post : S → Said Γ → State Γ → Z → Prop) (I : Z → Prop) (Le : S → Z → Z → Prop)
    (one : ∀ (i : S) s z, I z → Pre i s z → ∃ r, step (A i) i x s z = .pure r ∧ Post i r.1 r.2.1 r.2.2 ∧ I r.2.2 ∧ Le i z r.2.2)
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ y, Post j y s z → Post j y s z')
    {w : Both Γ Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r _ => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i) r.2.2) ∧ I r.2.2) (sweep A S x w) (.pure ()) := by
  have := sweep_cpl (A := A) (x := x) (fun _ => .pure ()) Pre (fun i _ => Post i) I Le
    (fun i s z a b => let ⟨_, e, h⟩ := one i s z a b; e ▸ Coupled.pure h) (fun i j s z z' ne le => ⟨(keep i j s z z' ne le).1,
      fun _ => (keep i j s z z' ne le).2⟩) hI hP
  exact (this.trans (Coupled.of_forall (Rel := fun _ _ => True) (p' := .pure ()) _ fun _ _ _ => trivial)).imp fun r _ ⟨_, h, _⟩ => h

section Rounds
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)}
theorem run_round {J : Job Γ} [Zero α] (x) (read : 𝒮.Out → Option α) (f : (Party Γ.ρ → α) → Lead 𝒮 β) (s : σ) :
    lawWith h (J.round x read >>= f).run s = (h (.round x) s).bind fun r => if ∀ i ∈ J.S, ((r.1 i).bind read).isSome then
      lawWith h (f fun i => ((r.1 i).bind read).getD 0).run r.2 else .pure (none, r.2) := by
  rw [Job.round, bind_assoc, run_bind]
  refine congrArg _ (funext fun r => ?_)
  change lawWith h (_ >>= f).run r.2 = _
  split_ifs <;> rfl
/-- A round, and the rest of the program on the values that it reads. -/
theorem round_cpl {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α} {f : (Party Γ.ρ → α) → Lead 𝒮 β} {s : σ} {δ : Type} {q : PMF γ}
    {k : γ → PMF δ} {Rel₁ : (Party Γ.ρ → Option 𝒮.Out) × σ → γ → Prop} {Rel : Option β × σ → δ → Prop} (c : Cpl Rel₁ (h (.round x) s) q)
    (no : ∀ r s a (i : J.S), Rel₁ (r, s) a → (r i).bind read = none → Cpl Rel (.pure (none, s)) (k a))
    (yes : ∀ r s a v, Rel₁ (r, s) a → (∀ i : J.S, (r i).bind read = some (v i)) → Cpl Rel (lawWith h (f v).run s) (k a)) :
    Cpl Rel (lawWith h (J.round x read >>= f).run s) (q.bind k) := by
  rw [run_round]
  refine c.bind fun r a e => ?_
  split_ifs with all
  · exact yes _ _ _ _ e fun i => by obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (all i i.2); rw [e]; rfl
  · simp only [not_forall, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at all
    obtain ⟨i, hi, e'⟩ := all
    exact no _ _ _ ⟨i, hi⟩ e e'
theorem round_skip {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α} {f : (Party Γ.ρ → α) → Lead 𝒮 β} {s : σ} {δ : Type} {q : PMF δ}
    {Rel₁ : (Party Γ.ρ → Option 𝒮.Out) × σ → Unit → Prop} {Rel : Option β × σ → δ → Prop} (c : Cpl Rel₁ (h (.round x) s) (.pure ()))
    (no : ∀ r s (i : J.S), Rel₁ (r, s) () → (r i).bind read = none → Cpl Rel (.pure (none, s)) q)
    (yes : ∀ r s v, Rel₁ (r, s) () → (∀ i : J.S, (r i).bind read = some (v i)) → Cpl Rel (lawWith h (f v).run s) q) :
    Cpl Rel (lawWith h (J.round x read >>= f).run s) q := by
  simpa using round_cpl (k := fun _ => q) c (fun r s _ => no r s) fun r s _ => yes r s
/-- Code that gives one value and leaves the state. -/
theorem run_read {m : Lead 𝒮 α} {f : α → Lead 𝒮 β} {s : σ} {a} (e : lawWith h m.run s = .pure (some a, s)) : lawWith h (m >>= f).run s = lawWith h (f a).run s := by
  rw [run_bind, lawWith_seq, e, PMF.pure_bind, Option.elim_some]
theorem run_act {x : Act 𝒮} {s s' : σ} {a} (e : h x s = .pure (a, s')) : lawWith h (act x).run s = .pure (some a, s') := by
  change (h _ s).bind _ = _; rw [e, PMF.pure_bind]; rfl
/-- A reply that is known gives the value that the round reads. -/
theorem read_eq {r : Option β} {y} {read : β → Option α} {v} (e : r = some y) (h : r.bind read = v) : read y = v := by rwa [e] at h
end Rounds

end Glaze.Game.Joined.Run

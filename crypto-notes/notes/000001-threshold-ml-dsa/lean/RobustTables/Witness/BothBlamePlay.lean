import RobustTables.Statement.Both.Blame
import RobustTables.Proof.Sound.Paths

/-! # Blame with the run on messages: what the clerk does, on its code -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Clerk
section General
variable {Q σ α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop}
theorem lv_bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (k : ∀ a, P a → Leaves P' (f a)) : Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask z c ih => exact fun v => ih v (h v)
theorem lv_true (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l c ih => exact ih
  | ask z c ih => exact ih
theorem lv_path {step : (x : Q) → σ → R x → σ → Prop} {x : Prog Q R α} (h : Leaves P x) {s a t} (w : Path step x s a t) : P a := by
  induction x generalizing s with
  | ret b => exact w.1 ▸ h
  | draw l c ih => obtain ⟨b, -, w⟩ := w; exact ih b (h b) w
  | ask z c ih => obtain ⟨r, u, -, w⟩ := w; exact ih r (h r) w
end General
variable {Z : J.Cheats C} {b : Name} {j : p.Party}
/-- The answer of a corrupt party in a round is the one that the cheaters give. -/
theorem gather_corrupt {β : Type} {S : Finset p.Party} (hj : j ∈ S ∩ C) {h w} {v : Option β} (say : ∀ a, Leaves (·.1 j = v) (w a)) :
    Leaves (·.1 j = v) (gather Z S h w) :=
  lv_bind (lv_true _) fun a _ => lv_bind (say a) fun _ e => (if_pos hj).trans e
theorem ending_none {σ : Type} (e : Event p) (N : J.Net σ) : (ending e N).1 = none ↔ e.all = ∅ := by
  simp only [ending, Event.all, union_eq_empty, ← not_nonempty_iff_eq_empty]
  split_ifs <;> simp [*]
end Clerk
open Clerk
variable {Z : J.Cheats C} {b : Name} {j : p.Party}

/-- **A silent preparer is late.** If the cheaters give no answer for a corrupt preparer in a round of the run, the round ends in an event that holds it as late and names nobody, on all
answers to all calls. -/
theorem run_silent_late {β γ : Type} [Inhabited β] (hj : j ∈ X.crew b ∩ C) {h w} (f : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ γ) × J.Net Z.σ))
    (mute : ∀ a, Leaves (·.1 j = none) (w a)) : Leaves (fun r => ∃ e, r.1 = .inl e ∧ j ∈ e.late ∧ e.named = ∅) (onward Z b h w f) := by
  refine lv_bind (gather_corrupt hj mute) ?_
  rintro ⟨a, N⟩ e
  have hj' := (mem_inter.1 hj).1
  dsimp only
  rw [if_pos ⟨j, hj', e⟩]
  exact ⟨_, rfl, mem_filter.2 ⟨hj', e⟩, rfl⟩
/-- **A reveal that does not open its commitment names its sender.** Let the hash of tallies be answered by the function `c`, and let the cheaters reveal for a corrupt preparer a value
whose hash is not its commitment. Then the reveal ends in an event that names this preparer, or in an event on silent parties. -/
theorem false_reveal_named {σ : Type} {step : (x : Bytes ⊕ J.Deed C) → σ → Two (fun _ => Out) Joint.Deed.Reply x → σ → Prop} {c : (J.R.tallying C).commits.Hash → J.R.Dg}
    (hash : ∀ z s r t, step (.inr (.move (.inr (.ask (.inr z))))) s r t → r = some (some (c z))) (hj : j ∈ X.crew b ∩ C) {u : J.R.Sight} {said h} {N : J.Net Z.σ}
    {E : J.R.Shown C} (say : ∀ ρ a, Leaves (·.1 j = some E) (tell Z (.reveal b ρ a) N)) (off : c (.commit u.last j E.1 E.2) ≠ h j) {s r t}
    (w : Path step (reveals Z b u said h N) s r t) : ∃ e, r.1 = .inl e ∧ (j ∈ e.named ∨ e.late.Nonempty) := by
  obtain ⟨ρ, _, -, w⟩ := path_bind.1 w
  obtain ⟨⟨a, M⟩, _, w₁, w⟩ := path_bind.1 w
  have e : a j = some E := lv_path (gather_corrupt hj (say ρ)) w₁
  rcases path_ite.1 w with ⟨⟨l, hl, n⟩, rfl, -⟩ | ⟨-, w⟩
  · exact ⟨_, rfl, .inr ⟨l, mem_filter.2 ⟨hl, n⟩⟩⟩
  obtain ⟨g, _, w₂, rfl, -⟩ := path_bind.1 w
  have k := (path_each (I := fun _ _ => True) (P := fun l y => y = c (.commit u.last l ((a l).getD default).1 ((a l).getD default).2)) (fun l s y t _ w => by
    obtain ⟨x, v, rfl⟩ := path_map.1 w
    rw [hash _ _ _ _ ((path_call (x := Sum.inr (Joint.Deed.move (.inr (.ask (.inr _))))) (R := Two (fun _ => Out) Joint.Deed.Reply)).1 v)]
    exact ⟨trivial, rfl⟩) w₂ trivial).2 j
  have ne : g j ≠ h j := by rw [k, e]; exact off
  have hj' := (mem_inter.1 hj).1
  exact ⟨_, if_pos ⟨j, hj', ne⟩, .inl (mem_filter.2 ⟨hj', ne⟩)⟩
/-- **A failed check stalls just if all accounts are cleared.** If the entries sum to zero, the clerk reports a pass and notes nothing. Else it takes the accounts, and it reports no event and
notes a stall exactly if each verdict clears its prover. -/
theorem stalled_iff {σ : Type} {step : (x : Bytes ⊕ J.Deed C) → σ → Two (fun _ => Out) Joint.Deed.Reply x → σ → Prop} {y : J.Dossier C} {N : J.Net Z.σ} {s r t}
    (w : Path step (closing Z b y N) s r t) : if ∑ l ∈ X.crew b, (y.list l).1 () = 0 then r = (none, N) else
      ∃ v M s', Path step (accounts Z (X.crew b) (fun j => .inr (b, y.record j)) N) s' (v, M) t ∧ (r.1 = none ↔ ∀ j ∈ X.crew b, v j = some True) ∧
        (r.2.stalled ↔ M.stalled ∨ ∀ j ∈ X.crew b, v j = some True) := by
  obtain ⟨_, s', -, w⟩ := path_bind.1 w
  rcases path_ite.1 w with ⟨z, rfl, -⟩ | ⟨z, w⟩
  · rw [if_pos z]
  rw [if_neg z]
  obtain ⟨⟨v, M⟩, _, w₁, rfl, rfl⟩ := path_bind.1 w
  have e : (⟨{j ∈ X.crew b | ∃ t ∈ v j, ¬ t}, {j ∈ X.crew b | v j = none}⟩ : Event p).all = ∅ ↔ ∀ j ∈ X.crew b, v j = some True := by
    simp only [Event.all, union_eq_empty, filter_eq_empty_iff]
    refine ⟨fun h j hj => ?_, fun h => ⟨fun j hj => by simp [h j hj], fun j hj => by simp [h j hj]⟩⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h.2 hj)
    rw [hx, eq_true (by_contra fun n => h.1 hj ⟨x, hx, n⟩)]
  exact ⟨v, M, s', w₁, (ending_none ..).trans e, or_congr_right e⟩
/-- **The final test reads a stall and a noted honest holder.** It holds on all answers of the oracles. -/
theorem fails_reads (C' : Finset p.Party) (H key next) {σ : Type} (B : Books p) (N : J.Net σ) (F W V) (h : N.stalled ∨ ∃ l ∈ N.off, l ∉ C) :
    Leaves id (fails C C' H key next (B, N) F W V) :=
  lv_bind (lv_true _) fun _ _ k => h.elim k.2.2 fun ⟨_, hl, n⟩ => n (k.2.1 hl)

end RobustTables.Witness

import Graupel.Turns.Whole.Proof.OutUses
/-! # Graupel with tokens: which places of a party's state may still read a slot, and how a step moves them -/
noncomputable section
namespace Graupel.Turns.Whole.Coins
open Classical Function Common
open Graupel.Out (Slot mem_pair)
variable {E : Evaluator}

def runOwes : Run E → Slot → Prop
  | .coinCommitted _ σ .., t | .coinOpened _ σ .., t => t.1 = σ ∧ 1 ≤ stageOf t.2.1
  | .opened _ _ _ _ _ kept, t => (∃ k ∈ kept t.2.2, k.string = t.1) ∧ 2 ≤ stageOf t.2.1
  | .told _ _ _ live, t => (∃ k ∈ live t.2.2, k.1.string = t.1) ∧ 3 ≤ stageOf t.2.1
  | .locked _ _ _ live, t => (∃ k ∈ live t.2.2, k.1.1.string = t.1) ∧ 4 ≤ stageOf t.2.1
  | _, _ => False
def batchOwes : Option (Batch E) → Slot → Prop
  | some (.committed _ kept), t => (∃ k ∈ kept t.2.2, k.1.string = t.1) ∧ 2 ≤ stageOf t.2.1
  | some (.ready _ _ _ kept), t => (∃ k ∈ kept t.2.2, k.string = t.1) ∧ 2 ≤ stageOf t.2.1
  | _, _ => False
/-- A step of run r reads slots of S, which it takes from New or from the run, and the places that it changes owe only
slots that they owed before or that are new, none of S, and none twice. -/
def Shifts (s : State E) (r : ℕ) (New S : Set Slot) (s' : State E) : Prop :=
  ∃ o : Option Digest, (∀ r', r' ≠ r → s'.run r' = s.run r') ∧ (∀ d, o ≠ some d → s'.batch d = s.batch d) ∧ ∀ t,
    (runOwes (s'.run r) t ∨ batchOwes (o.bind s'.batch) t → t ∉ S ∧ (t ∈ New ∨ runOwes (s.run r) t ∨ batchOwes (o.bind s.batch) t)) ∧
    ¬ (runOwes (s'.run r) t ∧ batchOwes (o.bind s'.batch) t)
def Fine (s : State E) (r : ℕ) (New : Set Slot) (p : Code E (Output × State E)) : Prop :=
  ∃ S : Set Slot, (∀ t ∈ S, t ∈ New ∨ runOwes (s.run r) t) ∧ Uses p S fun y => Shifts s r New S y.2
variable {s : State E} {r : ℕ} {New S : Set Slot}
theorem shifts_refl : Shifts s r New ∅ s := ⟨none, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨fun h => ⟨id, .inr (h.imp id id)⟩, fun h => h.2⟩⟩
theorem shifts_put (X : Run E) (h : ∀ t, runOwes X t → t ∉ S ∧ (t ∈ New ∨ runOwes (s.run r) t)) : Shifts s r New S (s.put r X) :=
  ⟨none, fun _ e => update_of_ne e .., fun _ _ => rfl, fun t => ⟨fun o => by
    rcases o with o | o
    · rw [show (s.put r X).run r = X from update_self ..] at o; exact (h t o).imp id fun m => m.imp id .inl
    · exact o.elim, fun o => o.2⟩⟩
theorem shifts_store (X : Run E) (rid : Digest) (B : Batch E)
    (h : ∀ t, runOwes X t ∨ batchOwes (some B) t → t ∉ S ∧ (runOwes (s.run r) t ∨ batchOwes (s.batch rid) t))
    (d : ∀ t, ¬ (runOwes X t ∧ batchOwes (some B) t)) : Shifts s r New S ((s.put r X).store rid B) :=
  ⟨some rid, fun _ e => update_of_ne e .., fun _ e => update_of_ne (fun h => e (congrArg some h.symm)) .., fun t => by
    simp only [State.store, State.put, Option.bind_some, update_self]
    exact ⟨fun o => (h t o).imp id .inr, d t⟩⟩
theorem fine_pure {y : Output × State E} (h : Shifts s r New ∅ y.2) : Fine s r New (pure y) := ⟨∅, nofun, h⟩
theorem fine_ite {c : Prop} {_ : Decidable c} {p p' : Code E (Output × State E)} (h : Fine s r New p) (h' : Fine s r New p') :
    Fine s r New (if c then p else p') := by split_ifs; exacts [h, h']
theorem drops (rid : Digest) : Shifts s r New S ((s.put r .idle).store rid .dropped) :=
  shifts_store _ _ _ (fun _ h => by simp only [runOwes, batchOwes, or_self] at h) fun _ h => h.1
theorem stops : Shifts s r New S (s.put r .idle) := shifts_put _ fun _ h => h.elim
theorem mem_first {β γ δ : Type} {a : Option β} {b : Option (γ × δ)} {v : β × δ}
    (h : v ∈ (do let x ← a; let y ← b; pure (x, y.2) : Option (β × δ))) : v.1 ∈ a := by
  cases a with
  | none => simp at h
  | some x => cases b with
    | none => simp at h
    | some y => simp at h; subst h; rfl
variable (Z : Sizes)
/-- Every step but P1 reads only owed slots. -/
theorem step_fine (x : Input) (h : s.run r = .idle → ∀ t, x ≠ .start t) : Fine s r ∅ (step Z s r x) := by
  unfold step
  dsimp only
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  · exact (h ‹_› _ rfl).elim
  case h_2 heq =>
    refine fine_ite (fine_pure (shifts_put _ fun t h => ⟨id, .inr ?_⟩)) (fine_pure stops)
    rw [heq]; exact h
  case h_3 t σ _ _ _ _ heq =>
    refine fine_ite (fine_pure stops) ⟨{t | t.1 = σ ∧ stageOf t.2.1 = 1}, fun t m => .inr ?_, ?_⟩
    · rw [heq]; exact ⟨m.1, m.2.ge⟩
    refine Quiet.bind (quiet_old (Out.quiet_openAll _ (fun _ _ => Out.quiet_oracle _) _ _)) fun o => ?_
    cases o with
    | none => exact stops
    | some pieces =>
      refine Quiet.bind (quiet_oracle _) fun coin => Quiet.bind (quiet_old (Out.quiet_each fun _ =>
        Out.Quiet.bind (Out.quiet_oracle _) fun _ => Out.quiet_oracle _)) fun α => ?_
      refine Quiet.bind (quiet_hash _) fun _ => Quiet.bind (quiet_old (Out.quiet_mapM (fun _ => Out.quiet_hash _) _)) fun _ =>
        Quiet.bind (quiet_hash _) fun rid => ?_
      split_ifs
      · refine Uses.then (uses_old (Out.uses_forEach fun a v _ => uses_commitW _ _ _ _ _ _ fun u hu => ?_)) fun y hy => ?_
        · exact ⟨⟨rfl, hu⟩, rfl⟩
        refine shifts_store _ _ _ (fun t h => ?_) fun t h => h.1.elim
        rcases h with h | ⟨⟨k, hk, e⟩, two⟩
        · exact h.elim
        obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 hk
        obtain ⟨_, _, str⟩ := hy _ w hw
        refine ⟨fun m => by have := m.2; omega, .inl ?_⟩
        rw [heq]; exact ⟨e.symm.trans str, by omega⟩
      · exact stops
  case h_4 rid x heq =>
    split
    case h_1 t kept hb =>
      refine fine_ite ?_ (fine_pure (drops rid))
      refine ⟨∅, nofun, Quiet.map (quiet_hash _) fun view => shifts_store _ _ _ (fun t h => ⟨id, .inr ?_⟩)
        fun t h => h.1.elim⟩
      rcases h with h | ⟨⟨k, hk, e⟩, two⟩
      · exact h.elim
      obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 hk
      rw [hb]; exact ⟨⟨w, hw, e⟩, two⟩
    case h_2 => exact fine_pure shifts_refl
  case h_5 =>
    exact fine_ite ⟨∅, nofun, Quiet.bind (quiet_old (Out.quiet_digest _ _)) fun μ =>
      Quiet.map (quiet_among fun _ => quiet_new rfl) fun _ => shifts_refl⟩ (fine_pure shifts_refl)
  case h_6 rid I msg heq =>
    split
    case h_1 t view x kept hb =>
      refine fine_ite ?_ (fine_pure shifts_refl)
      refine ⟨∅, nofun, Quiet.bind (quiet_old (Out.quiet_digest _ _)) fun μ => Quiet.bind (quiet_new rfl) fun view' =>
        Quiet.bind (quiet_maskKeys _ _) fun _ => Quiet.bind (quiet_among fun _ => quiet_call rfl) fun _ =>
        Quiet.bind (quiet_each fun a => ?_) fun y => shifts_store _ _ _ (fun t h => ⟨id, .inr ?_⟩) fun t h => ?_⟩
      · exact Option.rec trivial (fun _ => Quiet.map (quiet_new rfl) fun _ => trivial) (ite ..)
      · rw [hb]
        rcases h with ⟨⟨k, hk, e⟩, two⟩ | ⟨⟨k, hk, e⟩, two⟩
        · dsimp only at hk; split_ifs at hk; exacts [⟨⟨k, hk, e⟩, two⟩, (Option.not_mem_none _ hk).elim]
        · dsimp only at hk; split_ifs at hk; exacts [(Option.not_mem_none _ hk).elim, ⟨⟨k, hk, e⟩, two⟩]
      · obtain ⟨⟨⟨k, hk, _⟩, _⟩, ⟨⟨k', hk', _⟩, _⟩⟩ := h
        dsimp only at hk hk'
        split_ifs at hk hk' <;> exact Option.not_mem_none _ (by assumption)
    case h_2 => exact fine_pure shifts_refl
  case h_7 t rid view μ x kept o heq =>
    refine fine_ite (fine_pure shifts_refl) (fine_ite (fine_pure (drops rid))
      ⟨{t | stageOf t.2.1 = 2 ∧ ∃ k ∈ kept t.2.2, k.string = t.1}, fun t m => .inr ?_, ?_⟩)
    · rw [heq]; exact ⟨m.2, m.1.ge⟩
    refine Quiet.bind (quiet_old (Out.quiet_forEach fun a _ => Out.Quiet.bind
      (Out.quiet_openAll _ (fun _ _ => Out.quiet_oracle _) _ _) fun o => ?_)) fun c => ?_
    · cases o; exacts [trivial, Out.Quiet.map (Out.quiet_pick _ _ _) fun _ => trivial]
    split_ifs
    · exact drops rid
    refine Quiet.bind (quiet_hash _) fun view' => Uses.map (uses_old (Out.uses_forEach fun a v hv =>
      uses_shareValue _ _ _ _ _ fun u hu => ⟨⟨hu, v.1, mem_pair hv, rfl⟩, rfl⟩)) fun y _ => shifts_put _ fun t h => ⟨?_, ?_⟩
    · exact fun m => by have := h.2; have := m.1; omega
    · obtain ⟨⟨w, hw, e⟩, three⟩ := h
      rw [heq]; exact .inr ⟨⟨w.1, mem_pair hw, e⟩, by omega⟩
  case h_8 t rid view live v' heq =>
    refine fine_ite (fine_pure shifts_refl) (fine_ite (fine_pure (drops rid))
      ⟨{t | stageOf t.2.1 = 3 ∧ ∃ k ∈ live t.2.2, k.1.string = t.1}, fun t m => .inr ?_, ?_⟩)
    · rw [heq]; exact ⟨m.2, m.1.ge⟩
    refine Quiet.bind (quiet_hash _) fun view' => Uses.then (uses_along fun a v hv =>
      uses_shareLock _ _ _ _ _ _ fun u hu => ⟨⟨hu, v.1, mem_pair hv, rfl⟩, rfl⟩) fun y _ => shifts_put _ fun t h => ⟨?_, ?_⟩
    · exact fun m => by have := h.2; have := m.1; omega
    · obtain ⟨⟨w, hw, e⟩, four⟩ := h
      rw [heq]; exact .inr ⟨⟨w.1, mem_first hw, e⟩, by omega⟩
  case h_9 t rid view live a x heq =>
    refine fine_ite (fine_pure shifts_refl) ?_
    split
    · exact fine_pure shifts_refl
    next k tk hk =>
    have rest (S : Set Slot) (at_a : ∀ t ∈ S, t.2.2 = a) : Shifts s r ∅ S (s.put r (.locked t rid view (update live a none))) := by
      refine shifts_put _ fun u ⟨⟨w, hw, e⟩, four⟩ => ?_
      have ne : u.2.2 ≠ a := fun e => by rw [e, update_self] at hw; exact Option.not_mem_none _ hw
      rw [update_of_ne ne] at hw
      rw [heq]; exact ⟨fun m => ne (at_a u m), .inr ⟨⟨w, hw, e⟩, four⟩⟩
    refine fine_ite (fine_ite ⟨{t | stageOf t.2.1 = 4 ∧ t.1 = k.1.string ∧ t.2.2 = a}, fun u m => .inr ?_, ?_⟩
      (fine_pure (rest ∅ nofun))) (fine_pure (drops rid))
    · rw [heq]; exact ⟨⟨(k, tk), m.2.2 ▸ hk, m.2.1.symm⟩, m.1.ge⟩
    · exact Uses.map (uses_shareResponse _ _ _ _ _ _ _ fun u hu => ⟨hu, rfl, rfl⟩) fun _ _ => rest _ fun _ m => m.2.2
  case h_10 => exact fine_pure shifts_refl
/-- P1 draws a new string, and then reads the slots of that string alone. -/
theorem start_fine (t : Task) (h : s.run r = .idle) : ∃ (c : Prop) (_ : Decidable c) (rest : Seed → Code E (Output × State E)),
    step Z s r (.start t) = (if c then sample (unif Seed) >>= rest else pure (.refused, s)) ∧
      ∀ σ, Fine s r {t | t.1 = σ} (rest σ) := by
  unfold step
  dsimp only
  simp only [old_bind, old_pure]
  split
  · refine ⟨_, _, _, rfl, fun σ => ⟨{(σ, .coinOpener, 0)}, fun t m => .inl ?_, ?_⟩⟩
    · rw [Set.mem_singleton_iff.1 m]; rfl
    exact Quiet.bind (quiet_hash _) fun tid => uses_coins rfl fun o => Quiet.bind (quiet_oracle _) fun c =>
      shifts_put _ fun t' h' => ⟨fun m => by rw [Set.mem_singleton_iff.1 m] at h'; simp [runOwes, stageOf] at h', .inl h'.1⟩
  all_goals first | exact (‹∀ t', s.run r = .idle → _ = _ → False› t h rfl).elim | simp_all
end Graupel.Turns.Whole.Coins

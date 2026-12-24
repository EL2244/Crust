import RobustTables.Witness.Rows.SilentEnds

/-! # No event names a party outside the batch or the list

Beside a network on which a party `j` answers no round and no batch is ended, the code of the coordinator names `j` only if it prepares or signs. -/
noncomputable section
namespace RobustTables.Witness.Silent
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {j : p.Party} {α β : Type} {P : α → Prop} {P' : β → Prop}

variable (X j) in
/-- Party `j` answers no round, and no cheater ends a batch. -/
def Mute : (x : Bytes ⊕ X.Order) → Two (fun _ => Out) Order.Reply x → Prop
  | .inr (.round ..), a => a j = none
  | .inr (.settle ..), r => r = none
  | _, _ => True
variable (j) in
/-- The code ends with a value that meets `P`, or with an event that does not name `j`. -/
def Spares (P : α → Prop) (w : X.Work α) : Prop :=
  Holds (Mute X j) (fun | .ok a => P a | .error e => j ∉ e.named) w.run
/-- No condition on the value. -/
abbrev all : α → Prop := fun _ => True

namespace Spares
theorem pure {a : α} (h : P a) : Spares (X := X) j P (Pure.pure a) := h
theorem bind {w : X.Work α} {f : α → X.Work β} (h : Spares j P w) (hf : ∀ a, P a → Spares j P' (f a)) : Spares j P' (w >>= f) :=
  Holds.bind h fun | .ok a, ha => hf a ha | .error _, he => he
theorem seq {w : X.Work α} {f : α → X.Work β} (h : Spares j all w) (hf : ∀ a, Spares j P' (f a)) : Spares j P' (w >>= f) := h.bind fun a _ => hf a
theorem does {x : X.Office α} (h : Holds (Mute X j) P x) : Spares j P (does x) := Holds.map h
theorem lifted (x : X.Office α) : Spares j all (Firm.does x) := does (Holds.any _ fun _ => trivial)
theorem ordered (x : X.Order) : Spares j all (orders x) := lifted _
theorem raise {e : Event p} (h : j ∉ e.named) : Spares (X := X) j all (raise e) := by
  unfold Firm.raise; split; exacts [h, trivial]
theorem round (S : Finset p.Party) (r : X.Round) : Spares j all (round S r) :=
  (ordered _).seq fun _ => (raise (notMem_empty j)).seq fun _ => trivial
theorem forM {ι : Type} {f : ι → X.Work PUnit} {l : List ι} (h : ∀ a ∈ l, Spares j all (f a)) : Spares j all (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a (by simp)).seq fun _ => ih fun b hb => h b (by simp [hb])
theorem mapM {ι : Type} {f : ι → X.Work α} (h : ∀ a, Spares j all (f a)) (l : List ι) : Spares j all (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => trivial
theorem holds {w : X.Work α} (h : Spares j P w) : Holds (Mute X j) (fun r => (∀ a, r = .ok a → P a) ∧ ∀ e, r = .error e → j ∉ e.named) w.run :=
  Holds.mono h fun | .ok _, h => ⟨fun _ e => Except.ok.inj e ▸ h, nofun⟩ | .error _, h => ⟨nofun, fun _ e => Except.error.inj e ▸ h⟩
end Spares
attribute [local irreducible] Holds Spares

/-- Accounts name provers alone. -/
theorem verdicts_spare {S : Finset p.Party} (h : j ∉ S) (c) : Holds (Mute X j) (j ∉ ·.named) (verdicts S c) :=
  Holds.map (Holds.any _ fun _ m => h (mem_filter.1 m).1)
/-- The same, as a step that may end the code. -/
theorem accounts_spare {S : Finset p.Party} (h : j ∉ S) (c) : Spares (X := X) j all (accounts S c) :=
  (Spares.does (verdicts_spare h c)).bind fun _ => Spares.raise
/-- A batch that nobody ends goes on. -/
theorem settle_spare (b K) : Spares (X := X) j all (settle b K) :=
  (Spares.does (Holds.call (ok := Mute X j) (.inr (.settle b K)))).bind fun r hr => by obtain rfl : r = none := hr; exact Spares.pure trivial

/-- The tests on an audited attempt name preparers and members alone. -/
theorem examine_spare {S : Finset p.Party} (h : j ∉ S) {a} (ha : j ∉ members a) (K s slot c y) : Spares (X := X) j all (examine S K s a slot c y) := by
  unfold examine
  dsimp only
  have named (u : p.Party → Prop) [DecidablePred u] : Spares (X := X) j all (raise { named := {i ∈ members a | u i} }) :=
    Spares.raise fun m => ha (mem_filter.1 m).1
  refine (Spares.ordered _).seq fun w => ?_
  split
  on_goal 1 => refine (accounts_spare h _).seq fun _ => ?_
  all_goals
    refine (named _).seq fun _ => ?_
    split
    · refine (Spares.round _ _).seq fun z => ?_
      split
      · exact (accounts_spare h _).seq fun _ => named _
      · exact named _
    · exact Spares.pure trivial

/-- A drawn set lies in the set that it is drawn from. -/
theorem mem_subsets {A K : Finset ℕ} {n : ℕ} (h : K ∈ (subsets A n).support) : K ⊆ A := by
  unfold subsets at h
  split at h
  · exact (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 h)).1
  · rw [(PMF.mem_support_pure_iff ..).1 h]; exact empty_subset _
/-- The members of an attempt prepare its batch. -/
theorem members_sub {ε : ℝ} (hX : X.Ok ε) {a b : Name} (h : a ∈ X.attempts b) : members a ⊆ X.crew b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  have : y = .attempt a := by cases y <;> simp_all
  subst this
  exact ((hX.items b).2 _).1 hy ▸ (hX.panels a).2.2

/-- A batch names preparers alone. -/
theorem prepare_spare {ε : ℝ} (hX : X.Ok ε) {b : Name} (h : j ∉ X.crew b) (A size) : Spares (X := X) j all (prepare A b size) := by
  unfold prepare
  refine (Spares.ordered _).seq fun slot => (settle_spare _ _).seq fun _ => (Spares.round _ _).seq fun roots => (Spares.ordered _).seq fun _ =>
    (Spares.does (Holds.sample _)).bind fun K hK => (settle_spare _ _).seq fun _ => (Spares.round _ _).seq fun o => (Spares.lifted _).seq fun s =>
    (Spares.round _ _).seq fun y => (Spares.forM fun a ha => ?_).seq fun _ => (Spares.lifted _).seq fun again =>
    (Spares.raise fun m => h (mem_filter.1 m).1).seq fun _ => Spares.mapM (fun a => (Spares.ordered _).seq fun _ => Spares.pure trivial) _
  exact examine_spare h (fun m => h (members_sub hX (List.mem_toFinset.1 (mem_subsets hK (mem_toList.1 ha))) m)) _ _ _ _ _

/-- A dispute names signers alone. -/
theorem dispute_spare {W : X.Walk} (h : j ∉ W.view.list.signers) : Spares j all (dispute W) := by
  unfold dispute
  dsimp only
  refine (Spares.round _ _).seq fun ψ => ?_
  split
  · next e =>
    have s := mem_offDiag.1 e.choose_spec.1
    refine (Spares.round _ _).seq fun _ => (Spares.ordered _).seq fun _ => (Spares.lifted _).seq fun _ => (Spares.ordered _).seq fun _ =>
      (Spares.raise fun m => ?_).seq fun _ => accounts_spare h _
    rcases mem_union.1 m with m | m <;> split at m
    exacts [notMem_empty _ m, h (mem_singleton.1 m ▸ s.1), notMem_empty _ m, h (mem_singleton.1 m ▸ s.2.1)]
  · exact accounts_spare h _

/-- A run of the test on lanes names its senders alone. -/
theorem laneTest_spare {S : Finset p.Party} (h : j ∉ S) (v i c k t) : Holds (Mute X j) (j ∉ ·.named) (laneTest (X := X) v i c k S t) := by
  unfold laneTest
  refine Holds.seq _ fun s => Holds.seq _ fun χ => Holds.seq _ fun a => ?_
  dsimp only
  have last {e : Event p} (he : j ∉ e.named) {L T : Finset p.Party} {u : p.Party → Prop} [DecidablePred u] :
      j ∉ (((⟨∅, L⟩ : Event p).join e).join ⟨{i ∈ (S \ L) \ T | u i}, ∅⟩).named := fun m => by
    simp only [Event.join, empty_union, mem_union, mem_filter, mem_sdiff] at m
    exact m.elim he fun m => h m.1.1.1
  split
  · exact Holds.pure (last (notMem_empty j))
  · exact (verdicts_spare (fun m => h (mem_sdiff.1 m).1) _).bind fun e he => Holds.pure (last he)

/-- The steps after a refused release name signers alone. -/
theorem rescue_spare {v : View p} (h : j ∉ v.list.signers) (i c k Z) :
    Holds (Mute X j) (fun r => ∀ y ∈ r, j ∉ y.1.named) (rescue (X := X) v i c k Z) := by
  unfold rescue
  refine (laneTest_spare h _ _ _ _ _).bind fun e he => ?_
  split
  · exact Holds.pure nofun
  refine Holds.seq _ fun a => ?_
  dsimp only
  have last {e' : Event p} (he' : j ∉ e'.named) {L : Finset p.Party} : j ∉ ((e.join ⟨∅, L⟩).join e').named := fun m => by
    simp only [Event.join, union_empty, mem_union] at m
    exact m.elim he he'
  split
  · exact Holds.pure (by rintro _ ⟨⟩; exact last (notMem_empty j))
  · refine (laneTest_spare (fun m => h (mem_sdiff.1 m).1) _ _ _ _ _).bind fun e' he' => Holds.pure ?_
    rintro _ ⟨⟩; exact last he'

variable (j) in
/-- The end of a list does not name `j`. -/
def Unnamed : Ending p → Prop | .event e _ => j ∉ e.named | _ => True

/-- Opening the bodies keeps the signers and names signers alone. -/
theorem release_spare (k sumOf m) (l : List ℕ) {W : X.Walk} (h : j ∉ W.view.list.signers) :
    Spares j (Sum.elim (fun W' : X.Walk => j ∉ W'.view.list.signers) (Unnamed j)) (release k sumOf m l W) := by
  induction l generalizing W with
  | nil => exact Spares.pure h
  | cons n rest ih =>
    unfold release
    dsimp only
    refine (Spares.lifted _).seq fun b => (Spares.lifted _).seq fun no => (Spares.lifted _).seq fun yes => ?_
    split
    · exact ih h
    split
    · refine (Spares.lifted _).seq fun lock => (Spares.lifted _).seq fun σ => (Spares.lifted _).seq fun t => ?_
      split
      · exact (Spares.ordered _).seq fun _ => Spares.pure trivial
      · refine (Spares.does (rescue_spare h _ _ _ _)).bind fun r hr => ?_
        split
        · exact Spares.pure trivial
        · exact (Spares.lifted _).seq fun _ => Spares.pure (hr _ rfl)
    · refine (dispute_spare (by exact h)).seq fun _ => (Spares.raise fun m => ?_).seq fun _ => Spares.pure trivial
      dsimp only at m
      split_ifs at m
      exacts [h (mem_sdiff.1 m).1, h (mem_sdiff.1 m).1, notMem_empty _ m]

/-- The later requests name signers alone. -/
theorem rounds_spare (k sumOf toss) (plan : List ℕ) (D) {W : X.Walk} (h : j ∉ W.view.list.signers) :
    Spares j (Unnamed j) (Firm.rounds k sumOf toss plan D W) := by
  induction plan generalizing D W with
  | nil => exact Spares.pure trivial
  | cons more plan ih =>
    unfold Firm.rounds
    dsimp only
    refine (Spares.lifted _).seq fun picks => ?_
    split
    · exact (dispute_spare h).seq fun _ => Spares.pure trivial
    refine (Spares.round _ _).seq fun m => ?_
    split
    on_goal 1 => refine (Spares.lifted _).seq fun fit => ?_
    on_goal 2 => refine (Spares.pure (P := all) trivial).seq fun fit => ?_
    all_goals
      split
      · refine (release_spare k sumOf m _ (by exact h)).bind fun r a => ?_
        cases r; exacts [ih _ a, Spares.pure a]
      · exact (dispute_spare (by exact h)).seq fun _ => (Spares.raise fun m => h (mem_sdiff.1 m).1).seq fun _ => Spares.pure trivial

/-- A list names signers alone. -/
theorem serve_spare (k sumOf) {l : Listing p} (h : j ∉ l.signers) (plan) : Holds (Mute X j) (Unnamed j) (Firm.serve (X := X) k sumOf l plan) := by
  unfold Firm.serve
  refine (Spares.holds (P := Unnamed j) ?_).bind fun r hr => Holds.seq _ fun _ => Holds.pure ?_
  · refine (Spares.round _ _).seq fun m => ?_
    dsimp only
    split
    · exact rounds_spare _ _ _ _ _ h
    · exact (dispute_spare h).seq fun _ => Spares.pure trivial
  · cases r; exacts [hr.2 _ rfl, hr.1 _ rfl]

end RobustTables.Witness.Silent

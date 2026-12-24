import RobustTables.Witness.Names.Tools
import RobustTables.Witness.Rows.Silent

/-! # Cheaters that answer are never late -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {α β : Type} {P : α → Prop} {P' : β → Prop}
namespace Late
variable (X C) in
/-- The cheaters answer each round and each account, and end no batch. -/
def Heard : (x : Bytes ⊕ X.Order) → Two (fun _ => Out) Order.Reply x → Prop
  | .inr (.round ..), a => ∀ j ∈ C, a j ≠ none
  | .inr (.account S _), a => ∀ j ∈ S ∩ C, a j ≠ none
  | .inr (.settle ..), r => r = none
  | _, _ => True
variable (C) in
/-- The code ends with a value that meets `P`, or with an event that counts no cheater as late. -/
def Prompt (P : α → Prop) (w : X.Work α) : Prop := Holds (Heard X C) (fun | .ok a => P a | .error e => Disjoint e.late C) w.run
/-- No cheater is silent. -/
theorem silent_apart {γ : Type} {S : Finset p.Party} {a : p.Party → Option γ} (h : ∀ j ∈ C, a j ≠ none) : Disjoint {j ∈ S | a j = none} C :=
  disjoint_left.2 fun j hj m => h j m (mem_filter.1 hj).2
namespace Prompt
/-- A value. -/
theorem pure {a : α} (h : P a) : Prompt (X := X) C P (Pure.pure a) := h
/-- Two parts in a row. -/
theorem bind {w : X.Work α} {f : α → X.Work β} (h : Prompt C P w) (hf : ∀ a, P a → Prompt C P' (f a)) : Prompt C P' (w >>= f) :=
  Holds.bind h fun | .ok a, ha => hf a ha | .error _, he => he
/-- Two parts in a row, with no condition between. -/
theorem seq {w : X.Work α} {f : α → X.Work β} (h : Prompt C all w) (hf : ∀ a, Prompt C P' (f a)) : Prompt C P' (w >>= f) := h.bind fun a _ => hf a
/-- A part with no event. -/
theorem does {x : X.Office α} (h : Holds (Heard X C) P x) : Prompt C P (does x) := Holds.map h
/-- A part with no event and no condition. -/
theorem lifted (x : X.Office α) : Prompt C all (Firm.does x) := does (Holds.any _ fun _ => trivial)
/-- An order. -/
theorem ordered (x : X.Order) : Prompt C all (orders x) := lifted _
/-- An event with no late cheater. -/
theorem raise {e : Event p} (h : Disjoint e.late C) : Prompt (X := X) C all (raise e) := by
  unfold Firm.raise; split; exacts [h, trivial]
/-- An event with no late party. -/
theorem named (S : Finset p.Party) : Prompt (X := X) C all (Firm.raise { named := S }) := raise (disjoint_empty_left C)
/-- A round. -/
theorem round (S : Finset p.Party) (r : X.Round) : Prompt C all (round S r) :=
  (does (Holds.call (ok := Heard X C) (.inr (.round S r)))).bind fun _ ha => (raise (silent_apart ha)).seq fun _ => trivial
/-- A loop. -/
theorem forM {ι : Type} {f : ι → X.Work PUnit} (h : ∀ a, Prompt C all (f a)) (l : List ι) : Prompt C all (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).seq fun _ => ih
/-- A loop with values. -/
theorem mapM {ι : Type} {f : ι → X.Work α} (h : ∀ a, Prompt C all (f a)) (l : List ι) : Prompt C all (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => trivial
/-- The same property, in two parts. -/
theorem holds {w : X.Work α} (h : Prompt C P w) : Holds (Heard X C) (fun r => (∀ a, r = .ok a → P a) ∧ ∀ e, r = .error e → Disjoint e.late C) w.run :=
  Holds.mono h fun | .ok _, h => ⟨fun _ e => Except.ok.inj e ▸ h, nofun⟩ | .error _, h => ⟨nofun, fun _ e => Except.error.inj e ▸ h⟩
end Prompt
attribute [local irreducible] Holds Prompt

/-- Accounts count no cheater as late. -/
theorem verdicts_prompt (S c) : Holds (Heard X C) (fun e => Disjoint e.late C) (verdicts S c) :=
  Holds.map ((Holds.call (ok := Heard X C) (.inr (.account S c))).mono fun _ ha =>
    disjoint_left.2 fun j hj m => ha j (mem_inter.2 ⟨(mem_filter.1 hj).1, m⟩) (mem_filter.1 hj).2)
/-- The same, as a step that may end the code. -/
theorem accounts_prompt (S c) : Prompt (X := X) C all (accounts S c) := (Prompt.does (verdicts_prompt S c)).bind fun _ => Prompt.raise
/-- No cheater ends a batch. -/
theorem settle_prompt (b K) : Prompt (X := X) C all (settle b K) :=
  (Prompt.does (Holds.call (ok := Heard X C) (.inr (.settle b K)))).bind fun r hr => by obtain rfl : r = none := hr; exact Prompt.pure trivial
/-- The tests on an audited attempt. -/
theorem examine_prompt (S K s a slot c y) : Prompt (X := X) C all (examine S K s a slot c y) := by
  unfold examine
  dsimp only
  refine (Prompt.ordered _).seq fun w => ?_
  split
  on_goal 1 => refine (accounts_prompt _ _).seq fun _ => ?_
  all_goals
    refine (Prompt.named _).seq fun _ => ?_
    split
    · refine (Prompt.round _ _).seq fun z => ?_
      split
      · exact (accounts_prompt _ _).seq fun _ => .named _
      · exact .named _
    · exact Prompt.pure trivial
/-- A batch. -/
theorem prepare_prompt (A b size) : Prompt (X := X) C all (prepare A b size) := by
  unfold prepare
  exact (Prompt.ordered _).seq fun slot => (settle_prompt _ _).seq fun _ => (Prompt.round _ _).seq fun roots => (Prompt.ordered _).seq fun _ =>
    (Prompt.lifted _).seq fun K => (settle_prompt _ _).seq fun _ => (Prompt.round _ _).seq fun o => (Prompt.lifted _).seq fun s =>
    (Prompt.round _ _).seq fun y => (Prompt.forM (fun a => examine_prompt ..) _).seq fun _ => (Prompt.lifted _).seq fun again =>
    (Prompt.named _).seq fun _ => Prompt.mapM (fun a => (Prompt.ordered _).seq fun _ => Prompt.pure trivial) _
/-- A dispute. -/
theorem dispute_prompt (W : X.Walk) : Prompt C all (dispute W) := by
  unfold dispute
  dsimp only
  refine (Prompt.round _ _).seq fun ψ => ?_
  split
  · exact (Prompt.round _ _).seq fun _ => (Prompt.ordered _).seq fun _ => (Prompt.lifted _).seq fun _ => (Prompt.ordered _).seq fun _ =>
      (Prompt.named _).seq fun _ => accounts_prompt _ _
  · exact accounts_prompt _ _
/-- A run of (Z1). -/
theorem laneTest_prompt (S v i c k t) : Holds (Heard X C) (fun e => Disjoint e.late C) (laneTest (X := X) v i c k S t) := by
  unfold laneTest
  refine Holds.seq _ fun s => Holds.seq _ fun χ => (Holds.call (ok := Heard X C) (.inr (.round ..))).bind fun a ha => ?_
  dsimp only
  split
  · exact Holds.pure (by simpa [Event.join] using silent_apart ha)
  · exact (verdicts_prompt _ _).bind fun e he => Holds.pure (by simpa [Event.join, he] using silent_apart ha)
/-- (Z1) and (Z2). -/
theorem rescue_prompt (v i c k Z) : Holds (Heard X C) (fun r => ∀ y ∈ r, Disjoint y.1.late C) (rescue (X := X) v i c k Z) := by
  unfold rescue
  refine (laneTest_prompt _ _ _ _ _ _).bind fun e he => ?_
  split
  · exact Holds.pure nofun
  refine (Holds.call (ok := Heard X C) (.inr (.round ..))).bind fun a ha => ?_
  dsimp only
  split
  · exact Holds.pure (by rintro _ ⟨⟩; simpa [Event.join, he] using silent_apart ha)
  · refine (laneTest_prompt _ _ _ _ _ _).bind fun e' he' => Holds.pure ?_
    rintro _ ⟨⟩; simpa [Event.join, he, he'] using silent_apart ha
variable (C) in
/-- The end of a list counts no cheater as late. -/
def Timely : Ending p → Prop | .event e _ => Disjoint e.late C | _ => True
/-- The bodies of one request. -/
theorem release_prompt (k sumOf m) (l : List ℕ) (W : X.Walk) : Prompt C (Sum.elim all (Timely C)) (release k sumOf m l W) := by
  induction l generalizing W with
  | nil => exact Prompt.pure trivial
  | cons n rest ih =>
    unfold release
    dsimp only
    refine (Prompt.lifted _).seq fun b => (Prompt.lifted _).seq fun no => (Prompt.lifted _).seq fun yes => ?_
    split
    · exact ih _
    split
    · refine (Prompt.lifted _).seq fun lock => (Prompt.lifted _).seq fun σ => (Prompt.lifted _).seq fun t => ?_
      split
      · exact (Prompt.ordered _).seq fun _ => Prompt.pure trivial
      · refine (Prompt.does (rescue_prompt _ _ _ _ _)).bind fun r hr => ?_
        split
        · exact Prompt.pure trivial
        · exact (Prompt.lifted _).seq fun _ => Prompt.pure (hr _ rfl)
    · exact (dispute_prompt _).seq fun _ => (Prompt.named _).seq fun _ => Prompt.pure trivial
/-- The requests after List. -/
theorem rounds_prompt (k sumOf toss) (plan : List ℕ) (D) (W : X.Walk) : Prompt C (Timely C) (Firm.rounds k sumOf toss plan D W) := by
  induction plan generalizing D W with
  | nil => exact Prompt.pure trivial
  | cons more plan ih =>
    unfold Firm.rounds
    dsimp only
    refine (Prompt.lifted _).seq fun picks => ?_
    split
    · exact (dispute_prompt _).seq fun _ => Prompt.pure trivial
    refine (Prompt.round _ _).seq fun m => ?_
    split
    on_goal 1 => refine (Prompt.lifted _).seq fun fit => ?_
    on_goal 2 => refine (Prompt.pure (P := all) trivial).seq fun fit => ?_
    all_goals
      split
      · refine (release_prompt k sumOf m _ _).bind fun r a => ?_
        cases r; exacts [ih _ _, Prompt.pure a]
      · exact (dispute_prompt _).seq fun _ => (Prompt.named _).seq fun _ => Prompt.pure trivial
/-- A list. -/
theorem serve_prompt (k sumOf l plan) : Holds (Heard X C) (Timely C) (Firm.serve (X := X) k sumOf l plan) := by
  unfold Firm.serve
  refine (Prompt.holds (P := Timely C) ?_).bind fun r hr => Holds.seq _ fun _ => Holds.pure ?_
  · refine (Prompt.round _ _).seq fun m => ?_
    dsimp only
    split
    · exact rounds_prompt ..
    · exact (dispute_prompt _).seq fun _ => Prompt.pure trivial
  · cases r; exacts [hr.2 _ rfl, hr.1 _ rfl]
/-- The books after such an event. -/
theorem suffer_apart {B : Books p} {e : Event p} (h : Disjoint B.late C) (he : Disjoint e.late C) : Disjoint (B.suffer e).late C :=
  (disjoint_union_left.2 ⟨h, he⟩).mono_left sdiff_subset
/-- Many steps. -/
theorem session_prompt (k Q next) (n : ℕ) {B : Books p} (h : Disjoint B.late C) : Holds (Heard X C) (fun B => Disjoint B.late C) (session k Q next n B) := by
  induction n generalizing B with
  | zero => exact Holds.pure h
  | succ n ih =>
    unfold session
    dsimp only
    split
    · split
      · refine (Holds.map (P' := fun B => Disjoint B.late C) ((prepare_prompt _ _ _).holds.mono fun r hr => ?_)).bind fun _ => ih
        cases r; exacts [suffer_apart h (hr.2 _ rfl), h]
      · refine (Holds.map (P' := fun B => Disjoint B.late C) ((serve_prompt _ _ _ _).mono fun r hr => ?_)).bind fun _ => ih
        cases r
        case event e _ => exact suffer_apart (B := { B with attempts := _, kits := _, coins := _, lists := _ }) h hr
        all_goals exact h
      · exact (Holds.pure (P := fun B => Disjoint B.late C) h).bind fun _ => ih
    · exact (Holds.pure (P := fun B => Disjoint B.late C) h).bind fun _ => ih
end Late
open Late

variable {k : Public} {t : Twist X}
/-- Each cheater has an answer. -/
theorem each_some {f : p.Party → Code X β} : Holds free (fun a => ∀ j ∈ C, a j ≠ none) (each' C f) :=
  (holds_each_cheater (P := fun _ _ => True) fun _ _ => Holds.any _ fun _ => trivial).mono fun _ h j hj => (h j hj).elim fun _ e => e.1.trans_ne nofun
/-- What the cheaters reply is what the network hears. -/
theorem tell_free {Z : X.Cheats} {w : X.Word} {P : w.Reply → Prop} (h : ∀ s, Holds free (fun y => P y.1) (Z.act w s)) (N) : Holds free (fun y => P y.1) (tell Z w N) :=
  Holds.map (Holds.served (P := fun y : w.Reply × Z.σ => P y.1) _ (h _) _)
/-- The network passes the answers on. -/
theorem network_heard (x N) : Holds free (fun r => Heard X C x r.1) (network C (cheat C k t) x N) := by
  rcases x with x | x
  · exact Holds.any _ fun _ => trivial
  cases x
  case round S r =>
    refine Holds.seq _ fun h => (tell_free (w := .round S r h) (P := fun y => ∀ j ∈ C, y j ≠ none) (fun M => ?_) N).bind fun y hy j hj => (if_pos hj).trans_ne (hy j hj)
    cases r
    case lock | opens => exact Holds.map each_some
    case list => exact Holds.map (Holds.any _ fun _ _ _ => nofun)
    case step => exact Holds.seq _ fun _ => Holds.seq _ fun _ => each_some.bind fun _ h => h
    case dispute => exact Holds.seq _ fun _ => Holds.seq _ fun _ _ _ => nofun
    all_goals exact fun _ _ => nofun
  case account S c =>
    refine Holds.seq _ fun h => (tell_free (Z := cheat C k t) (w := .account S c h) (P := fun y => y = fun _ => some true) (fun _ => rfl) N).bind ?_
    rintro ⟨_, N⟩ rfl
    refine Holds.map (holds_each' (P := fun j a => j ∈ S ∩ C → a ≠ none) fun j => ?_)
    split
    · exact Holds.map (Holds.any _ fun _ _ => nofun)
    · next m => exact fun m' => (m m').elim
  case settle b K =>
    refine (tell_free (Z := cheat C k t) (w := .settle b K) (P := fun y => y = none) (fun _ => rfl) N).bind ?_
    rintro ⟨_, N⟩ rfl
    dsimp only
    rw [if_neg (by simp)]; exact Holds.pure rfl
  all_goals exact Holds.any _ fun _ => trivial
/-- **Cheaters that answer are never late.** At each end of each run, for each twist, the books count no cheater as late. -/
theorem never_late (C' Q H ν key next n) : ∀ r ∈ (ends C (cheat C k t) C' Q H ν key next n).support, Disjoint r.1.1.late C := by
  have office : Holds (Heard X C) (fun B => Disjoint B.late C) (coordinator X Q next n) :=
    Holds.seq _ fun | Option.none => Holds.pure (disjoint_empty_left C) | Option.some _ => session_prompt _ _ _ _ (disjoint_empty_left C)
  have both : Holds free (fun r => Disjoint r.1.late C) (together C (cheat C k t) Q next n) := Holds.serve network_heard office _
  have run : Holds free (fun r => Disjoint r.1.1.late C) (played C C' Q key (together C (cheat C k t) Q next n)) := Holds.served _ both _
  exact Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (run.bind fun r hr => Holds.seq _ fun _ => hr))))

end RobustTables.Witness.Names

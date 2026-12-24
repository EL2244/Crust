import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # The moves before the commit point, as sequences of aids -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q : Type} {R : Q → Type}

def entryOf (z : World G) (a : PrepRun G) (κ : PrepResult G) (o : PartyState G) (I : SessionId G) : Entry G :=
  let no := (z.committed.map (·.1)).idxOf I
  ⟨a.party, a.transcript.afterCommit, no, makes (z.committed.take no), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (z.committed.lookup I).getD 0 a.party⟩
def noted (first : Prog Q R (Party G → OutputShares)) (z : World G) (I : SessionId G) : Prog Q R (World G) :=
  if (z.committed.lookup I).isSome then pure z else (fun x => { z with committed := z.committed ++ [(I, x)] }) <$> first
def tabled (draw : Prog Q R (Table G)) (z : World G) (o : Option (SessionId G)) : Prog Q R (World G) := o.elim (pure z) fun I =>
  if (z.tables.lookup I).isSome then pure z else (fun T => { z with tables := (I, T) :: z.tables }) <$> draw
/-- The first reply does not give the run its own number, or it names a run that has not begun. -/
def Misnumbered (z : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) : Prop :=
  a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < z.runs.length)
def halted (z : World G) (c : ℕ) (a : PrepRun G) : World G := { z with runs := z.runs.set c { a with wait := none } }
def fresh0 (j : Party G) (t : Task G) : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
def isLock (x : Step) : Bool := x matches .commit
def Discloses (a : PrepRun G) : Prop :=
  a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ isLock y.1.step

variable [Bad] (Y : Aids G Q R) (I : SessionId G)
theorem pass_eq (z : World G) (a κ s) : (z.commit (Y.mode I) a κ).run s = a.transcript.sid.elim (pure ((.quiet, z), s)) fun J =>
    noted (Y.first I z a κ) z J >>= fun z' => Y.add I (entryOf z' a κ (z'.own a) J) >>= fun e =>
      (fun y => ((y.1, z'), y.2)) <$> State.enter Y.η e s := by
  unfold World.commit noted
  cases a.transcript.sid with
  | none => rfl
  | some J =>
    simp only [Option.elim]
    split_ifs
    · exact bind_bind _ _ _
    · refine Eq.trans ?_ (bind_bind _ _ _).symm
      exact ((bind_bind _ _ _).trans (bind_bind _ _ _)).trans (congrArg _ (funext fun _ => bind_bind _ _ _))
/-- The streams that a run takes as named: those with fallen parties, and in a key generation all. -/
def naming (a : PrepRun G) (p : Private G) (j : Party G) : Option (PairStreams × PairStreams) :=
  if j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ then p.named j else none
def replied (a : PrepRun G) (r : Broadcast G) (p : Private G) (x : ℕ → Pair) : PrepRun G := let n := a.transcript.past.length
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none,
           own := (⟨if n = 0 then naming a p else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, x) }
def dithed (a : PrepRun G) : Prog Q R (ℕ → Pair) :=
  if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then Y.dit I a.party else pure a.own.2
def goOn (z : World G) (s : State G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (f : PreCommit G (PrepResult G)) :
    Prog Q R ((Response G × World G) × State G) :=
  tabled (Y.tab I) z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) >>= fun z' => dithed Y I a >>= fun x =>
    (z'.settle (Y.mode I) c (replied a r p x) f).run s
/-- The private part p with the streams that a resharing lets the adversary name. -/
def narrowed (z : World G) (c : ℕ) (p : Private G) : Private G :=
  if ∃ a ∈ z.runs[c]?, a.transcript.task.receivers ≠ ∅ then { p with named := fun i => if i ∈ G.corrupt then p.named i else none } else p
theorem narrowed_named {z : World G} {c : ℕ} {a : PrepRun G} (e : z.runs[c]? = some a) (p : Private G) :
    (fun j => if j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ ∨ j ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers then
      (narrowed z c p).named j else none) = naming a p := by
  funext j
  by_cases u : a.transcript.task.receivers = ∅
  · simp [narrowed, naming, e, u]
  · have : ¬ a.transcript.task matches .keygen _ := by cases e : a.transcript.task <;> simp_all [Task.receivers]
    by_cases u' : j ∈ G.corrupt <;> simp [narrowed, naming, e, u, u', this]
theorem reply_eq (z : World G) (s c r p) : (MoulinMajority.Adaptive.answer Task.plan (Y.mode I) (.reply c r (narrowed z c p)) z).run s =
    z.runs[c]?.elim (pure ((.quiet, z), s)) fun a => (a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p).elim
      (pure ((.quiet, z), s)) fun y => if Misnumbered z c a r then pure ((.quiet, halted z c a), s) else
        Sum.elim (fun x => pure ((x, halted z c a), s)) (goOn Y I z s c a r p) y := by
  have e₀ : (narrowed z c p).received = p.received ∧ (narrowed z c p).spoiled = p.spoiled := by unfold narrowed; split_ifs <;> exact ⟨rfl, rfl⟩
  rw [MoulinMajority.Adaptive.answer]
  cases e₃ : z.runs[c]? with
  | none => rfl
  | some a =>
    have e' (f) : a.take z.tags f r (narrowed z c p) = a.take z.tags f r p := by simp only [Run.take, e₀]
    simp only [Option.elim, e', e₀]
    cases a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p with
    | none => rfl
    | some y =>
      simp only
      by_cases e : Misnumbered z c a r
      · rw [if_pos e, if_pos (by exact e)]; rfl
      · rw [if_neg e, if_neg (by exact e)]
        cases y with
        | inl x => rfl
        | inr f =>
          simp only [Sum.elim_inr, goOn, tabled, dithed, replied, ← narrowed_named e₃]
          by_cases e₁ : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 <;>
            (first | simp only [if_pos e₁] | simp only [if_neg e₁]) <;> cases Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with
          | none => first | rfl | exact bind_bind _ _ _
          | some I =>
            simp only [Option.elim]
            by_cases e₂ : (z.tables.lookup I).isSome
            · simp only [if_pos e₂]; first | rfl | exact bind_bind _ _ _
            · simp only [if_neg e₂]
              refine Eq.trans ?_ (bind_bind _ _ _).symm
              refine ((bind_bind _ _ _).trans (bind_bind _ _ _)).trans (congrArg _ (funext fun T => ?_))
              first | rfl | exact bind_bind _ _ _
def Admits (z : World G) (s : State G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.runs.length < G.maxRuns ∧ (s.share t j).isSome
theorem start_eq (z : World G) (s j t) : (begin (Y.mode I) j t z).run s =
    if Admits z s j t then (World.settle { z with runs := z.runs ++ [fresh0 j t] } (Y.mode I) z.runs.length (fresh0 j t) (t.plan.party t j)).run s
    else pure ((.quiet, z), s) := by
  rw [begin]
  by_cases e : Admits z s j t
  · rw [if_pos e]; exact congrFun (if_pos e) s
  · rw [if_neg e]; exact congrFun (if_neg e) s
theorem stop_eq (z : World G) (s c) : (MoulinMajority.Adaptive.answer Task.plan (Y.mode I) (.abort c) z).run s =
    z.runs[c]?.elim (pure ((.quiet, z), s)) fun a => pure ((if Discloses a then .disclosed (z.own a).streams a.own.2 else .quiet, halted z c a), s) := by
  rw [MoulinMajority.Adaptive.answer]
  cases z.runs[c]? with
  | none => rfl
  | some a =>
    by_cases e : Discloses a
    · simp only [Option.elim, if_pos e]; rw [if_pos (by exact e)]; rfl
    · simp only [Option.elim, if_neg e]; rw [if_neg (by exact e)]; rfl
end MoulinMajority.Adaptive.Code

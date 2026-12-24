-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapSide`.
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Adaptive.Static.Model.Steps
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPlan
import MoulinHelped.Adaptive.Static.Proof.Fast.UpHooks
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_sample)
open MoulinHelped.Adaptive.Brief (Box boxE boxI)
variable {G : Setup} (g : Oracles)

def callOf (z : Bool) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : Brief.Call G := let d := a.transcript; let no := a.own.1
  ⟨no, a.party, d, f.holds, f.shown, f.step, x, (f.body (additiveShares d.task a.party a.own.2)).sum,
    ∑ j ∈ d.task.signers \ G.corrupt, (f.body (additiveShares d.task j (s.sharesOf no j + vanishing d.task.committee j • s.fast.extra no))).sum,
    if z then (f.body (update (s.secrets a) .part 0)).sum else 0, fun τ j => (s.secrets a (.noise τ) (1 + j)).1⟩
def marked (a : OnlineRun G) (f : Outgoing G OutputShares) (r : Option Vals) (s : State G) : State G :=
  if r.isSome ∨ ∀ v, f.holds v then { s with fast.marks := ((a.party, a.transcript), 0) :: s.fast.marks } else s
def blank (s : State G) : State G :=
  { s with fast := { s.fast with pads := [], notes := [], marks := s.fast.marks.map fun m => (m.1, 0) } }
def boxOf (s : State G) (u : ℕ → Vals) : Box G :=
  ⟨fun d => s.fast.pads.lookup d, fun j d => s.fast.marks.lookup (j, d), fun d => (s.fast.notes.lookup d).getD 0, u⟩
def Acts (z : Bool) (pad : Pad G) (h : Brief.Host G) : Prop := ∀ a f x s u,
  (fixed g (pad a f x s)).map (fun r => (r.1, blank r.2, boxOf r.2 u)) =
    (h (.inr (callOf z a f x (blank s))) (boxOf s u)).map fun r => (r.1.getD 0, marked a f r.1 (blank s), r.2)

variable {z : Bool}
theorem lookup_cons' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List (α × β)) (a : α) (b : β) :
    (fun x => ((a, b) :: l).lookup x) = update (fun x => l.lookup x) a (some b) := funext fun x => by
  by_cases h : x = a
  · subst h; simp
  · rw [update_of_ne h, List.lookup_cons, show (x == a) = false from beq_false_of_ne h]
theorem marks_cons (j : Party G) (d : Transcript G) (y : Vals) (l : List ((Party G × Transcript G) × Vals)) :
    (fun i e => (((j, d), y) :: l).lookup (i, e)) =
      update (fun i e => l.lookup (i, e)) j (update (fun e => l.lookup (j, e)) d (some y)) := by
  funext i e
  refine (congrFun (lookup_cons' l (j, d) y) (i, e)).trans ?_
  by_cases h : i = j
  · subst h
    by_cases h' : e = d
    · subst h'; simp
    · rw [update_self, update_of_ne h', update_of_ne fun c => h' (Prod.mk.inj c).2]
  · rw [update_of_ne h, update_of_ne fun c => h (Prod.mk.inj c).1]
theorem last_eq (a : OnlineRun G) (f x) (s : State G) (u) : (boxOf s u).last (callOf z a f x (blank s)) = s.last a := by
  simp only [Box.last, boxOf, callOf, Brief.back, State.last, List.drop_one]
theorem formed_eq (a : OnlineRun G) (f : Outgoing G OutputShares) (x y : Vals) (s s' : State G) (u) (h : blank s' = blank s) :
    let r := s'.formed a f y; let q := (boxOf s' u).formed (callOf z a f x (blank s)) y
    (r.1, blank r.2, boxOf r.2 u) = (q.1.getD 0, marked a f q.1 (blank s), q.2) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show _ = marked a f (some (f.shown y)) _
    rw [marked, if_pos (.inl (Option.isSome_some ..)), ← h]; rfl
  · show Box.mk _ _ _ _ = Box.mk _ _ _ _
    congr 1
    exact marks_cons a.party a.transcript y _
theorem fails (a : OnlineRun G) {f : Outgoing G OutputShares} (s : State G) (u) (h : ¬ f.holds (s.last a)) :
    (PMF.pure ((0 : Vals), s)).map (fun r => (r.1, blank r.2, boxOf r.2 u)) = (PMF.pure ((none : Option Vals), boxOf s u)).map
      fun r => (r.1.getD 0, marked a f r.1 (blank s), r.2) := by
  rw [PMF.pure_map, PMF.pure_map, marked, if_neg (not_or.2 ⟨nofun, fun e => h (e _)⟩)]; rfl
theorem acts_padded : Acts (G := G) g z State.padded boxE := by
  intro a f x s u
  simp only [State.padded, boxE, Brief.eager, last_eq]
  show _ = PMF.map _ (if f.holds (s.last a) then _ else _)
  split_ifs with h
  · rw [fixed_bind, PMF.map_bind, PMF.map_comp]
    have e : fixed g ((s.fast.pads.lookup a.transcript).elim ((fun π j => padOver j (a.transcript.task.signers \ G.corrupt) (fun i => (π j i, π i j)) .online) <$>
        sample (unif (Table G))) pure) = ((boxOf s u).pads a.transcript).elim
        ((unif (Table G)).map fun π j => padOver j (Brief.honest a.transcript) (fun i => (π j i, π i j)) .online) pure := by
      show _ = (s.fast.pads.lookup a.transcript).elim _ _
      cases s.fast.pads.lookup a.transcript
      · rw [Option.elim, fixed_map, fixed_sample]; rfl
      · rfl
    rw [e]
    refine congrArg (PMF.bind _) (funext fun v => (PMF.pure_map ..).trans (congrArg PMF.pure ?_))
    refine (formed_eq (z := z) a f x _ s { s with fast.pads := (a.transcript, v) :: s.fast.pads } u rfl).trans ?_
    have : boxOf { s with fast.pads := (a.transcript, v) :: s.fast.pads } u =
        { boxOf s u with pads := update (boxOf s u).pads a.transcript (some v) } := by
      show Box.mk _ _ _ _ = Box.mk _ _ _ _
      congr 1
      exact lookup_cons' _ _ _
    rw [this]; rfl
  · exact fails a s u h
theorem mem_keys {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) : (l.lookup a).isSome ↔ a ∈ l.map (·.1) := by
  simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := a)]
theorem Last_eq (a : OnlineRun G) (f x) (s : State G) (u) : (boxOf s u).Last (callOf z a f x (blank s)) ↔ s.Last a :=
  forall₂_congr fun j _ => mem_keys s.fast.marks (j, a.transcript)
theorem ite_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (x y : α) : ite p x y = ite q x y :=
  if_congr h rfl rfl
theorem veil_eq (a : OnlineRun G) (f : Outgoing G OutputShares) (x) (s : State G) (u v) :
    Brief.ideal (callOf z a f x (blank s)) (boxOf s u) v = s.macMask a v f.step := by
  obtain ⟨body, echo, lists, spread, step, holds, shown⟩ := f
  have e {p : ℕ → Prop} {d d' : DecidablePred p} (l : List ℕ) :
      l.filter (fun x => @decide (p x) (d x)) = l.filter fun x => @decide (p x) (d' x) := by
    rw [Subsingleton.elim d d']
  cases step with
  | testValue c => exact congrArg (fun l : List ℕ => cut (0, 8 * l.length) v) (e _)
  | accept gv =>
    have hl : (callOf z a ⟨body, echo, lists, spread, .accept gv, holds, shown⟩ x (blank s)).live =
      ((a.transcript.past.getD 2 {}).request.1).filter (gv · ≠ none) := e _
    show cut _ _ = cut _ _
    rw [hl]
    refine congrArg (cut _) (funext fun k => congrArg (Prod.mk _) (ite_iff (and_congr (forall₂_congr fun n _ => ?_) Iff.rfl) ..))
    rw [show (callOf z a ⟨body, echo, lists, spread, .accept gv, holds, shown⟩ x (blank s)).ts = (a.transcript.past.getD 2 {}).request.1 from rfl]
    exact iff_of_eq (congrArg (fun m => (((a.transcript.past.getD 1 {}).sum - (s.fast.notes.lookup ⟨a.transcript.task, a.transcript.past.drop 2⟩).getD 0) m).2 = 0)
      (congrArg (fun m => 1536 * m + n) rfl))
  | release gv =>
    have hl : (callOf z a ⟨body, echo, lists, spread, .release gv, holds, shown⟩ x (blank s)).live =
      ((a.transcript.past.getD 3 {}).request.1).filter (gv · ≠ none) := e _
    show cut _ _ = cut _ _
    rw [hl]
    refine congrArg (cut _) (funext fun k => ite_iff (and_congr (forall₂_congr fun n _ => ?_) Iff.rfl) ..)
    rw [show (callOf z a ⟨body, echo, lists, spread, .release gv, holds, shown⟩ x (blank s)).ts = (a.transcript.past.getD 3 {}).request.1 from rfl]
    generalize 1536 * _ + n = m
    rfl
  | _ => rfl
theorem acts_ideal : Acts (G := G) g true State.ideal boxI := by
  intro a f x s u
  simp only [State.ideal, boxI, Brief.lazy, last_eq]
  show _ = PMF.map _ (if f.holds (s.last a) then _ else _)
  by_cases h : f.holds (s.last a)
  swap
  · rw [if_neg h, if_neg h]; exact fails a s u h
  rw [if_pos h, if_pos h, fixed_bind, fixed_map, fixed_sample, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun v => (PMF.pure_map ..).trans (congrArg PMF.pure ?_))
  refine (formed_eq (z := true) a f x _ s _ u (by rfl)).trans ?_
  simp only [comp, Box.sends, veil_eq, Last_eq]
  have e (y n) : boxOf { s with fast.pads := (a.transcript, y) :: s.fast.pads, fast.notes := (if s.Last a then [(a.transcript, n)] else []) ++ s.fast.notes } u =
      { boxOf s u with
        pads := update (boxOf s u).pads a.transcript (some y)
        notes := if s.Last a then update (boxOf s u).notes a.transcript n else (boxOf s u).notes } := by
    show Box.mk _ _ _ _ = Box.mk _ _ _ _
    congr 1
    · exact lookup_cons' _ _ _
    · split_ifs
      · funext d
        rw [List.singleton_append, congrFun (lookup_cons' s.fast.notes a.transcript n) d]
        by_cases c : d = a.transcript
        · subst c; simp
        · rw [update_of_ne c, update_of_ne c]; rfl
      · rfl
  rw [e]; rfl
end MoulinHelped.Adaptive.Gap

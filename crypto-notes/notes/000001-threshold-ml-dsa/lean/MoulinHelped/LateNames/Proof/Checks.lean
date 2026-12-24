import MoulinHelped.LateNames.Proof.Base
/-! # Checks on the game with late names -/
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)

theorem late_of_early {G : Setup} (ρ : Task G → Plan) {x : Move G} {w : World G} (h : x.Early w) : w.late ρ x = w := by
  cases x with
  | reply c r p =>
    have : w.runs.modify c (·.rename ρ p.named) = w.runs := by
      refine List.ext_getElem? fun n => ?_
      rw [List.getElem?_modify]
      rcases e : w.runs[n]? with _ | a
      · rfl
      by_cases k : c = n
      swap; · simp [k]
      subst k
      simp only [Option.map_eq_map, Option.map_some, if_true, PrepRun.rename]
      split_ifs with u
      swap; · rfl
      rw [h a e u.1 u.2.2]; obtain ⟨_, _, _, l, _, _⟩ := a
      cases l <;> simp
    simp only [World.late, this]
  | _ => rfl
theorem sameWhenEarly : SameWhenEarly := fun _ _ _ μ x z h => by rw [hostLate, late_of_early _ h]
namespace Control
/-- Three parties, the last corrupt. -/
abbrev G3 : Setup := ⟨3, 9, 9, 9, 9, 9, {2}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
abbrev tk : Task G3 := .keygen 0
variable (μ : Mode G3 Id)
def w0 : World G3 := ⟨[], [], [], []⟩
def r1 : Broadcast G3 := { nonces := fun _ => .inl 0 }
def none' : Private G3 := ⟨fun _ => none, 0, ∅⟩
theorem allMembers : G3.members 0 = univ := by ext; simp [Setup.members]
theorem taskOk : tk.Ok :=
  ⟨by simp [Task.parties, Task.committee], by simp only [Task.parties, allMembers]; exact univ_nonempty, by simp only [Task.Enough, allMembers]; decide, trivial⟩
def w1 : World G3 := (answerLate Task.plan μ (.start 0 tk) w0).2
theorem s1 (h : ∀ t j, μ.takes t j = true) : ∃ k s b, (w1 μ).runs = [⟨0, ⟨tk, []⟩, (none', 0), [(s, b)], some k, none⟩] ∧ s.echo = ∅ ∧ s.lists = false ∧
    ∀ r l, ∃ s' k', k r l = .send s' k' ∧ s'.echo = ∅ ∧ s'.lists = false ∧ ∀ r l, ∃ s'' k'', k' r l = .send s'' k'' := by
  have c : tk.Ok ∧ (0 : Party G3) ∈ (tk.parties ∪ tk.receivers) \ G3.corrupt ∧
      w0.runs.length < G3.maxRuns ∧ μ.takes tk 0 = true ∧ (tk.IsLeader 0 →
        w0.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = tk.cap.1) < tk.cap.2) :=
    ⟨taskOk, by simp only [Task.parties, allMembers]; decide, by decide, h _ _, fun _ => by simp [w0, Task.cap]⟩
  have e : w1 μ = (World.settle { w0 with runs := w0.runs ++ [⟨0, ⟨tk, []⟩, (none', 0), [], none, none⟩] } μ w0.runs.length
      ⟨0, ⟨tk, []⟩, (none', 0), [], none, none⟩ (Plan.party tk (Task.plan tk) 0) : Response G3 × World G3).2 := by
    unfold w1 answerLate World.late answer
    exact congrArg Prod.snd (if_pos c)
  have z : ∃ k, Plan.party tk (Task.plan tk) 0 = .send {} k ∧ ∀ r l, ∃ s' k', k r l = .send s' k' ∧ s'.echo = ∅ ∧ s'.lists = false ∧ ∀ r l, ∃ s'' k'', k' r l = .send s'' k'' := by
    refine ⟨_, rfl, fun r l => ?_⟩
    have a : ¬ tk.slots ≠ 0 := by simp [Task.slots]
    have b : tk.receivers = ∅ := rfl
    simp only [PartySteps.bind, if_neg a, if_pos b]
    exact ⟨_, _, rfl, rfl, rfl, fun r l => ⟨_, _, rfl⟩⟩
  obtain ⟨k, hk, hk'⟩ := z
  rw [e, hk]
  exact ⟨k, {}, _, rfl, rfl, rfl, hk'⟩

theorem replied (w : World G3) (j : Party G3) (past : List (Broadcast G3)) (o) (s b lg k) (hw : w.runs = [⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩])
    (he : s.echo = ∅) (hl : s.lists = false) (r : Broadcast G3) (p : Private G3) (hr : r.nonces = fun _ => .inl 0)
    (hk : ∀ r l, ∃ s' k', k r l = .send s' k') :
    ∃ s' k' b' o' l, k r l = .send s' k' ∧ (answer Task.plan μ (.reply 0 r p) w).2.runs = [⟨j, ⟨tk, r :: past⟩, o', (s', b') :: (s, b) :: lg, some k', none⟩] ∧
      o'.1.named = if past.length = 0 then p.named else o.1.named := by
  obtain ⟨s', k', e⟩ := hk r (if s.spread then p.received false else r.list)
  have t : Run.take (⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ : PrepRun G3) w.tags (fun i => past.length = 2 ∧ w.KeysDiffer ⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ i) r p = some (.inr (.send s' k')) := by
    simp [Run.take, he, hl, e]; rfl
  unfold answer
  simp only [hw, List.getElem?_cons_zero, t, hr, Task.attempts, ne_eq, not_true_eq_false, and_false, if_false, List.length_singleton]
  rw [if_neg (by simp)]
  simp only [true_or, or_true, if_true]
  split
  · split_ifs
    all_goals exact ⟨s', k', _, _, _, e, by simp only [bind, pure, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [*]⟩
  · split_ifs
    all_goals exact ⟨s', k', _, _, _, e, by simp only [bind, pure, Functor.map, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [*]⟩

/-- In play: a start, a reply that names nothing, and a reply to round 2 that names x for the corrupt party. In the late game the run
then holds x, and in the game without late names it holds no name. -/
theorem inPlay (h : ∀ t j, μ.takes t j = true) (x : PairStreams × PairStreams) :
    let w2 := (answerLate Task.plan μ (.reply 0 r1 none') (w1 μ)).2
    let p : Private G3 := ⟨fun _ => some x, 0, ∅⟩
    (∃ a, (answerLate Task.plan μ (.reply 0 r1 p) w2).2.runs = [a] ∧ a.own.1.named 2 = some x ∧ a.wait.isSome ∧ a.transcript.past.length = 2) ∧
    (∃ a, (answer Task.plan μ (.reply 0 r1 p) w2).2.runs = [a] ∧ a.own.1.named 2 = none) := by
  intro w2 p
  obtain ⟨k, s, b, e1, he, hl, hk⟩ := s1 μ h
  have l1 : ((w1 μ).late Task.plan (.reply 0 r1 none')).runs = [⟨0, ⟨tk, []⟩, (none', 0), [(s, b)], some k, none⟩] := by
    simp [World.late, e1, PrepRun.rename]
  obtain ⟨s', k', b', o', l, ek, e2, n2⟩ := replied μ _ 0 [] _ s b [] k l1 he hl r1 none' rfl (fun r l => let ⟨a, b, c, _⟩ := hk r l; ⟨a, b, c⟩)
  obtain ⟨s2, k2, ek2, he2, hl2, hk2⟩ := hk r1 l
  rw [ek] at ek2; cases ek2
  have e2' : w2.runs = _ := e2
  have n2' : o'.1.named = fun _ => none := n2
  constructor
  · have l2 : ∃ o b'', (w2.late Task.plan (.reply 0 r1 p)).runs = [⟨0, ⟨tk, [r1]⟩, o, [(s', b''), (s, b)], some k', none⟩] ∧ o.1.named 2 = some x := by
      refine ⟨_, _, by simp only [World.late, e2', List.modify_zero_cons, PrepRun.rename]; rw [if_pos (by simp)]; rfl, by simp [renamed, p]⟩
    obtain ⟨o, b'', l2, n⟩ := l2
    obtain ⟨_, _, _, o3, _, _, e3, n3⟩ := replied μ _ 0 [r1] o s' b'' _ k' l2 he2 hl2 r1 p rfl hk2
    exact ⟨_, e3, by rw [show o3.1.named = o.1.named from n3]; exact n, rfl, rfl⟩
  · obtain ⟨_, _, _, o3, _, _, e3, n3⟩ := replied μ _ 0 [r1] o' s' b' _ k' e2' he2 hl2 r1 p rfl hk2
    exact ⟨_, e3, by rw [show o3.1.named = o'.1.named from n3, n2']⟩
theorem setupOk : G3.Ok := ⟨by decide, fun ρ => by
  by_cases e : ρ = 0
  · subst e; rw [allMembers]
    exact ⟨fun a _ b _ u => Nat.succ_lt_succ u, by decide, .inr ⟨by decide, by decide, rfl⟩⟩
  · have : G3.members ρ = ∅ := by ext; simp [Setup.members, Ne.symm e]
    rw [this]; exact ⟨fun _ u => by simp at u, by simp, .inl rfl⟩⟩
end Control
theorem namesCount : NamesCount := ⟨Control.G3, 0, 2, Control.tk, Control.r1, Control.setupOk, by decide, fun μ x h =>
  let ⟨⟨a, u, v, w, _⟩, o⟩ := Control.inPlay μ h x; ⟨⟨a, u, v, w⟩, o⟩⟩
end MoulinHelped.LateNames

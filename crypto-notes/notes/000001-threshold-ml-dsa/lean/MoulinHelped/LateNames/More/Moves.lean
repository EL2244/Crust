import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
/-! # A late name moves the deal and changes a message -/
noncomputable section
namespace MoulinHelped.LateNames.Moves
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)

/-- A name with a point of the kept deal and a pad of the opening in round 3. -/
def nm : PairStreams × PairStreams := (fun u _ => if u = .opening (.ofNat 32 3) ∨ u = .point true then 1 else 0, 0)
theorem moved {G : Setup} {t : Task G} {i h c a : Party G} (hc : G.corrupt = {c}) (hh : h ≠ c) (ha : a ≠ c) (u : t.Unseeded true i h)
    (s : (t.seeded true i).toFinset = {a, c}) (w : ((((G.point h : ℕ) : Twin) - (G.point a : ℕ)) * (((G.point c : ℕ) : Twin) - (G.point a : ℕ))⁻¹).1 ≠ 0)
     (n : 0 < Check.ceilDiv (t.plan.count t true).1 t.width) :
    dealOn Task.plan t i (renamed (fun _ => none) fun _ => some nm) true h ≠ dealOn Task.plan t i (fun _ => none) true h := fun e => by
  replace w : (MoulinMajority.weight G.point {a, c} c (G.point h)).1 ≠ 0 := by
    rwa [MoulinMajority.weight, prod_eq_single_of_mem a (by simp [ha]) fun b m ne => by simp only [mem_erase, mem_insert, mem_singleton] at m; tauto]
  have e := congrArg (fun v : Vals => (v 0).1) e
  simp only [dealOn, Plan.entry, if_pos u, cut, n, if_true, PartyState.curve, MoulinMajority.through, s, sum_pair ha] at e
  simp [renamed, hc, hh, ha, nm, nth] at e
  exact w e
/-- Four parties, the third corrupt. -/
abbrev G4 : Setup := ⟨4, 9, 9, 9, 9, 9, {2}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
abbrev tk : Task G4 := .keygen 0
variable (μ : Mode G4 Id)
def w0 : World G4 := ⟨[], [], [], []⟩
def r1 : Broadcast G4 := { nonces := fun _ => .inl 0 }
def none' : Private G4 := ⟨fun _ => none, 0, ∅⟩
theorem allMembers : G4.members 0 = univ := by ext; simp [Setup.members]
theorem taskOk : tk.Ok :=
  ⟨by simp [Task.parties, Task.committee], by simp only [Task.parties, allMembers]; exact univ_nonempty, by simp only [Task.Enough, allMembers]; decide, trivial⟩
def w1 : World G4 := (answerLate Task.plan μ (.start 0 tk) w0).2
theorem replied (w : World G4) (j : Party G4) (past : List (Broadcast G4)) (o) (s b lg k) (hw : w.runs = [⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩])
    (he : s.echo = ∅) (hl : s.lists = false) (r : Broadcast G4) (p : Private G4) (hr : r.nonces = fun _ => .inl 0)
    (hk : ∀ r l, ∃ s' k', k r l = .send s' k') :
    ∃ s' k' b' o' l, k r l = .send s' k' ∧ (answer Task.plan μ (.reply 0 r p) w).2.runs = [⟨j, ⟨tk, r :: past⟩, o', (s', b') :: (s, b) :: lg, some k', none⟩] ∧
      o'.1.named = if past.length = 0 then p.named else o.1.named := by
  obtain ⟨s', k', e⟩ := hk r (if s.spread then p.received false else r.list)
  have t : Run.take (⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ : PrepRun G4) w.tags (fun i => past.length = 2 ∧ w.KeysDiffer ⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ i) r p = some (.inr (.send s' k')) := by
    simp [Run.take, he, hl, e]; rfl
  unfold answer
  simp only [hw, List.getElem?_cons_zero, t, hr, Task.attempts, ne_eq, not_true_eq_false, and_false, if_false, List.length_singleton]
  rw [if_neg (by simp)]
  simp only [true_or, or_true, if_true]
  split
  · split_ifs
    all_goals exact ⟨s', k', _, _, _, e, by simp only [bind, pure, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [*]⟩
  · split_ifs
    all_goals exact ⟨s', k', _, _, _, e, by simp only [bind, pure, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [*]⟩

theorem setupOk : G4.Ok := by
  refine ⟨fun j => ⟨by simp, by have := j.2; simp only at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (by simp), ?_⟩⟩
  by_cases h : ρ = 0
  · subst h; exact .inr ⟨by decide, by rw [allMembers]; decide, rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
def body3 (o : PartyState G4) : Vals := o.padded tk 0 3 (Task.plan tk).signs fun n => (Task.plan tk).eval tk 0 o (cell false n) ^ 2
/-- The message of round 3 changes on each table. -/
theorem differs_any (w : World G4) (a : PrepRun G4) (hn : a.own.1.named = fun _ => none) :
    body3 (w.own { a with own := ({ a.own.1 with named := renamed a.own.1.named fun _ => some nm }, a.own.2) }) ≠ body3 (w.own a) := by
  intro e
  set o₁ := w.own { a with own := ({ a.own.1 with named := renamed a.own.1.named fun _ => some nm }, a.own.2) } with h₁
  set o₀ := w.own a with h₀
  have s₀ : o₀.streams 2 = 0 := by simp [h₀, World.own, hn]
  have s₁ : o₁.streams = fun j => if j = 2 then nm else o₀.streams j := by
    funext j; by_cases u : j = 2 <;> simp [h₁, h₀, World.own, hn, renamed, u]
  have r : o₁.received = o₀.received := rfl
  have pts : (Task.plan tk).points tk 0 o₁ false = (Task.plan tk).points tk 0 o₀ false := by
    have p (j) : (o₁.streams j).1 (.point false) = (o₀.streams j).1 (.point false) := by
      rw [s₁]; dsimp only; split_ifs with u
      · subst u; rw [s₀]; funext _; simp [nm]
      · rfl
    have p' (j u) : (o₁.streams j).2 u = (o₀.streams j).2 u := by
      rw [s₁]; dsimp only; split_ifs with v
      · subst v; rw [s₀]; simp [nm]
      · rfl
    simp only [Plan.points, PartyState.curve, p, p', r]
  have ev (n) : (Task.plan tk).eval tk 0 o₁ (cell false n) = (Task.plan tk).eval tk 0 o₀ (cell false n) := congrArg (fun v : Vals => (v n).1) pts
  have d : tk.dealers = [0, 1, 2] := by simp only [Task.dealers, Task.holders, Task.parties, allMembers, Fin.sort_univ]; rfl
  have e2 := congrArg (fun v : Vals => (v 0).1) e
  have g : 0 < (Task.plan tk).signs := by decide
  simp only [body3, PartyState.padded, ev, cut, g, if_true, Pi.add_apply, Prod.fst_add, add_right_inj, d] at e2
  have u : ([0, 1, 2] : List (Party G4)).toFinset = {0, 1, 2} := by decide
  have v : ({0, 1, 2} : Finset (Party G4)).erase 0 = {1, 2} := by decide
  rw [s₁] at e2
  simp [padOver, u, v, nm, nth, s₀] at e2
def tabs (T : Table G4) (tb : List (SessionId G4 × Table G4)) (d : Transcript G4) : List (SessionId G4 × Table G4) :=
  match d.sid with | some I => if (tb.lookup I).isSome then tb else (I, T) :: tb | none => tb
theorem said (T : Table G4) (hT : ∀ w, μ.table w = T) (w : World G4) (j : Party G4) (past : List (Broadcast G4)) (o) (s b lg k)
    (hw : w.runs = [⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩])
    (he : s.echo = ∅) (hl : s.lists = false) (r : Broadcast G4) (p : Private G4) (hr : r.nonces = fun _ => .inl 0) (s' k')
    (e : k r (if s.spread then p.received false else r.list) = .send s' k') :
    (answer Task.plan μ (.reply 0 r p) w).1 = .sent (s'.body (World.own ⟨[], [], tabs T w.tables ⟨tk, r :: past⟩, []⟩
      ⟨j, ⟨tk, r :: past⟩, (⟨if past.length = 0 then p.named else o.1.named, tk.receives past.length o.1.received p.received, ∅⟩, o.2), [], none, none⟩)) := by
  have t : Run.take (⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ : PrepRun G4) w.tags (fun i => past.length = 2 ∧ w.KeysDiffer ⟨j, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ i) r p = some (.inr (.send s' k')) := by
    simp [Run.take, he, hl, e]; rfl
  unfold answer
  simp only [hw, List.getElem?_cons_zero, t, hr, Task.attempts, ne_eq, not_true_eq_false, and_false, if_false, List.length_singleton]
  rw [if_neg (by simp)]
  simp only [true_or, or_true, if_true]
  split
  · rename_i I hI
    by_cases h1 : (w.tables.lookup I).isSome
    · simp only [h1, if_true, bind, pure, World.settle, tabs, hI]; rfl
    · simp only [h1, bind, pure, Functor.map, World.settle, tabs, hI, hT]; rfl
  · rename_i hI
    exfalso; simp [Transcript.sid] at hI
/-- The check in play: after a start and a first reply, the same reply to round 2 gets two different messages in the two games. -/
theorem in_play (T : Table G4) (hT : ∀ w, μ.table w = T) (h : ∀ t j, μ.takes t j = true) :
    let w2 := (answerLate Task.plan μ (.reply 0 r1 none') (w1 μ)).2
    let p : Private G4 := ⟨fun _ => some nm, 0, ∅⟩
    ∃ b b', (answerLate Task.plan μ (.reply 0 r1 p) w2).1 = .sent b ∧ (answer Task.plan μ (.reply 0 r1 p) w2).1 = .sent b' ∧ b.sum ≠ b'.sum := by
  intro w2 p
  have c : tk.Ok ∧ (0 : Party G4) ∈ (tk.parties ∪ tk.receivers) \ G4.corrupt ∧
      w0.runs.length < G4.maxRuns ∧ μ.takes tk 0 = true ∧ (tk.IsLeader 0 →
        w0.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = tk.cap.1) < tk.cap.2) :=
    ⟨taskOk, by simp only [Task.parties, allMembers]; decide, by decide, h _ _, fun _ => by simp [w0, Task.cap]⟩
  have e : w1 μ = (World.settle { w0 with runs := w0.runs ++ [⟨0, ⟨tk, []⟩, (none', 0), [], none, none⟩] } μ w0.runs.length
      ⟨0, ⟨tk, []⟩, (none', 0), [], none, none⟩ (Plan.party tk (Task.plan tk) 0) : Response G4 × World G4).2 := by
    unfold w1 answerLate World.late answer
    exact congrArg Prod.snd (if_pos c)
  have z : ∃ k, Plan.party tk (Task.plan tk) 0 = .send {} k ∧ ∀ r l, ∃ s' k', k r l = .send s' k' ∧ s'.echo = ∅ ∧ s'.lists = false ∧
      ∀ r l, ∃ s'' k'', k' r l = .send s'' k'' ∧ ∀ o, (s''.body o).sum = body3 o := by
    refine ⟨_, rfl, fun r l => ?_⟩
    have a : ¬ tk.slots ≠ 0 := by simp [Task.slots]
    have b : tk.receivers = ∅ := rfl
    simp only [PartySteps.bind, if_neg a, if_pos b]
    exact ⟨_, _, rfl, rfl, rfl, fun r l => ⟨_, _, rfl, fun o => rfl⟩⟩
  obtain ⟨k, hk, hk'⟩ := z
  have e1 : ∃ b, (w1 μ).runs = [⟨0, ⟨tk, []⟩, (none', 0), [({}, b)], some k, none⟩] := by rw [e, hk]; exact ⟨_, rfl⟩
  obtain ⟨b, e1⟩ := e1
  have l1 : ((w1 μ).late Task.plan (.reply 0 r1 none')).runs = [⟨0, ⟨tk, []⟩, (none', 0), [({}, b)], some k, none⟩] := by
    simp [World.late, e1, PrepRun.rename]
  obtain ⟨s', k', b', o', l, ek, e2, n2⟩ := replied μ _ 0 [] _ {} b [] k l1 rfl rfl r1 none' rfl (fun r l => let ⟨a, b, c, _⟩ := hk' r l; ⟨a, b, c⟩)
  obtain ⟨s2, k2, ek2, he2, hl2, hk2⟩ := hk' r1 l
  rw [ek] at ek2; cases ek2
  have e2' : w2.runs = _ := e2
  have n2' : o'.1.named = fun _ => none := n2
  obtain ⟨s3, k3, e3, body⟩ := hk2 r1 (if s'.spread then p.received false else r1.list)
  have l2 : ∃ b'', (w2.late Task.plan (.reply 0 r1 p)).runs = [⟨0, ⟨tk, [r1]⟩, ({ o'.1 with named := renamed o'.1.named p.named }, o'.2), [(s', b''), ({}, b)], some k', none⟩] :=
    ⟨_, by simp only [World.late, e2', List.modify_zero_cons, PrepRun.rename]; rw [if_pos (by simp)]; rfl⟩
  obtain ⟨b'', l2⟩ := l2
  refine ⟨_, _, said μ T hT _ 0 [r1] _ s' b'' _ k' l2 he2 hl2 r1 p rfl s3 k3 e3, said μ T hT _ 0 [r1] o' s' b' _ k' e2' he2 hl2 r1 p rfl s3 k3 e3, ?_⟩
  rw [body, body]
  exact differs_any ⟨[], [], tabs T w2.tables ⟨tk, [r1, r1]⟩, []⟩
    ⟨0, ⟨tk, [r1, r1]⟩, (⟨o'.1.named, tk.receives 1 o'.1.received p.received, ∅⟩, o'.2), [], none, none⟩ n2'

theorem two {x : Twin} (h : x = 2) : x.1 ≠ 0 := by rw [h]; show (2 : Moulin.Fp) ≠ 0; decide +kernel
theorem changes : NameChangesMessage := by
  have d : tk.dealers = [0, 1, 2] := by simp only [Task.dealers, Task.holders, Task.parties, allMembers, Fin.sort_univ]; rfl
  have o : tk.dealtTo true = [0, 1, 2, 3] := by simp only [Task.dealtTo, Task.receivers, Task.parties, allMembers, Fin.sort_univ, if_true]; rfl
  have s : tk.seeded true 0 = [1, 2] := by rw [Task.seeded, o, d]; rfl
  refine ⟨G4, 0, 3, r1, nm, setupOk, by decide, by decide, by decide, moved (c := 2) (a := 1) rfl (by decide) (by decide) ⟨by rw [d]; decide, by rw [o]; decide, by decide,
    by rw [s]; decide⟩ (by rw [s]; decide) (two ?_) (by rw [Task.width, d]; decide), fun μ T hT h => in_play μ T hT h⟩
  show (((4 : ℕ) : Twin) - (2 : ℕ)) * (((3 : ℕ) : Twin) - (2 : ℕ))⁻¹ = 2
  norm_num
/-- Two committees of three at T = 2 and f = 1, with one corrupt party in each. -/
abbrev G2 : Setup := ⟨6, 9, 9, 9, 9, 9, {1, 4}, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem old2 : G2.members 0 = {0, 1, 2} := by decide
theorem new2 : G2.members 1 = {3, 4, 5} := by decide
theorem ok2 : G2.Ok := by
  refine ⟨fun j => ⟨by simp, by simp only; omega⟩, fun ρ => ⟨fun a ma b mb h => ?_, ?_, ?_⟩⟩
  · have := (mem_filter.1 ma).2; have := (mem_filter.1 mb).2; have : a.val < b.val := h
    simp only at *; omega
  · rcases ρ with _ | _ | ρ
    · rw [old2]; decide
    · rw [show G2.members (0 + 1) = _ from new2]; decide
    · rw [show G2.members (ρ + 1 + 1) = ∅ from eq_empty_of_forall_notMem fun j hj => by have := (mem_filter.1 hj).2; have := j.2; simp only at *; omega]; simp
  · rcases ρ with _ | _ | ρ
    · exact .inr ⟨by decide, by rw [old2]; decide, rfl⟩
    · exact .inr ⟨by decide, by rw [show G2.members (0 + 1) = _ from new2]; decide, rfl⟩
    · exact .inl (eq_empty_of_forall_notMem fun j hj => by have := (mem_filter.1 hj).2; have := j.2; simp only at *; omega)
theorem reshares : NameMovesResharing := by
  obtain ⟨key, home⟩ : ∃ key : KeyInfo, key.committee = 0 := ⟨⟨0, 0, 0, Classical.arbitrary _, 0⟩, rfl⟩
  let t : Task G2 := .reshare {0, 1} key 1
  have srt (l : List (Party G2)) (s) (e : s = l.toFinset) (n : l.Nodup) (p : l.Pairwise (· ≤ ·)) : s.sort (· ≤ ·) = l := e ▸ (List.toFinset_sort _ n).2 p
  have d : t.dealers = [0, 1] := srt _ _ (by decide) (by decide) (by decide)
  have o : t.dealtTo true = [3, 4, 5] := by
    simp only [t, Task.dealtTo, Task.receivers, new2, if_true]; rw [if_neg (by decide)]; exact srt _ _ (by decide) (by decide) (by decide)
  have s : t.seeded true 0 = [4, 5] := by rw [Task.seeded, o, d]; rfl
  have u : t.Unseeded true 0 3 := ⟨by rw [d]; decide, by rw [o]; decide, by decide, by rw [s]; decide⟩
  have s' : (t.seeded true 0).toFinset = {5, 4} := by rw [s]; decide
  have n : 0 < Check.ceilDiv (t.plan.count t true).1 t.width := by
    rw [Task.width, d, Task.f, show t.committee = 0 from home]; show 0 < Check.ceilDiv 5976 _; decide
  refine ⟨G2, {0, 1}, key, 1, 0, 3, nm, ok2, ⟨by simp only [Task.parties, Task.committee, home, old2]; decide, ⟨0, by simp [Task.parties]⟩, by simp only [Task.Enough]; decide,
    by rw [home]; decide, rfl, by rw [new2]; decide⟩, by decide, rfl, by rw [new2]; decide, fun e => ?_, by decide, by simp [Task.cap]⟩
  have w : (MoulinMajority.weight G2.point {5, 4} (4 : Party G2) (G2.point (3 : Party G2))).1 ≠ 0 := by
    rw [MoulinMajority.weight, prod_eq_single_of_mem (5 : Party G2) (by simp) fun b m ne => by simp only [mem_erase, mem_insert, mem_singleton] at m; tauto]
    refine two ?_
    show (((1 : ℕ) : Twin) - (3 : ℕ)) * (((2 : ℕ) : Twin) - (3 : ℕ))⁻¹ = 2
    norm_num
  have e := congrArg (fun v : Vals => (v 0).1) e
  change (dealOn Task.plan t 0 _ true 3 0).1 = (dealOn Task.plan t 0 _ true 3 0).1 at e
  simp only [dealOn, Plan.entry, if_pos u, cut, n, if_true, PartyState.curve, MoulinMajority.through, s', sum_pair (show (5 : Party G2) ≠ 4 by decide)] at e
  simp [renamed, nm, nth] at e
  exact w e
theorem idle : OldNamesIdle := fun G S key ρ i h x ok hi hc => by
  obtain ⟨sub, -, -, ne, -, ne'⟩ := ok
  have hd : (Task.reshare S key ρ).dealtTo true = (G.members ρ).sort (· ≤ ·) := by
    have r : (Task.reshare S key ρ).receivers ≠ ∅ := ne'.ne_empty
    unfold Task.dealtTo; rw [if_pos rfl, if_neg r]; rfl
  have hn : i ∉ (Task.reshare S key ρ).dealtTo true := by
    rw [hd, mem_sort]; intro m
    have a := (mem_filter.1 m).2; have b := (mem_filter.1 (sub hi)).2
    exact ne (a.symm.trans b)
  intro s; apply s
  unfold dealOn Plan.entry
  split_ifs with u
  swap; · rfl
  have hh : h ∉ G.corrupt := hc h (by have := u.2.1; rwa [hd, mem_sort] at this)
  have e1 : ∀ j ∈ ((Task.reshare S key ρ).seeded true i).toFinset, j ∉ G.corrupt := fun j m => by
    rw [List.mem_toFinset, Task.seeded, if_neg hn] at m
    have := List.mem_rotate.1 (List.mem_of_mem_take m)
    rw [hd, mem_sort] at this; exact hc j this
  simp only [PartyState.curve, MoulinMajority.through, renamed, if_neg hh]
  congr 2
  exact sum_congr rfl fun j m => by rw [if_neg (e1 j m)]
theorem reads : ReadsNewName := fun G w a x j y h1 h2 h3 hj hx => by
  unfold PrepRun.rename; dsimp only; rw [if_pos ⟨h1, h2, h3⟩]; simp [World.own, renamed, hj, hx]
theorem logs : ShiftMovesLog := by
  intro G μ t i h x nb ok hi hs cap cap' tk r w
  let n' : Private G := ⟨fun _ => none, 0, ∅⟩
  let w0 : World G := ⟨[], [], [], []⟩
  have c : t.Ok ∧ i ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧
      w0.runs.length < G.maxRuns ∧ μ.takes t i = true ∧ (t.IsLeader i →
        w0.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :=
    ⟨ok, by simp only [mem_sdiff, mem_union] at hi ⊢; exact ⟨.inl hi.1, hi.2⟩, cap, tk, fun _ => by simpa [w0] using cap'⟩
  have e : (answerLate Task.plan μ (.start i t) w0).2 = (World.settle { w0 with runs := w0.runs ++ [⟨i, ⟨t, []⟩, (n', 0), [], none, none⟩] } μ w0.runs.length
      ⟨i, ⟨t, []⟩, (n', 0), [], none, none⟩ (Plan.party t (Task.plan t) i) : Response G × World G).2 := by
    unfold answerLate World.late answer
    exact congrArg Prod.snd (if_pos c)
  have z : ∃ k, Plan.party t (Task.plan t) i = .send {} k ∧ ∀ r l, ∃ s' k', k r l = .send s' k' := by
    refine ⟨_, rfl, fun r l => ?_⟩
    have a : ¬ t.slots ≠ 0 := by cases t <;> simp_all [Task.slots]
    simp only [PartySteps.bind, if_neg a]
    exact ⟨_, _, rfl⟩
  obtain ⟨k, hk, hk'⟩ := z
  have e1 : ∃ b, (answerLate Task.plan μ (.start i t) w0).2.runs = [⟨i, ⟨t, []⟩, (n', 0), [({}, b)], some k, none⟩] := by rw [e, hk]; exact ⟨_, rfl⟩
  obtain ⟨b, e1⟩ := e1
  set w1 := ((answerLate Task.plan μ (.start i t) w0).2).late Task.plan (.reply 0 r n') with hw1
  have hw : w1.runs = [⟨i, ⟨t, []⟩, (n', 0), [({}, b)], some k, none⟩] := by
    simp [hw1, World.late, e1, PrepRun.rename]
  obtain ⟨s', k', ek⟩ := hk' r r.list
  have tk' : Run.take (⟨i, ⟨t, []⟩, (n', 0), [({}, b)], some k, none⟩ : PrepRun G) w1.tags (fun j => ([] : List (Broadcast G)).length = 2 ∧ w1.KeysDiffer ⟨i, ⟨t, []⟩, (n', 0), [({}, b)], some k, none⟩ j) r n' = some (.inr (.send s' k')) := by
    simp [Run.take, ek]; rfl
  have e2 : ∃ b' o', w.runs = [⟨i, ⟨t, [r]⟩, o', [(s', b'), ({}, b)], some k', none⟩] ∧ o'.1.named = fun _ => none := by
    show ∃ b' o', (answer Task.plan μ (.reply 0 r n') w1).2.runs = _ ∧ _
    unfold answer
    simp only [hw, List.getElem?_cons_zero, tk', List.length_singleton]
    rw [if_neg (by simp [r])]
    simp only [List.length_nil, zero_ne_one, false_and, if_false]
    split
    · split_ifs
      all_goals exact ⟨_, _, by simp only [bind, pure, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [n']⟩
    · exact ⟨_, _, by simp only [bind, pure, World.settle, Run.send, hw, List.set_cons_zero]; rfl, by simp [n']⟩
  obtain ⟨b', o', e2, n2⟩ := e2
  simp only [World.late, e2, List.modify_zero_cons, PrepRun.rename]
  rw [if_pos ⟨rfl, rfl, nb⟩]
  simp only [List.map_cons, List.map_nil, List.modifyHead_cons, n2, ne_eq, List.cons.injEq, and_true, add_eq_left, sub_eq_zero]
  exact hs
end MoulinHelped.LateNames.Moves

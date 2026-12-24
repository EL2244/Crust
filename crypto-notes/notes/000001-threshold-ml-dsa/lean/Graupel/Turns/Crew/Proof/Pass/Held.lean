import Graupel.KeySeed.Proof
import Graupel.Turns.Crew.Proof.Held
import Graupel.Turns.Crew.Proof.Pass.Reading
import Graupel.Turns.Crew.Statement.Pass.Dealers
/-! # Graupel by turns, the count at a pass: the games from the keys on, and the relay keeps the record -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.OnRequest (Rule InStep agree_cut)
open Graupel.Release (Opens)
open Graupel.Turns.Crew.Held (rule askAll atOnce cut_plain cut_last cut_allows cut_approved)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {α : Type}

/-- The whole game's answer, with the entries that meet the test. -/
def noting (test : Test E) (x : Move (scheme F Z)) (g : Config (scheme F Z) × Noted) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F Z) × Noted) :=
  (fun r => (r.1, r.2, meeting F Z test g.1.state x r.1 ++ g.2)) <$> (model F Z).answer x g.1
/-- The entries of a move on request. -/
def added (test : Test E) (state : Party → State E) : (x : Move (rule F Z).scheme) → x.Reply → Noted
  | .step i run (.inr (.inl x)), r => meeting F Z test state (.step i run (.inr x)) (r.map fun y => ((rule F Z).read y.1, y.2))
  | _, _ => []
theorem heldAnswer_eq (test x) (g : Config (rule F Z).scheme × Noted) : heldAnswer F Z test x g = (fun r => (r.1, r.2,
    added test (fun j => (g.1.state j).1) x r.1 ++ g.2)) <$> ((rule F Z).model (model F Z)).answer x g.1 := by
  rcases x with _ | ⟨_, _, _ | _ | _⟩ | _ | _ <;> rfl
theorem meeting_read (test g i run x) (y : Option (Output × List (Note types))) : meeting F Z test g (.step i run x)
    (y.map fun y => ((rule F Z).read (Held.sent y.1), y.2)) = meeting F Z test g (.step i run x) y := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | v') <;> rcases y with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> rfl
theorem host_noted (test x k g l) : ((rule F Z).host x k).serve (noting test) (g, l) =
    (fun r => (r.1, r.2, added test g.state x r.1.1 ++ l)) <$> ((rule F Z).host x k).serve (model F Z).answer g := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad e]
      rcases x with c | (_ | _ | _ | _ | _ | _ | _) | a <;> rfl
    rcases x with c | x | a
    · erw [Rule.host_whole e run (.inl c)]
      simp only [serve_map, serve_call, noting, Functor.map_map]
      rfl
    · erw [Rule.host_whole e run (.inr x)]
      simp only [serve_map, serve_call, noting, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (fun y => (_, _, y ++ l))
        ((meeting_read test _ i run _ r.1).symm.trans (congrArg _ (by cases r.1 <;> rfl))))
    · rw [Rule.host_ask e]; rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad' e]; rfl
    · rw [Rule.host_corrupt e]
      simp only [serve_map, serve_call, noting, Functor.map_map]
      rfl
  · exact x.elim
theorem goal_cut (l f) (g : Config (scheme F Z)) : goal F Z l f { g with log := (rule F Z).cut g.log } = goal F Z l f g := by
  have a := agree_cut (M := model F Z) (W := rule F Z) (w := g.log)
  have r : Locked F Z l ((rule F Z).cut g.log) = Locked F Z l g.log := by
    ext rid y z S msg c
    refine ⟨fun ⟨run, cmd, I, m, k, x, x', a, p, q, v, n⟩ => ?_, fun ⟨run, cmd, I, m, k, x, x', a, p, q, v, n⟩ => ?_⟩
    · obtain ⟨u, v⟩ := (cut_last _).1 ⟨_, v⟩
      exact ⟨run, cmd, I, m, k, x, u, a, (cut_plain _ (y := .openers ..) nofun).1 p,
        (cut_plain _ (y := .other (.valueShares x)) nofun).1 q, v, n⟩
    · obtain ⟨u, v⟩ := (cut_last _).2 ⟨_, v⟩
      exact ⟨run, cmd, I, m, k, x, u, a, (cut_plain _ (y := .openers ..) nofun).2 p,
        (cut_plain _ (y := .other (.valueShares x)) nofun).2 q, v, n⟩
  simp only [goal, Model.forged, Model.valid, Unsigned, Passed, a.protects, a.new, a.corrupt, cut_approved, r]; rfl
/-- From any first states, the run on request is the run of the relay. -/
theorem relay_same (test : Test E) (C : Finset Party) (A : Held.Player F Z (Forgery types)) (table : Table) (s : Party → State E) :
    ((A (table, fun i => if i ∈ C then some (s i, (rule F Z).empty) else none)).serve (heldAnswer F Z test)
      (⟨⟨table, C.toList.map .corrupt⟩, fun i => (s i, (rule F Z).empty), ()⟩, []) >>= fun r =>
        (rule F Z).goal (goal F Z r.2.2) r.1 r.2.1).Same
    ((Held.relay F Z A (table, fun i => if i ∈ C then some (s i) else none)).serve (noting test)
      (⟨⟨table, C.toList.map .corrupt⟩, s, ()⟩, []) >>= fun r => goal F Z r.2.2 r.1 r.2.1) := by
  have run : Held.relay F Z A (table, fun i => if i ∈ C then some (s i) else none) = Prod.fst <$>
      (A (table, fun i => if i ∈ C then some (s i, (rule F Z).empty) else none)).serve (rule F Z).host
        fun i => if i ∈ C then none else some (rule F Z).empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (A (table, x)).serve (rule F Z).host y) (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases m : i ∈ C <;> simp only [m, if_true, if_false] <;> rfl
  rw [run, serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  refine InStep.serve (I := fun s u => (rule F Z).Tied s.1 (u.1, u.2.1) ∧ s.2 = u.2.2) (fun x s ⟨k, g, l⟩ κ κ' ⟨h, e⟩ u => ?_) _
    ⟨⟨rfl, Rule.matches_start _, fun _ => rfl, rfl, fun i => if_congr (by simp [Log.Corrupt]) rfl rfl⟩, rfl⟩
    fun a s ⟨k, g, l⟩ ⟨h, e⟩ => .of_eq ?_
  · dsimp only at h e ⊢
    rw [← goal_cut l a g, e, Rule.goal, h.log, funext h.state, h.shared]
  · dsimp only at h e ⊢
    rw [heldAnswer_eq, host_noted, bind_map_left, bind_map_left, bind_map_left]
    have := Rule.inStep (W := rule F Z) (M := model F Z) cut_allows (fun _ => rfl) x s.1 (k, g)
      (fun r => κ (r.1, r.2, added test (fun j => (s.1.state j).1) x r.1 ++ s.2)) (fun r => κ' (r.1, r.2.1, r.2.2, added test g.state x r.1 ++ l)) h
      fun r t t' tied => u r _ _ ⟨tied, by rw [e, funext h.state]⟩
    rwa [Rule.joined, bind_map_left] at this
theorem held_relay (C A) : forgeHeld F Z C A = forge F Z C (Held.relay F Z A) := by
  refine Prog.Same.pr ?_ _
  simp only [play, LawfulMonad.bind_assoc, bind_map_left]
  exact .right _ fun d => relay_same Opens C A d.1 d.2.1

/-! ## The converse -/
/-- The relay over the whole game with its record. -/
def relaying (test : Test E) (x : Move (rule F Z).scheme) (u : (Party → Option OnRequest.Store) × Config (scheme F Z) × Noted) :
    Prog Oracle Oracle.Ans (x.Reply × (Party → Option OnRequest.Store) × Config (scheme F Z) × Noted) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((rule F Z).host x u.1).serve (noting test) u.2
theorem relaying_eq (test x k g l) : relaying test x (k, g, l) =
    (fun r => (r.1, r.2.1, r.2.2, added test g.state x r.1 ++ l)) <$> (rule F Z).joined (model F Z) x (k, g) := by
  rw [relaying, host_noted, Rule.joined, Functor.map_map, Functor.map_map]
theorem asks_noted (test i run) (L : List OnRequest.Ask) (k g l) :
    (L.mapM fun a => Rule.stepping (W := rule F Z) i run (.inr (.inr a))).serve (relaying test) (k, g, l) =
      (fun r => (r.1, r.2.1, r.2.2, l)) <$>
        (L.mapM fun a => Rule.stepping (W := rule F Z) i run (.inr (.inr a))).serve ((rule F Z).joined (model F Z)) (k, g) := by
  induction L generalizing k g with
  | nil => rfl
  | cons a L ih =>
    simp only [List.mapM_cons, serve_seq, serve_call, relaying_eq, bind_map_left, _root_.map_bind, serve_pure, map_pure]
    exact bind_congr fun r => (congrArg (· >>= _) (ih ..)).trans (bind_map_left ..)
theorem recall_noted (test x e k g l) : ((askAll F Z).host x e).serve (relaying test) (k, g, l) =
    (fun r => (r.1, r.2.1, r.2.2, meeting F Z test g.state x r.1.1 ++ l)) <$>
      ((askAll F Z).host x e).serve ((rule F Z).joined (model F Z)) (k, g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rw [Rule.Recall.host_step, serve_seq, serve_seq, serve_call, serve_call, relaying_eq, bind_map_left, _root_.map_bind]
    refine bind_congr fun ⟨y, k', g'⟩ => ?_
    rcases y with _ | ⟨y, n⟩
    · rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    simp only [Option.elim, serve_seq, _root_.map_bind, serve_pure, map_pure]
    refine (congrArg (· >>= _) (asks_noted ..)).trans ((bind_map_left ..).trans
      (bind_congr fun r => congrArg (fun m => Prog.ret (_, _, _, m ++ l)) ?_))
    rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> try rfl
    rcases y with y | _ | _ | _ <;> rfl
  · rw [Rule.Recall.host_corrupt, serve_map, serve_map, serve_call, serve_call, relaying_eq, Functor.map_map, Functor.map_map]; rfl
  · exact x.elim
theorem relay_atOnce (C A) : forge F Z C (Held.relay F Z (atOnce F Z A)) = forge F Z C A := by
  refine Prog.Same.pr ?_ _
  simp only [play, LawfulMonad.bind_assoc]
  refine .right _ fun d => ?_
  have run : Held.relay F Z (atOnce F Z A) (d.1, fun i => if i ∈ C then some (d.2.1 i) else none) = Prod.fst <$>
      (Prod.fst <$> (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (askAll F Z).host fun _ => (rule F Z).empty).serve
        (rule F Z).host fun i => if i ∈ C then none else some (rule F Z).empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (Prod.fst <$> (A (d.1, x)).serve (askAll F Z).host fun _ => (rule F Z).empty).serve
      (rule F Z).host y) (funext fun i => ?_) (funext fun i => ?_) <;> by_cases m : i ∈ C <;> simp only [m, if_true, if_false] <;> rfl
  rw [run, serve_map, serve_map, serve_map, serve_serve_pair, serve_serve_pair]
  simp only [bind_map_left]
  refine InStep.serve (I := fun u s => Rule.Follows (W := rule F Z) Eq (u.1, u.2.1, u.2.2.1) s.1 ∧ u.2.2.2 = s.2)
    (fun x ⟨e, k, g, l⟩ s κ κ' ⟨h, same⟩ u => ?_) _ ⟨⟨rfl, fun i => ?_⟩, rfl⟩ fun a u s t => .of_eq (by rw [t.2]; exact congrArg _ t.1.1)
  · by_cases m : i ∈ C <;> simp [Log.Corrupt, m]
  · have := (askAll F Z).inStep (M := model F Z) (J := Eq) (f := id) (by rintro run x y e _ rfl; exact ⟨Held.askAll_whole .., rfl⟩)
      x (e, k, g) s.1 (fun r => κ (r.1, r.2.1, r.2.2.1, r.2.2.2, entries F Z g.state x r.1 ++ l))
      (fun r => κ' (r.1, r.2, entries F Z s.1.state x r.1 ++ s.2)) h fun r t t' w => u r _ _ ⟨w, by rw [← same, ← h.1]⟩
    rw [Rule.Recall.joined, bind_map_left, Rule.through_id] at this
    refine Prog.Same.trans (.of_eq ?_) (this.trans (.of_eq ((congrArg (· >>= _) (serve_call ..)).trans (bind_map_left ..).symm)))
    refine (bind_map_left ..).trans ?_
    exact (congrArg (· >>= _) (recall_noted Opens x e k g l)).trans (bind_map_left ..)
end Graupel.Turns.Crew.Pass

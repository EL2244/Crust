import Graupel.Proof.Strong.Release.Split
import Graupel.Turns.Keys.Strong.Proof.Zero.Plan
/-! # After key generation, the strong forms of form 0 by turns: what the goals mean at a fixed table -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Conf)
open Graupel.Release (Entry)
open Graupel.Release.Marks.Up (pointVal spot yields_point)
open Graupel.OneMore.Up (Fine yields_mapM yields_accepts)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Yields yields_recompute yields_digest)
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (t : (z : Graupel.Oracle) → z.Ans) (l : List Entry)
  (w : Log (Crew.scheme F Z)) (h : Threshold.Holding Crew.types) (msg : Bytes)

/-- An attempt that excuses picked the point p at the least honest member of its crew. -/
def Picks (p : Bytes) : Prop := ∃ c run u x n, .step c run (.inr (.openers u)) (Crew.Output.other (.valueShares x)) n ∈ w.events ∧
  ∃ S rid view A b a, openedAt F Z w c run = some (S, msg, rid, view, A) ∧ bodiesOf F Z w c rid = some b ∧
    IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} c ∧ (∃ v z, z.1.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v) z S) ∧
    pointVal t w.pub.A (muOf (fun y => t (.H y)) w.pub.pk msg) A rid b u a = some p
/-- The two goals at the table t. -/
def Wins : Form → Listed → Prop
  | .points, a => let ok := Fine (fun y => t (.H y)) a.1.key a.2.1
    (Crew.model F Z).Protects w true a.1 ∧ ((∃ s ∈ a.2.2, ok s ∧ ¬ Picks F Z t l w a.1 a.2.1 (spot t a.1.key a.2.1 s)) ∨
      ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, ok s ∧ ok s' ∧ s ≠ s' ∧ spot t a.1.key a.2.1 s = spot t a.1.key a.2.1 s')
  | .more, a => (∀ s ∈ a.2.2, Fine (fun y => t (.H y)) a.1.key a.2.1 s) ∧ a.2.2.Nodup ∧ (Crew.model F Z).Protects w true a.1 ∧
      excused F Z l w a.1 a.2.1 < a.2.2.length
def eventPoints (μ : Bytes) : Event (Crew.scheme F Z) → List Bytes
  | .step c run (.inr (.openers u)) (.other (.valueShares _)) _ => (openedAt F Z w c run).elim [] fun (S, m, rid, view, A) =>
      (bodiesOf F Z w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if m = msg ∧ IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} c ∧ ∃ v' z, z.1.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v') z S
        then pointVal t w.pub.A μ A rid x u a else none
  | _ => []
theorem mem_eventPoints (p) :
    p ∈ (w.events.map (eventPoints F Z t l w h msg (muOf (fun y => t (.H y)) w.pub.pk msg))).flatten ↔ Picks F Z t l w h msg p := by
  simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and]
  refine ⟨fun ⟨e, m, u⟩ => ?_, fun ⟨c, run, u, x, n, m, S, rid, view, A, b, a, one, two, least, ex, e⟩ => ⟨_, m, ?_⟩⟩
  · unfold eventPoints at u
    split at u
    swap; · cases u
    next c run o x n =>
    rcases one : openedAt F Z w c run with _ | ⟨S, m', rid, view, A⟩ <;> rw [one] at u
    · cases u
    rcases two : bodiesOf F Z w c rid with _ | b <;> simp only [two, Option.elim] at u
    · cases u
    obtain ⟨a, -, e⟩ := List.mem_filterMap.1 u
    obtain ⟨⟨rfl, least, ex⟩, e⟩ := Option.ite_none_right_eq_some.1 e
    exact ⟨c, run, o, x, n, m, S, rid, view, A, b, a, one, two, least, ex, e⟩
  · simp only [eventPoints, one, two, Option.elim]
    exact List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos ⟨trivial, least, ex⟩).trans e⟩
variable {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {ora : (z : Crew.Oracle) → Prog Q R z.Ans} {t}
  (u : ∀ z, fixed g (ora (.inl z)) = .pure (t z))
include u
theorem fixed_picked : fixed g ((picked F Z l w h msg).via ora) =
    .pure (w.events.map (eventPoints F Z t l w h msg (muOf (fun y => t (.H y)) w.pub.pk msg))).flatten := by
  let ev (p : Graupel.Code E (List Bytes)) := fixed g ((p.via fun y => Crew.primitives F (fun _ => 0) (.inl y)).via ora)
  have v (z) : Yields ev (oracle z) (t z) := fun k =>
    (fixed_bind g (ora (.inl z)) _).trans ((congrArg (PMF.bind · _) (u z)).trans (PMF.pure_bind ..))
  refine (congrArg ev (bind_pure _).symm).trans (((yields_digest (v := fun y => t (.H y)) (fun y => v (.H y)) _ _).bind
    (Yields.map _ (yields_mapM (fun e => ?_) _))) pure)
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  rcases openedAt F Z w c run with _ | ⟨S, m, rid, view, A⟩
  · exact .pure _
  dsimp only [Option.elim]
  cases bodiesOf F Z w c rid
  · exact .pure _
  · exact (Yields.each fun a => by split_ifs; exacts [yields_point v _ _ _ _ _ _ _, .pure _]).map _
/-- Under any route that answers Graupel's oracles by t, a goal returns its meaning at t. -/
theorem fixed_goal (form a) (c : Conf F Z) : fixed g ((goal F Z form l a c).via ora) = .pure (Wins F Z t l c.log form a) := by
  let ev (p : Prog Crew.Oracle Crew.Oracle.Ans Prop) := fixed g (p.via ora)
  have v (y) : Yields ev (call (R := Crew.Oracle.Ans) (Sum.inl (Oracle.H y))) (t (.H y)) := fun k =>
    (fixed_bind g (ora (.inl (.H y))) _).trans ((congrArg (PMF.bind · _) (u _)).trans (PMF.pure_bind ..))
  cases form
  · refine (yields_mapM (ev := ev) (w := fun s => (s, Fine (fun y => t (.H y)) a.1.key a.2.1 s, spot t a.1.key a.2.1 s))
      (fun s => (yields_accepts v _ _ s).bind ((yields_recompute v a.1.key a.2.1 s).bind
        (f := fun r => pure (s, Fine (fun y => t (.H y)) a.1.key a.2.1 s, r.1 ++ w1Encode r.2.1)) (.pure _))) _ _).trans ?_
    refine (congrArg (fixed g) (Hop.via_bind ..)).trans ((fixed_bind ..).trans ((congrArg (PMF.bind · _)
      (fixed_picked F Z l c.log a.1 a.2.1 u)).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure ?_))))
    simp only [Wins, mem_eventPoints, List.mem_map, exists_exists_and_eq_and]
  · refine (yields_mapM (ev := ev) (yields_accepts v a.1.key a.2.1) _ _).trans (congrArg PMF.pure ?_)
    simp only [Wins, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
omit u
/-- The goals read the log and no state. -/
theorem goal_log (form a) {c c' : Conf F Z} (e : c.log = c'.log) : goal F Z form l a c = goal F Z form l a c' := by
  obtain ⟨w, _, _⟩ := c; obtain ⟨_, _, _⟩ := c'; cases e; cases form <;> rfl
end Graupel.Turns.Keys.Strong.Zero

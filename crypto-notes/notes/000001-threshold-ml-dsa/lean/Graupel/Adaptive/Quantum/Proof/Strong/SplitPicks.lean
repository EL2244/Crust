import Graupel.Adaptive.Quantum.Proof.Strong.Plan
import Graupel.Adaptive.Whole.Witness.Base
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # The adaptive game at a fixed table: the picked points, and the hash at a picked point -/
noncomputable section
namespace Graupel.Adaptive.Strong.Split
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Adaptive.Control (prfOf oraOf down downLog downEvent move_down entries_down relay' step_down)
open Graupel.Control (Sure sure_bind sure_map sure_pure)
open Graupel.OneMore (unpack)
open Graupel.OneMore.Up (yields_mapM)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields)
open Graupel.Release.Marks.Up (pointVal yields_point point_of_pick)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (g : (z : Query) → z.Ans)

/-! ## Values -/
/-- The hash of FIPS 204 in the table. -/
abbrev hashOf (y : Bytes) : Out := g (.inl (.H y))
section
variable (w : Log (scheme F T N)) (l : List Mark) (h : Threshold.Holding types) (msg : Bytes)
def Picks (c : Party) (r : Request types) (o : Attempt → ByParty Opener) (a : Attempt) : Prop :=
  r.share = h ∧ r.msg = msg ∧ (∃ z, ReleasedOn F T N w l r o a z) ∧ IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c
def eventPoints (μ : Bytes) : Event (scheme F T N) → List Bytes
  | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim [] fun (r, rid) =>
      (bodiesOf F T N w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if Picks F T N w l h msg c r o a then pointVal (oraOf g) w.pub.A μ r.signers rid x o a else none
  | _ => []
def pickedVal : List Bytes := (w.events.map (eventPoints F T N g w l h msg (muOf (hashOf g) w.pub.pk msg))).flatten
theorem fixed_picked : fixed g (picked F T N w l h msg) = .pure (pickedVal F T N g w l h msg) := by
  let ev (p : Code E (List Bytes)) := fixed g (p.via (answers F fun _ => 0))
  have u (z) : Yields ev (oracle z) (oraOf g z) := fun _ => rfl
  refine Eq.trans (congrArg ev (bind_pure _).symm) (Yields.bind (ev := ev) (Sign.yields_digest (v := hashOf g) (fun y => u (.H y)) _ _)
    (Yields.map _ (yields_mapM (w := eventPoints F T N g w l h msg (muOf (hashOf g) w.pub.pk msg)) (fun e => ?_) _)) pure)
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  cases requestOf F T N w c run with
  | none => exact .pure _
  | some q =>
    obtain ⟨r, rid⟩ := q
    dsimp only [Option.elim]
    cases bodiesOf F T N w c rid with
    | none => exact .pure _
    | some x => exact (Yields.each fun a => by unfold Picks; split_ifs; exacts [yields_point u _ _ _ _ _ _ _, .pure _]).map _
end
/-- What the goal beyondGoal means at the table g. -/
def Beyond (w : Log (scheme F T N)) (l : List Mark) (f : Forgery types) : Prop := (model F T N).Protects w true f.origin ∧
  ∃ e ∈ unpack f.sig.ct, muOf (hashOf g) w.pub.pk f.msg ++ w1Encode e.1 ∉ pickedVal F T N g w l f.origin f.msg
theorem fixed_beyond (l f) (c : Config (scheme F T N)) : fixed g (beyondGoal F T N l f c) = .pure (Beyond F T N g c.log l f) :=
  (Sign.yields_digest (ev := fixed g) (v := hashOf g) (fun _ _ => rfl) _ _ _).trans
    ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_picked ..)).trans (PMF.pure_bind ..)))
theorem decide_beyond (l f) (c : Config (scheme F T N)) : fixed g ((fun b : Prop => decide b) <$> beyondGoal F T N l f c) =
    .pure (decide (Beyond F T N g c.log l f)) := (fixed_map ..).trans ((congrArg _ (fixed_beyond ..)).trans (PMF.pure_map ..))
/-- The goal reads no hash of the record. -/
theorem beyond_congr {l l' : List Mark} (e : l.map (·.1) = l'.map (·.1)) : beyondGoal F T N l = beyondGoal F T N l' := by
  have same (w) : ReleasedOn F T N w l = ReleasedOn F T N w l' := by funext r o a z; unfold ReleasedOn; rw [e]
  funext f c
  simp only [beyondGoal, picked, same]

/-! ## The static game on the log without corruptions -/
def isStep : Event (scheme F T N) → Bool | .step .. => true | .corrupt _ => false
/-- The state with no corruption in its log. -/
def clean (c : Config (scheme F T N)) : Config (scheme F T N) := ⟨⟨c.log.pub, c.log.events.filter (isStep F T N)⟩, c.state, ()⟩
variable {F T N}
theorem step_clean {c : Config (scheme F T N)} {i run x o n} :
    .step i run x o n ∈ (clean F T N c).log.events ↔ .step i run x o n ∈ c.log.events := by
  simp only [clean, List.mem_filter, isStep, and_true]
theorem started_clean (c : Config (scheme F T N)) : (clean F T N c).log.Started = c.log.Started := by
  funext i run t; simp only [Log.Started, step_clean]
theorem allows_clean (c : Config (scheme F T N)) {i run x} :
    (model F T N).allows (clean F T N c).log i run x ↔ (model F T N).allows c.log i run x := by
  have b (l : List (Event (scheme F T N))) (t) : blocks F T N ⟨t, l.filter (isStep F T N)⟩ = blocks F T N ⟨t, l⟩ := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases e
      · exact congrArg (_ + ·) ih
      · exact ih.trans (Nat.zero_add _).symm
  let c' : Config (scheme F T N) := ⟨c.log.add (.step i run x Output.refused []), c.state, ()⟩
  have a : attempts F T N (clean F T N c').log = attempts F T N c'.log := by simp only [attempts, started_clean]
  exact and_congr (iff_of_eq (congrArg (· ≤ _) (b c'.log.events c.log.pub))) (iff_of_eq (congrArg (Set.ncard · ≤ _) a))
theorem answer_clean {c : Config (scheme F T N)} {i run x}
    (ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) :
    (model F T N).answer (.step i run x) (clean F T N c) = (fun r => (r.1, clean F T N r.2)) <$> (model F T N).answer (.step i run x) c := by
  have link {β : Type} (p : Prog Query Query.Ans β) (bad) :
      (onOracles p).serve ((scheme F T N).link bad i) c.shared = (·, c.shared) <$> p := by
    rw [onOracles, Proof.Text.serve_via, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self]
  rw [Model.answer, Model.answer, if_pos ok, if_pos ⟨fun m => Bool.noConfusion (List.mem_filter.1 m).2, (allows_clean c).2 ok.2.1,
    started_clean c ▸ ok.2.2⟩]
  refine congrArg (Prog.draw _) (funext fun b => ?_)
  show ((onOracles _).serve _ c.shared >>= _) = _ <$> ((onOracles _).serve _ c.shared >>= _)
  erw [link]
  refine Eq.trans (congrArg _ (funext fun ⟨⟨_, _⟩, _⟩ => ?_)) (Proof.Text.then_map ..).symm
  rfl
/-- The invariants of the static game. -/
def Traced (s : Config (scheme F T N) × List Mark) : Prop := Graupel.Control.Trace.Whole (oraOf g) (down (prfOf g) (clean F T N s.1), s.2)
variable {g}
theorem Traced.move {s} (h : Traced g s) (x : Move (scheme F T N)) : Sure g (answer F T N x s) fun r => Traced g r.2 := by
  obtain ⟨c, k⟩ := s
  refine sure_map.2 ?_
  cases x with
  | oracle z => exact h
  | corrupt i => refine sure_pure.2 ?_; split_ifs <;> exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · rw [Model.answer, if_neg ok]
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> exact h
    have u := sure_bind.1 (move_down (.step i run x) (clean F T N c) _ (sure_map.1 (Graupel.Control.Trace.Whole.move h (.step i run x))))
    erw [answer_clean ok] at u
    refine (sure_map.1 u).mono fun y v => ?_
    exact (congrArg (fun l => Graupel.Control.Trace.Whole (oraOf g) (_, Release.Marks.marked _ _ _ _ l ++ k))
      (entries_down (i, run, x) _ (clean F T N c))).mp v
theorem Traced.serve {α : Type} (p : Prog (Move (scheme F T N)) Move.Reply α) : ∀ s, Traced g s →
    Sure g (p.serve (answer F T N) s) fun r => Traced g r.2 := by
  induction p with
  | ret a => exact fun _ => id
  | draw _ k ih => exact fun s u b _ => ih b s u
  | ask x k ih => exact fun s u => (u.move x).bind fun r e => ih _ _ e
theorem find_clean {β : Type} {prf} (l : List (Event (scheme F T N))) {f : Event (scheme F T N) → Option β}
    {f' : Event (Graupel.scheme (Control.keyed F prf) T N) → Option β} (e : ∀ x, f' (downEvent prf x) = f x) (z : ∀ i, f (.corrupt i) = none) :
    ((l.filter (isStep F T N)).map (downEvent prf)).findSome? f' = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x
    · rw [List.filter_cons_of_pos rfl, List.map_cons, List.findSome?_cons, List.findSome?_cons, e, ih]
    · rw [List.filter_cons_of_neg Bool.false_ne_true, List.findSome?_cons, z, ih]
theorem bodies_clean {prf} (c : Config (scheme F T N)) (i rid) :
    Graupel.bodiesOf (Control.keyed F prf) T N (down prf (clean F T N c)).log i rid = bodiesOf F T N c.log i rid := by
  unfold Graupel.bodiesOf bodiesOf
  refine congrArg₂ Option.bind (find_clean _ ?_ fun _ => rfl) (funext fun run => find_clean _ ?_ fun _ => rfl)
  · rintro (⟨_, _, _, _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _) <;> rfl
  · rintro (⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _) <;> rfl
/-- The hash at a picked point of a released attempt is excused. -/
theorem excused_of {c : Config (scheme F T N)} {k h msg y} (w : Traced g (c, k)) (m : y ∈ pickedVal F T N g c.log k h msg) :
    Excused F T N c.log k h msg (take 48 (hashOf g y)) := by
  obtain ⟨⟨l, tied, -, named⟩, w⟩ := w
  have step {i run x o n} (m : Event.step i run x o n ∈ c.log.events) :
    Event.step (S := Graupel.scheme (Control.keyed F (prfOf g)) T N) i run x o n ∈ (down (prfOf g) (clean F T N c)).log.events :=
    step_down.2 (step_clean.2 m)
  obtain ⟨_, a₀, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a₀
  unfold eventPoints at b
  split at b
  swap; · cases b
  next i run o _ _ =>
  cases q : requestOf F T N c.log i run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf F T N c.log i rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  obtain ⟨rfl, rfl, ⟨z, rel⟩, least⟩ := v
  have ⟨mem, good⟩ := least.1
  obtain ⟨view, v', rfl, -, all⟩ := id rel
  obtain ⟨e, ev', u⟩ := List.exists_of_findSome?_eq_some q
  split at u
  swap; · cases u
  split_ifs at u with same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨⟨_, I⟩, aux, e⟩ := Option.map_eq_some_iff.1 u
  cases e
  replace aux := Sum.getRight?_eq_some_iff.1 aux
  obtain ⟨-, ρ, began₀, mark⟩ := all _ mem good
  have began : (down (prfOf g) (clean F T N c)).log.Started _ ρ (.sign _) := let ⟨_, _, m⟩ := began₀; ⟨_, _, step m⟩
  replace ev := step ev
  replace ev' := step ev'
  obtain ⟨⟨_, s⟩, mark', rfl⟩ := List.mem_map.1 mark
  obtain ⟨p, _, _, _, hash, ⟨_, _, _, o', _, _, began', aux', bodies, second, picks⟩, third, live⟩ := w.marks _ mark'
  obtain rfl : s = some p.1 := hash
  cases named.once _ _ _ _ began began'
  cases aux.symm.trans aux'
  obtain ⟨_, _, _, _, opened, aux', held⟩ := tied.third _ _ _ _ _ third
  obtain ⟨_, _, _, first⟩ := id opened
  cases named.once _ _ _ _ began ⟨_, _, first⟩
  cases aux.symm.trans aux'
  obtain ⟨⟨_, _, _, _, _, first'⟩, -, once⟩ := tied.second _ _ _ _ _ ev
  cases named.once _ _ _ _ ⟨_, _, ev'⟩ ⟨_, _, first'⟩
  obtain rfl := tied.alone _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, first'⟩ opened aux aux (held _ live) (held _ live)
  cases once _ _ _ second
  cases q'.symm.trans ((bodies_clean ..).symm.trans bodies)
  obtain ⟨_, at', same⟩ := point_of_pick (oraOf g) (picks _ _ ⟨rfl, rfl⟩)
  cases pt.symm.trans at'
  exact ⟨_, _, _, z, rfl, rfl, rel, _, _, p.1, least, began₀, mark', same.symm⟩
end Graupel.Adaptive.Strong.Split

import Graupel.Proof.IdealKeygen.Resharing.Relog
import Graupel.Proof.Resharing.OutMu
import Graupel.Proof.Strong.Release.Picks
import Graupel.Reshare.Strong.Statement.Front
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing: the picked points at a fixed table, and the calls that read them -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.OneMore (unpack)
open Graupel.OneMore.Up (Fine yields_mapM yields_accepts)
open Graupel.Release.Marks (pointOf)
open Graupel.Release.Marks.Up (pointVal yields_point spot)
open Graupel.Reshare.Release (Entry Released)
open Graupel.Reshare.AfterKeygen (relog reevent)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood rings
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {δ X : Type} (g : (z : Oracle) → z.Ans)
  (l : List (Entry L)) (w : Log (scheme F)) (msg : Bytes)
  (P : Seat L → Threshold.Request (types L kem.EK) → (Attempt → ByParty Opener) → Attempt → Prop)

/-! ## Values -/
def eventPoints (μ : Bytes) : Event (scheme F) → List Bytes
  | .step c run (.inr (.inl (.openers o))) (.inl (.valueShares _)) _ => (requestOf w c run).elim [] fun (r, rid) =>
      (bodiesOf w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if P c r o a then pointVal g w.pub.1.A μ (r.signers.image (·.2)) rid x o a else none
  | _ => []
def pointsVal : List Bytes := (w.events.map (eventPoints g w P (muOf (fun y => g (.H y)) w.pub.1.pk msg))).flatten
variable {g} in
theorem yields_points {ev : Code E δ → X} (u : ∀ z, Yields ev (oracle z) (g z)) : Yields ev (points w msg P) (pointsVal g w msg P) := by
  refine (Sign.yields_digest (v := fun y => g (.H y)) (fun y => u (.H y)) _ _).bind (Yields.map _ (yields_mapM (fun e => ?_) _))
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  cases requestOf w c run with
  | none => exact .pure _
  | some q =>
    obtain ⟨r, rid⟩ := q
    dsimp only [Option.elim]
    cases bodiesOf w c rid with
    | none => exact .pure _
    | some x => exact (Yields.each fun a => by split_ifs; exacts [yields_point u _ _ _ _ _ _ _, .pure _]).map _
/-- The rule of picked. -/
def Excusing (h : Threshold.Holding (types L kem.EK)) (c : Seat L) (r : Threshold.Request (types L kem.EK))
    (o : Attempt → ByParty Opener) (a : Attempt) : Prop := (model F).Line w true h r.share ∧ r.msg = msg ∧ ReleasedOn l w r o a ∧
  IsLeast {j | j ∈ r.signers ∧ (model F).Honest w r.share j} c
def pickedVal (h : Threshold.Holding (types L kem.EK)) : List Bytes := pointsVal g w msg (Excusing l w msg h)
/-- What the goal beyond means at the table g. -/
def Beyond (f : Forgery (types L kem.EK)) : Prop := (model F).Protects w true f.origin ∧ weight f.sig.h ≤ 55 ∧
  ∃ e ∈ unpack f.sig.ct, muOf (fun y => g (.H y)) w.pub.1.pk f.msg ++ w1Encode e.1 ∉ pickedVal g l w f.msg f.origin
/-- What the goal by points means at the table g. -/
def Off (a : Many L kem.EK) : Prop := let ok := Fine (fun y => g (.H y)) a.1.key a.2.1
  (model F).Protects w true a.1 ∧ ((∃ s ∈ a.2.2, ok s ∧ spot g a.1.key a.2.1 s ∉ pickedVal g l w a.2.1 a.1) ∨
    ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, ok s ∧ ok s' ∧ s ≠ s' ∧ spot g a.1.key a.2.1 s = spot g a.1.key a.2.1 s')
section
variable {g} {ev : Prog Oracles Oracles.Ans δ → X} (u : ∀ z, Yields ev (baseOracle z) (g z))
include u
theorem yields_picked (h) : Yields ev (picked l w h msg) (pickedVal g l w msg h) := fun k => by
  have := yields_points w msg (Excusing l w msg h)
    (ev := fun p : Code E (List Bytes) => ev ((p.via (primitives F.base fun _ => 0)).via baseOracle >>= k)) (g := g)
    (fun z f => (congrArg ev (by rw [Hop.via_bind, Hop.via_bind, Text.then_assoc])).trans (u z _)) pure
  rwa [bind_pure] at this
theorem yields_beyond (f) : Yields ev (beyond F l f w) (Beyond g l w f) :=
  (Sign.yields_digest (v := fun y => g (.H y)) (fun y => u (.H y)) _ _).bind ((yields_picked l w f.msg u _).bind (.pure _))
theorem yields_pointGoal (a) : Yields ev (pointGoal F l a w) (Off g l w a) := by
  have v (y) := u (.H y)
  refine (yields_mapM (w := fun s => (s, Fine (fun y => g (.H y)) a.1.key a.2.1 s, spot g a.1.key a.2.1 s))
    (fun s => (yields_accepts v _ _ s).bind ((yields_recompute v a.1.key a.2.1 s).bind
      (f := fun r => pure (s, Fine (fun y => g (.H y)) a.1.key a.2.1 s, r.1 ++ w1Encode r.2.1)) (.pure _))) _).bind
    ((yields_picked l w a.2.1 u a.1).bind ?_)
  simp only [Off, List.mem_map, exists_exists_and_eq_and]
  exact .pure _
end
section
variable (G : (z : Oracles) → z.Ans)
theorem fixed_picked (h) : fixed G (picked l w h msg) = .pure (pickedVal (fun z => G (.inl z)) l w msg h) :=
  (yields_picked (ev := fixed G) l w msg (fun _ _ => rfl) h).fixed
theorem fixed_beyond (f) : fixed G (beyond F l f w) = .pure (Beyond (fun z => G (.inl z)) l w f) :=
  (yields_beyond (ev := fixed G) l w (fun _ _ => rfl) f).fixed
theorem fixed_pointGoal (a) : fixed G (pointGoal F l a w) = .pure (Off (fun z => G (.inl z)) l w a) :=
  (yields_pointGoal (ev := fixed G) l w (fun _ _ => rfl) a).fixed
end

/-! ## Members -/
variable {w} in
theorem requestOf_eq (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') {c run r rid I o n}
    (ev : Event.step (S := scheme F) c run (.inl (.sign r)) o n ∈ w.events) (aux : r.aux = .inl (.inr (rid, I))) :
    requestOf w c run = some (r, rid) := by
  cases h : requestOf w c run with
  | none =>
    have := List.findSome?_eq_none_iff.1 h _ ev
    simp [aux] at this
  | some q =>
    obtain ⟨e, m, u⟩ := List.exists_of_findSome?_eq_some h
    split at u
    swap; · cases u
    split_ifs at u with v
    obtain ⟨rfl, rfl⟩ := v
    cases once _ _ _ _ ⟨_, _, m⟩ ⟨_, _, ev⟩
    rw [aux] at u; exact u.symm
variable {g w msg P} in
theorem mem_points (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') {i run r rid I o v b a z}
    (began : w.Started i run (.sign r)) (aux : r.aux = .inl (.inr (rid, I)))
    (second : Event.step (S := scheme F) i run (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares v)) [] ∈ w.events)
    (bodies : bodiesOf w i rid = some b) (p : P i r o a)
    (e : pointVal g w.pub.1.A (muOf (fun y => g (.H y)) w.pub.1.pk msg) (r.signers.image (·.2)) rid b o a = some z) :
    z ∈ pointsVal g w msg P := by
  obtain ⟨_, _, began⟩ := began
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
  simp only [eventPoints, requestOf_eq once began aux, bodies, Option.elim]
  exact List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos p).trans e⟩
variable {g w msg P} in
/-- A weaker rule keeps each point. -/
theorem pointsVal_mono {P'} (h : ∀ c r o a, P c r o a → P' c r o a) : pointsVal g w msg P ⊆ pointsVal g w msg P' := fun z m => by
  obtain ⟨_, a, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem ev, ?_⟩
  unfold eventPoints at b ⊢
  split at b
  swap; · cases b
  next c run o _ _ =>
  cases q : requestOf w c run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf w c rid <;> simp only [q', Option.elim] at b ⊢
  · cases b
  obtain ⟨a, n, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  exact List.mem_filterMap.2 ⟨a, n, (if_pos (h _ _ _ _ v)).trans pt⟩
variable {l w} in
theorem ReleasedOn.mono {l'} (sub : l ⊆ l') {r o a} (h : ReleasedOn l w r o a) : ReleasedOn l' w r o a := by
  have up {y z c r} (h : Released (F := F) l w y z c r) : Released l' w y z c r := h.imp_right (.imp fun _ => .imp_right fun m => sub m)
  obtain ⟨view, v', z, e, enough, all⟩ := h
  exact ⟨view, v', z, e, enough.trans (card_le_card fun c n => mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left up))),
    fun c n v => up (all c n v)⟩
variable {g l w msg} in
/-- A longer record excuses more points. -/
theorem pickedVal_mono {l'} (sub : l ⊆ l') (h) : pickedVal g l w msg h ⊆ pickedVal g l' w msg h :=
  pointsVal_mono fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1.mono sub, u.2.2.2⟩
variable {g l w} in
theorem Off.anti {l' a} (sub : l ⊆ l') (h : Off g l' w a) : Off g l w a :=
  h.imp_right (.imp_left (.imp fun _ u => ⟨u.1, u.2.1, fun m => u.2.2 (pickedVal_mono sub _ m)⟩))

/-! ## Counts -/
theorem calls_points {c : Call E → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.oracle (.wCommit rid a i o))).toNat ≤ j) :
    Law.Calls c (points w msg P) (2 + 56 * (128 * j + 32) * Out.steps F w) := by
  have one (A μ S rid x o a) : Law.Calls c (pointOf (E := E) A μ S rid x o a) (128 * j + 32) := by
    refine calls_add (Law.calls_map.2 (calls_each fun i => calls_ite (Law.calls_map.2 (calls_call _ (h ..))) (calls_pure _)))
      fun y => ?_
    cases y
    · exact calls_pure _
    · exact calls_add (n := 16 * 1) (m := 16 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
        calls_add (calls_each fun _ => Law.calls_map.2 (calls_one _)) fun _ => calls_pure _
  have all {α β : Type} {f : α → Code E β} {p : α → Bool} {k : ℕ} (h : ∀ e, Law.Calls c (f e) (k * (p e).toNat)) (l : List α) :
      Law.Calls c (l.mapM f) (k * l.countP p) := by
    induction l with
    | nil => trivial
    | cons a l ih =>
      rw [List.mapM_cons]
      refine Law.calls_mono (calls_add (h a) fun _ => Law.calls_map.2 ih) ?_
      rw [List.countP_cons, ← mul_add, add_comm]; cases p a <;> rfl
  refine calls_add (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ =>
    calls_pure _) fun μ => Law.calls_map.2 (all (fun e => ?_) _)
  split
  · next i run o _ _ =>
    refine Law.calls_mono (n := 56 * (128 * j + 32)) ?_ (mul_one _).ge
    rcases requestOf w i run with _ | ⟨r, rid⟩
    · exact calls_pure _
    show Law.Calls c ((bodiesOf w i rid).elim _ _) _
    cases bodiesOf w i rid
    · exact calls_pure _
    · exact Law.calls_map.2 (calls_each fun a => calls_ite (one ..) (calls_pure _))
  · exact calls_pure _
/-- The goal, where c marks calls of oracles and a commitment to w counts at most j. -/
theorem calls_beyond {c : Oracles → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.inl (.wCommit rid a i o))).toNat ≤ j) (f) :
    Law.Calls c (beyond F l f w) (4 + 56 * (128 * j + 32) * Out.steps F w) := by
  have m (P) := calls_via (c' := c) (k := 1) (r := baseOracle) (calls_via (c' := fun z => c (.inl z)) (k := 1) (r := primitives F.base fun _ => 0)
    (calls_points w f.msg P (c := fun | .oracle z => c (.inl z) | _ => false) h) (by
      rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _])) fun z => calls_call _ (one_mul _).ge
  exact calls_le (n := 2) (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ =>
    calls_pure _) (fun _ => calls_add (m := 0) (m _) fun _ => calls_pure _) (by omega)

/-! ## The same log under other primitives -/
variable (F' : Prims E L kem.CT)
theorem requestOf_relog : requestOf (relog F' w) = requestOf w := by
  funext c run
  refine List.findSome?_map.trans (congrArg (List.findSome? · _) (funext fun e => ?_))
  rcases e with ⟨i, r, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> rfl
theorem bodiesOf_relog : bodiesOf (relog F' w) = bodiesOf w := by
  funext c rid
  refine congrArg₂ Option.bind (List.findSome?_map.trans (congrArg (List.findSome? · _) (funext fun e => ?_)))
    (funext fun run => List.findSome?_map.trans (congrArg (List.findSome? · _) (funext fun e => ?_)))
  · rcases e with ⟨i, r, x, (_ | _ | _ | _ | _ | _ | _ | _ | _) | _, n⟩ | i <;> rfl
  · rcases e with ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | _) | _, (_ | _ | _ | _ | _ | _ | _ | _ | _) | _, n⟩ | i <;> rfl
theorem releasedOn_relog : ReleasedOn l (relog F' w) = ReleasedOn l w := by
  have : Released l (relog F' w) = Released l w := by
    funext y z c r
    simp only [Released, AfterKeygen.finished_relog, AfterKeygen.started_relog]
  funext r o a
  simp only [ReleasedOn, this, AfterKeygen.enough_relog, AfterKeygen.honest_relog]
theorem points_relog : points (relog F' w) msg P = points w msg P := by
  refine bind_congr fun μ => congrArg _ (List.mapM_map.trans (congrArg (List.mapM · _) (funext fun e => ?_)))
  rcases e with ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | _) | _, (_ | _ | _ | _ | _ | _ | _ | _ | _) | _, n⟩ | i <;>
    first | rfl | (simp only [Function.comp_apply, reevent, requestOf_relog, bodiesOf_relog]; rfl)
omit l in
/-- The points are computed with oracles alone. -/
theorem points_via {Q : Type} {R : Q → Type} {r r' : (x : Call E) → Prog Q R x.Ans} (h : ∀ z, r (.oracle z) = r' (.oracle z)) :
    (points w msg P).via r = (points w msg P).via r' := by
  have ora (z) : (oracle z : Code E _).via r = (oracle z : Code E _).via r' := (via_call ..).trans ((h z).trans (via_call ..).symm)
  have one (A μ S rid x o a) : (pointOf (E := E) A μ S rid x o a).via r = (pointOf (E := E) A μ S rid x o a).via r' := by
    simp only [pointOf, openAll, Hop.via_bind, Hop.via_map, via_each, via_ite, Hop.via_pure, ora]
    refine bind_congr fun y => ?_
    cases y <;> simp only [shake, Hop.via_bind, Hop.via_map, via_each, Hop.via_pure, ora]
  have all {α β : Type} {f : α → Code E β} (h : ∀ e, (f e).via r = (f e).via r') (l : List α) : (l.mapM f).via r = (l.mapM f).via r' := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, h, ih, Hop.via_pure]
  simp only [points, digest, shake, Hop.via_bind, Hop.via_map, Hop.via_pure, ora]
  refine bind_congr fun μ => congrArg _ (all (fun e => ?_) _)
  split
  swap; · rfl
  next c run o _ _ =>
  rcases requestOf w c run with _ | ⟨q, rid⟩
  · rfl
  show ((bodiesOf w c rid).elim _ _ : Code E _).via r = ((bodiesOf w c rid).elim _ _ : Code E _).via r'
  cases bodiesOf w c rid
  · rfl
  · simp only [Option.elim, Hop.via_map, via_each, via_ite, Hop.via_pure, one]
theorem picked_relog (h) : picked l (relog F' w) h msg = picked l w h msg := by
  unfold picked
  rw [points_relog, releasedOn_relog, AfterKeygen.line_relog, AfterKeygen.honest_relog]
  exact congrArg (Prog.via baseOracle) (points_via w msg _ fun _ => rfl)
theorem beyond_relog (f) : beyond F' l f (relog F' w) = beyond F l f w := by
  simp only [beyond, picked_relog, AfterKeygen.protects_relog]; rfl
theorem pointGoal_relog (a) : pointGoal F' l a (relog F' w) = pointGoal F l a w := by
  simp only [pointGoal, picked_relog, AfterKeygen.protects_relog]; rfl
end Graupel.Reshare.Strong

import Graupel.Proof.Strong.MirLeft
import Graupel.Turns.Keys.Strong.Proof.Tokens.MirrorLog
import Graupel.Turns.Whole.Proof.MirLast
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the picked points at a fixed table -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Booked
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Mirror (openVal yields_open yields_loop yields_then)
open Graupel.OneMore (unpack)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Yields)
open Graupel.Turns.Whole.Pass (Entry)
export Graupel.Turns.Keys.Strong.Tokens (Excuses excused pointOf picked beyond)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {δ X : Type}

def pointVal (g : (z : Graupel.Oracle) → z.Ans) (B : Mat) (μ : Bytes) (A : Finset Party) (rid : Digest) (x : Bodies)
    (u : Attempt → ByParty Opener) (a : Attempt) : Option Bytes :=
  (openVal A (fun j u => g (.wCommit rid a j u)) (x a).2 (u a)).bind fun streams =>
    let y := rankedPoints B μ (widen (drop #A) ((x a).1 - ∑ j ∈ A, (streams j).getD 0))
    (firstGood fun j => sampleInBall (g (.H (take 48 (g (.H (y j))))))).map y
theorem yields_point {g} {ev : Graupel.Code E δ → X} (h : ∀ z, Yields ev (oracle z) (g z)) (B μ A rid x u a) :
    Yields ev (pointOf B μ A rid x u a) (pointVal g B μ A rid x u a) := by
  refine (yields_open h A rid a _ _).bind ?_
  unfold pointVal
  cases openVal A (fun j o => g (.wCommit rid a j o)) (x a).2 (u a)
  · exact .pure _
  · next s =>
    let y := rankedPoints B μ (widen (drop #A) ((x a).1 - ∑ j ∈ A, (s j).getD 0))
    exact (Yields.each fun j => h (.H (y j))).bind ((Yields.each fun j =>
      (h (.H (take 48 (g (.H (y j)))))).map sampleInBall).bind (.pure _))
variable (g : (z : Oracle) → z.Ans) (l : List Entry) (w : Log (scheme F Z)) (h : Threshold.Holding types) (msg : Bytes)
def eventPoints (μ : Bytes) : Event (scheme F Z) → List Bytes
  | .step c run (.inr (.openers u)) (.valueShares _) _ => (openedAt F Z w c run).elim [] fun (S, m, rid, view, A) =>
      (bodiesOf F Z w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if m = msg ∧ IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} c ∧ ∃ v' z, z.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v') z S
        then pointVal (fun z => g (.inl z)) w.pub.A μ A rid x u a else none
  | _ => []
def pickedVal : List Bytes := (w.events.map (eventPoints g l w h msg (muOf (fun y => g (.inl (.H y))) w.pub.pk msg))).flatten
theorem fixed_picked : fixed g (picked F Z l w h msg) = .pure (pickedVal g l w h msg) := by
  let ev (p : Graupel.Code E (List Bytes)) := fixed g (p.via fun y => primitives F (fun _ => 0) (.inl y))
  have u (z) : Yields ev (oracle z) (g (.inl z)) := fun _ => rfl
  refine Eq.trans (congrArg ev (bind_pure _).symm) (((Sign.yields_digest (v := fun y => g (.inl (.H y))) (fun y => u (.H y)) _ _).bind
    (Yields.map _ (yields_loop (fun e => ?_) _ []))) pure)
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  rcases openedAt F Z w c run with _ | ⟨S, m, rid, view, A⟩
  · exact .pure _
  dsimp only [Option.elim]
  cases bodiesOf F Z w c rid with
  | none => exact .pure _
  | some x => exact (Yields.each fun a => by split_ifs; exacts [yields_point u _ _ _ _ _ _ _, .pure _]).map _
variable {g l w h msg} in
theorem mem_picked {i run u v S rid view A b a z}
    (second : Event.step (S := scheme F Z) i run (.inr (Input.openers u)) (Output.valueShares v) [] ∈ w.events)
    (opened : openedAt F Z w i run = some (S, msg, rid, view, A)) (bodies : bodiesOf F Z w i rid = some b)
    (least : IsLeast {j | j ∈ A ∧ ¬ w.Corrupt j} i) (free : ∃ v' z, z.attempt = a ∧ Excuses F Z l w h msg rid (view, A, u, v') z S)
    (e : pointVal (fun z => g (.inl z)) w.pub.A (muOf (fun y => g (.inl (.H y))) w.pub.pk msg) A rid b u a = some z) :
    z ∈ pickedVal g l w h msg := by
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
  simp only [eventPoints, opened, bodies, Option.elim]
  exact List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos ⟨trivial, least, free⟩).trans e⟩
/-- What the goal beyond means at the table g. -/
def Beyond (f : Forgery types) : Prop := let μ := muOf (fun y => g (.inl (.H y))) w.pub.pk
  (model F Z).Protects w true f.origin ∧ ¬ Barred w ((named F Z w).map fun m => (m, μ m)) ∧
    ((∃ e ∈ unpack f.sig.ct, μ f.msg ++ w1Encode e.1 ∉ pickedVal g l w f.origin f.msg) ∨
      excused F Z l w f.origin f.msg < (unpack f.sig.ct).length)
theorem fixed_beyond (f) (c : Config (scheme F Z)) : fixed g (beyond F Z l f c) = .pure (Beyond g l c.log f) := by
  have ora {δ : Type} (y) : Yields (fixed g : Prog _ _ δ → _) (call (Sum.inl (Graupel.Oracle.H y))) (g (.inl (.H y))) := fun _ => rfl
  exact (Sign.yields_digest ora _ _ _).trans ((Yields.of_fixed (fixed_picked ..) _).trans
    (yields_then (yields_loop (fun _ => (Sign.yields_digest ora _ _).map _) _ []) _ _))
end Graupel.Turns.Whole.Mirror.Booked

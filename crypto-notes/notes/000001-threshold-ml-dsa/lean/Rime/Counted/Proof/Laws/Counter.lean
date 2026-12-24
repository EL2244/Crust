import Rime.Counted.Proof.Bytes.Own
import Rime.Counted.Proof.Laws.HeldSpare
import Rime.Counted.Proof.Library.Run.Loop
import Rime.Counted.Proof.Plan
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime
open Common (Bytes Prog call sample each)
section
variable {I Q α β σ I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}
theorem Within.serveOn {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, P x → Within P' (g x s)) (p : Prog Q R β) :
    Within P p → ∀ s, Within P' (p.serve g s) := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw l k ih => exact fun h s b hb => ih b (h b hb) s
  | ask x k ih => intro h s; rw [Prog.serve]; exact .bind (fun r : R x × σ => ih r.1 (h.2 _) r.2) (u x s h.1)
theorem within_run (L : Layer I R α I' R' α') {A : I → Prog Q R α} (hA : ∀ i, Within P (A i))
    (first : ∀ i, Within (Sum.elim P' fun _ => True) (L.first i)) (host : ∀ x s, P x → Within (Sum.elim P' fun _ => True) (L.host x s))
    (last : ∀ a s, Within (Sum.elim P' fun _ => True) (L.last a s)) (i : I') : Within P' (L.run A i) := by
  refine Within.map _ (Within.serveOn (P := Sum.elim P' fun _ => True) ?_ _
    ((first i).seq fun _ => (Within.serveOn host _ (hA _) _).seq fun _ => last _ _) _)
  rintro (z | z) s h
  · exact (Within.call (P := P') h).map _
  · simp only [keeps]; split
    · trivial
    · exact (Within.sample _).map _
theorem opt_bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Within P p.run) (u : ∀ a, Within P (f a).run) :
    Within P (p >>= f).run := Within.bind (fun | none => trivial | some a => u a) h
theorem opt_pure (a : α) : Within P (pure a : OptionT (Prog Q R) α).run := trivial
theorem opt_fail : Within P (failure : OptionT (Prog Q R) α).run := trivial
theorem opt_map {p : OptionT (Prog Q R) α} (f : α → β) (h : Within P p.run) : Within P (f <$> p).run := opt_bind h fun _ => trivial
theorem opt_lift {p : Prog Q R α} (h : Within P p) : Within P (OptionT.lift p : OptionT (Prog Q R) α).run := h.seq fun _ => trivial
theorem opt_discard {p : OptionT (Prog Q R) α} (h : Within P p.run) : Within P (discard p).run := opt_map _ h
theorem opt_mapM {f : α → OptionT (Prog Q R) β} (h : ∀ a, Within P (f a).run) : ∀ l : List α, Within P (l.mapM f).run
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact opt_bind (h a) fun _ => opt_bind (opt_mapM h l) fun _ => trivial
end
variable {x : Caps} {α : Type}
def AskFits {G : Setting} {P : Type} : Ask G P → Prop | .own u | .pair _ u => Counters u | _ => True
def CellFits {G : Setting} {T : Signer G} : Ora T ⊕ Cell G → Prop | .inr (.own _ u) | .inr (.both _ _ u) => Counters u | _ => True
theorem pair_lt (h : x.ρ ∈ Rime.rows) (i j : Party x.G) : pairNumber i j < 2 ^ 16 := by
  have := (Strings.row_small h).1; have : i.val < x.ρ.n := i.2; have : j.val < x.ρ.n := j.2
  simp only [pairNumber, number]; omega
section
variable (h : x.ρ ∈ Rime.rows)
include h
theorem step_fits (g a r y l) : Within AskFits (Masked.step (ρ := x.ρ) (W := x.W) g a r y l) := by
  have H (z) : Within AskFits (Masked.H (ρ := x.ρ) (W := x.W) z) := .call trivial
  have f (z) : Within AskFits (Masked.fips (ρ := x.ρ) (W := x.W) z) := .call trivial
  have offer : Within AskFits (Masked.offer (ρ := x.ρ) (W := x.W)) := (Within.sample _).seq fun _ => H _
  have values (u s) : Within AskFits (Masked.values g a u s) :=
    (H _).seq fun _ => (Within.each fun _ => (H _).seq fun _ => (Within.call trivial).map _).seq fun _ =>
      (Within.call trivial).seq fun _ => (H _).seq fun _ => trivial
  have masks (S l) : Within AskFits (Masked.masks a S l) := by
    unfold Masked.masks
    refine Within.seq (.each fun j => .ite (Within.map _ (.call ?_)) (.pure _)) fun _ => .pure _
    exact (pair_lt h a.i j).trans (show 2 ^ 16 < 2 ^ 24 by decide)
  have share (S v X k c) : Within AskFits (Masked.share a S v X k c) :=
    (H _).seq fun _ => (Within.call trivial).seq fun _ => .ite ((H _).seq fun _ => (masks ..).seq fun _ => trivial) trivial
  have picks (c p) : Within AskFits (Masked.picks g Masked.fips c p) :=
    .each fun _ => (Within.each fun _ => (f _).map _).seq fun _ => (Within.each fun _ => (f _).map _).seq fun _ => trivial
  have digest (k m) : Within AskFits (Common.digest (Masked.fips (ρ := x.ρ) (W := x.W)) k m) := by
    unfold Common.digest; exact (f _).seq fun _ => (f _).map _
  cases y <;> rw [Masked.step]
  · exact .ite (offer.seq fun _ => trivial) trivial
  · exact .ite ((values ..).seq fun _ => .ite (offer.seq fun _ => trivial) trivial) trivial
  · split
    · exact .ite ((values ..).seq fun _ => .ite ((digest ..).seq fun _ => (H _).seq fun _ => trivial) trivial) trivial
    · trivial
  · split
    · refine .ite (Within.seq (.each fun _ => .ite (H _) (.pure _)) fun _ => .ite (Within.seq (picks ..) fun _ => .ite (Within.seq (H _) fun _ =>
        Within.seq (values ..) fun _ => Within.seq (.each fun _ => .elim (.pure _) fun _ => share ..) fun _ => .pure _) (.pure _)) (.pure _)) (.pure _)
    · trivial
end
section
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (s : Keygen.Box' T)
theorem must_fits (p : Prop) : Within CellFits (must (T := T) p).run := by unfold must; split <;> trivial
theorem got_fits (o : Option α) : Within CellFits (got (T := T) o).run := trivial
theorem read_fits (z) : Within CellFits (Keygen.read C' ld 10 s z) := by
  have i (V j y) : Within CellFits (readImage (T := T) 10 V j y) := by
    unfold readImage base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  unfold Keygen.read base Keygen.cell
  repeat' first
    | with_reducible first
      | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
      | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
      | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
    | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
theorem ask_fits (z) : Within CellFits (Keygen.ask C' ld 10 s z) := by
  have := read_fits C' ld s; unfold Keygen.ask base
  repeat' first
    | with_reducible first
      | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
      | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
      | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
    | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
set_option maxHeartbeats 1600000 in
theorem act_fits (h : ∀ i j : Party G, pairNumber i j < 2 ^ 16) (h' : ∀ g a r y l, Within AskFits (T.step g a r y l)) (z) : Within CellFits (act C' ld 10 s z).run := by
  have m := must_fits (T := T); have g := fun {α : Type} (o : Option α) => got_fits (T := T) o; have r := read_fits (T := T) C' ld; have a := ask_fits (T := T) C' ld
  have drawOf (s m V y) : Within CellFits (drawOf (T := T) 10 s m V y).run := by
    unfold Keygen.drawOf up base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have dealOf (s m y) : Within CellFits (dealOf (T := T) 10 s m y).run := by
    unfold Keygen.dealOf up base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have starOf (s b) : Within CellFits (starOf (T := T) s b).run := by
    unfold Keygen.starOf
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have kemOf (s m) : Within CellFits (kemOf (T := T) 10 s m).run := by
    unfold Keygen.kemOf up Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have coinOf (s) : Within CellFits (coinOf (T := T) 10 s).run := by
    unfold Keygen.coinOf up Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have rootOf (s b) : Within CellFits (rootOf (T := T) 10 s b).run := by
    unfold Keygen.rootOf up Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have keyOf (s b) : Within CellFits (Keygen.keyOf (T := T) 10 s b).run := by
    unfold Keygen.keyOf up base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have siOf (s V) : Within CellFits (siOf (T := T) ld 10 s V).run := by
    unfold Keygen.siOf up Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have pairOf (s b j V i) : Within CellFits (Keygen.pairOf (T := T) 10 s b j V i).run := by
    unfold Keygen.pairOf up base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have pairKeyOf (s b j) : Within CellFits (pairKeyOf (T := T) 10 s b j).run := by
    unfold Keygen.pairKeyOf up base Keygen.cell
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have ownF (s b u) (c : Counters u) : Within CellFits (ownF (T := T) 10 s b u).run := by
    have : Within CellFits (Keygen.cell (T := T) (.own b u)) := .call c
    unfold Keygen.ownF up
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have bothF (s b j u) (c : Counters u) : Within CellFits (bothF (T := T) 10 s b j u).run := by
    have : Within CellFits (Keygen.cell (T := T) (.both b j u)) := .call c
    unfold Keygen.bothF up
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have c (i j : Party G) (l) : Counters (.id (256 * pairNumber i j) l) := by have := h i j; change _ < _; omega
  have kidOf (s b) : Within CellFits (kidOf (T := T) 10 s b).run := by
    unfold Keygen.kidOf up base; exact opt_bind (g _) fun _ => opt_bind (opt_lift (.call trivial)) fun _ => ownF _ _ _ (c ..)
  have triesOf (k d) : ∀ l u, Within CellFits (triesOf (T := T) C' k d l u).run := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons y l ih =>
      intro u; unfold Keygen.triesOf up base
      repeat' first
        | with_reducible first
          | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
          | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
          | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
        | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
  have step (s i k G' b ro y l) : Within CellFits ((T.step G' b ro y l).via (serves 10 s i k)) :=
    Within.via (P := AskFits) (fun
      | .h _, _ | .f _, _ => .call trivial
      | .own u, e => (ownF _ _ _ e).map _
      | .pair _ u, e => .ite ((bothF _ _ _ _ e).map _) trivial) (h' ..)
  have ids (s b j l) : Within CellFits (Keygen.bothF (T := T) 10 s b j (.id (256 * pairNumber b j) l)).run := bothF _ _ _ _ (c ..)
  clear ownF bothF
  cases z
  case quit => exact .pure _
  all_goals simp only [act] <;> (try unfold Keygen.hash) <;> (try unfold up) <;> (try unfold base) <;> (try unfold Keygen.cell)
  all_goals
    repeat' first
      | with_reducible first
        | exact opt_pure _ | exact opt_fail | exact Within.pure _ | exact Within.sample _ | assumption | apply_assumption -exfalso -symm -intro
        | refine opt_bind ?_ fun _ => ?_ | refine opt_map _ ?_ | refine opt_discard ?_ | refine opt_lift ?_ | refine opt_mapM (fun _ => ?_) _
        | refine Within.seq ?_ fun _ => ?_ | refine Within.map _ ?_ | refine Within.each fun _ => ?_
      | ((with_reducible refine Within.call ?_); exact trivial) | split | dsimp only
theorem random_fits {β : Type} {p : Keygen.Low T β} (e : Within CellFits p) :
    Within (Sum.elim (fun c : HiddenKey G × Use => Counters c.2) fun _ => True) (p.via toRandom) :=
  Within.via (fun z c => by
    unfold toRandom; split
    · split; exacts [.call c, .call trivial]
    · split; exacts [.call c, .call trivial]
    · exact .call trivial) e
theorem side_fits {β : Type} (p : Keygen.Low T β) : Within (Sum.elim (fun c : HiddenKey G × Use => Counters c.2) fun _ => True)
    (kemSide (R := fun c : HiddenKey G × Use => c.2.Ans) p) := Within.via (P := fun _ => True) (fun _ _ => .call trivial) (.all _ fun _ => trivial)
theorem prf_fits (h : ∀ i j : Party G, pairNumber i j < 2 ^ 16) (h' : ∀ g a r y l, Within AskFits (T.step g a r y l)) (z) :
    Within (Sum.elim (fun c : HiddenKey G × Use => Counters c.2) fun _ => True) (prfAnswer C' ld z s) := by
  unfold prfAnswer; split
  · have side := @side_fits G T
    have t (d) : ∀ l u, Within (Sum.elim (fun c : HiddenKey G × Use => Counters c.2) fun _ => True) (triesBy (G := G)
        (fun r => kemSide (base (T := T) (.h (.piece d C' r)))) (fun y => (call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece y)) : PrfLow T _)) l u).run := fun l => by
      induction l with
      | nil => exact fun _ => trivial
      | cons y l ih =>
        intro u; unfold triesBy
        refine opt_bind (opt_lift (side _)) fun a => ?_
        split
        · exact .pure _
        refine opt_bind (opt_lift (.call trivial)) fun b => ?_
        split
        · exact .pure _
        split
        exacts [.pure _, ih _]
    unfold triesWith
    split
    · exact .pure _
    split
    exacts [(t ..).map _, .pure _]
  · refine random_fits ?_
    have a (y) : Within CellFits (refuse C' ld 10 s y) := .ite (.pure _) ((act_fits C' ld s h h' y).map _)
    cases z
    case pub => exact (ask_fits C' ld s _).map _
    all_goals exact a _
end
theorem held_counters (h : x.ρ ∈ Rime.rows) (D r j) : Within Counters (heldPrf x D r j ()) := by
  refine within_run (P := fun c : HiddenKey x.G × Use => Counters c.2) _ (within_run (P := fun _ => True) _ (fun _ => .all _ fun _ => trivial)
    (fun _ => side_fits _) (fun z s _ => prf_fits (T := x.T) x.U x.dl s (pair_lt h) (step_fits h) z) fun _ _ => side_fits _)
    (fun _ => (Within.sample _).map _) (fun c K e => ?_) (fun _ _ => .pure _) ()
  dsimp only [toKey]
  split
  · exact ⟨e, fun _ => trivial⟩
  · split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
end Rime.Counted.Laws

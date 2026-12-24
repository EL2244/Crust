import Graupel.Adaptive.Keygen.Witness.ManyRoundsSpec
import Graupel.Adaptive.Keygen.Witness.RoundsAll
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
import Graupel.Keygen.Links.Proof.ManyTools
/-! # Many key generations on real messages: the hosts as one host, and the moves of rounds 0 to 22 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map)
open Moulin.Engine (Crs)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve may_each)
open Rounds (Nonces Tag Front unread)
open Rounds.Control (Ground Pot pot)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {n Q : ℕ} {α : Type}

/-! ## Single states -/
theorem fallen_fresh (L : List Party) : fallen T N F (fresh T J F L).2.2.2.1 = L.toFinset := by
  ext j; simp [fallen, fresh, Log.Corrupt]
theorem others_stay {σ : Type} {l : List (Nonces N × σ)} {s} (new : l.lookup s = none) (f : Nonces N × σ → Nonces N × σ) :
    (l.map fun y => if y.1 = s then f y else y) = l :=
  (List.map_congr_left fun y m => if_neg fun e => by simpa [e] using List.lookup_eq_none_iff.1 new y m).trans (List.map_id _)
theorem reaches : Reaches := fun T N J loads E F Q a L l i q => by
  refine ⟨_, _, congrArg pure (if_pos ⟨q, nofun⟩), List.length_map .., (List.map_map ..).trans rfl, fun u m => ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 m
  exact (One.fallen_corrupt ..).ge (mem_insert_self ..)
theorem begins : Begins := fun T N J loads E F Q a L l s j x new good => by
  split_ifs with q
  · refine ⟨seated L j x (fresh T J F L), ?_, ?_⟩
    · simp only [halls, placed, new, q, and_self, if_true, List.map_append, others_stay new fun y => (s, _)]
      simp
    · rw [seated, if_pos ⟨good, rfl⟩]
      exact ⟨by simp, by simp, fallen_fresh L⟩
  · simp only [halls, placed, q, and_false, if_false, others_stay new fun y => (s, _)]

/-! ## Hosts -/
variable (T F Q) in
def base (x : Among T J F ⊕ Rounds.Below J) (u : Halls (N := N) (Stage T J F) × Pot J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (below T J (fun _ => True) F Q x u.1).serve pot u.2
variable (T F Q) in
def top (n : ℕ) (s : Crs (Base N)) (x : Move T J F) (u : Desk J × Halls (N := N) (Stage T J F) × Pot J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ownMoves T J F n s x u.1).serve (base T F Q) u.2
theorem flat (s) (p : Player T J F α) (a v z) : ((p.serve (ownMoves T J F n s) a).serve (below T J (fun _ => True) F Q) v).serve pot z =
    (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (top T F Q n s) (a, v, z) :=
  (serve_serve_pair ..).trans ((congrArg _ (serve_serve_pair ..)).trans (Functor.map_map ..))

/-! ## The moves of rounds 0 to 22 are the same code in both games -/
def Early : Rounds.Move T J F → Prop | .late _ | .pass .. => False | _ => True
section
variable {X X' : Type} {R : X → Type} {R' : X' → Type} {P : Rounds.Parts T J F R} {P' : Rounds.Parts T J F R'} {g : (x : X) → Prog X' R' (R x)}
  (toss : ∀ x, P'.toss x = (P.toss x).via g) (tag : ∀ x, P'.tag x = (P.tag x).via g) (begin : ∀ j i w, P'.begin j i w = (P.begin j i w).via g)
  (goes : ∀ j i r x a w, P'.goes j i r x a w = (P.goes j i r x a w).via g)
theorem via_elim {β : Type} (o : Option β) (p : Prog X R α) (f : β → Prog X R α) : (o.elim p f).via g = o.elim (p.via g) fun b => (f b).via g := by
  cases o <;> rfl
theorem via_pure (a : α) : (pure a : Prog X R α).via g = pure a := rfl
include tag in
theorem via_tested (C l i e d x t) : Rounds.tested P'.tag C l i e d x t = (Rounds.tested P.tag C l i e d x t).via g := by
  simp only [Rounds.tested, Common.via_map, Common.via_each, apply_ite (Prog.via g), tag, via_pure]
include toss tag in
theorem via_emit (u j i l ns d) : Rounds.emit P' u j i l ns d = fun y => (Rounds.emit P u j i l ns d y).via g := funext fun y => by
  simp only [Rounds.emit, Rounds.tags, Common.via_map, Common.via_bind, Common.via_each, apply_ite (Prog.via g), via_elim, via_pure, toss, tag]
include toss tag begin goes in
theorem via_moves {x} (e : Early x) (C u) : Rounds.moves n P' C x u = (Rounds.moves n P C x u).via g := by
  cases x <;> first | exact e.elim | simp only [Rounds.moves, via_emit toss tag, via_tested tag, Common.via_map, Common.via_bind,
    apply_ite (Prog.via g), via_elim, via_pure, toss, tag, begin, goes]
end
variable (T J F) in
def bare (s : Crs (Base N)) : Rounds.Parts T J F (Rounds.Below.Ans J) :=
  ⟨fun x => pure (unread T J F x), fun x => call (Sum.inr x), fun z => call (Sum.inl (Sum.inr z)),
    fun j i w => sample (Net.begin N s j i w), fun j i r x a w => sample (Net.goes N j i r x a w), fun _ _ _ => pure ()⟩
theorem serve_up {X σ : Type} {R : X → Type} {h : (x : X ⊕ Rounds.Below J) → σ × Pot J → Prog _ (Ground J) (Two R (Rounds.Below.Ans J) x × σ × Pot J)}
    (e : ∀ z v t, h (.inr z) (v, t) = (fun r => (r.1, v, r.2)) <$> pot z t) (p : Prog (Rounds.Below J) (Rounds.Below.Ans J) α) (v t) :
    (p.via fun z => call (R := Two R (Rounds.Below.Ans J)) (.inr z)).serve h (v, t) = (fun r => (r.1, v, r.2)) <$> p.serve pot t := by
  induction p using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs _ q k ih => simp only [Common.via_bind, Common.via_sample, serve_seq, serve_sample, ih, _root_.map_bind, bind_map_left]
  | hc x k ih => simp only [Common.via_bind, Common.via_call, serve_seq, serve_call, e, ih, _root_.map_bind, bind_map_left]
theorem base_up (z v t) : base T F Q (.inr z) (v, t) = (fun r => (r.1, v, r.2)) <$> pot (J := J) z t := by
  simp only [base, below, serve_map, serve_call, Functor.map_map]
theorem base_up' (z v t) : Rounds.Control.base T F (.inr z) (v, t) = (fun r => (r.1, v, r.2)) <$> pot (J := J) z t := by
  simp only [Rounds.Control.base, Rounds.below, serve_map, serve_call, Functor.map_map]
variable {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z} {s : Crs (Base N)}
theorem may_split {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {P} (h : May g (p >>= f) P) :
    May g p fun a => May g (f a) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
/-- A path of early moves in the game of Rounds is a path here, and it leaves the later rounds as they are. -/
theorem may_early {a : Nonces N} {p : Rounds.Control.Player T J F α} (e : Keygen.Links.Many.Asks Early p) {u : Desk J} {v H z P}
    (h : May g (p.serve (Rounds.Control.top T F n s) ((u.front, u.fallen), v, z)) P) :
    May g ((p.via (lifted T J F a)).serve (top T F Q n s) (u, H, z)) fun r => r.2.2.1 = H ∧ r.2.1 = { u with front := r.2.1.front } ∧
      P (r.1, (r.2.1.front, u.fallen), v, r.2.2.2) := by
  induction p generalizing u z with
  | ret b => exact ⟨rfl, rfl, h⟩
  | draw q k ih => exact h.imp fun b m => ⟨m.1, ih b (e b) m.2⟩
  | ask x k ih =>
    let core := (Rounds.moves n (bare T J F s) u.fallen x u.front).serve pot z
    have left : Rounds.Control.top T F n s x ((u.front, u.fallen), v, z) = (fun r => (r.1.1, (r.1.2, u.fallen), v, r.2)) <$> core := by
      rw [Rounds.Control.top, Rounds.tracked, serve_map, via_moves (P := bare T J F s) (P' := Rounds.own T J F s)
        (g := fun z => call (R := Two (Wire.Call.Ans J.late T N F) (Rounds.Below.Ans J)) (.inr z))
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) e.1, serve_up base_up', Functor.map_map, Functor.map_map]
      cases x <;> first | rfl | exact e.1.elim
    have right : (lifted T J F a x).serve (top T F Q n s) (u, H, z) = (fun r => (r.1.1, { u with front := r.1.2 }, H, r.2)) <$> core := by
      have one : lifted T J F a x = (·.getD (instead T J F x)) <$> move T J F (.early x) := by cases x <;> first | rfl | exact e.1.elim
      have two : ownMoves T J F n s (.early x) u = (fun r => (some r.1, { u with front := r.2 })) <$>
          Rounds.moves n (own T J F s) u.fallen x u.front := by cases x <;> first | rfl | exact e.1.elim
      rw [one, serve_map, move, serve_call, top, two, serve_map, via_moves (P := bare T J F s) (P' := own T J F s)
        (g := fun z => call (R := Two (Among.Ans T J F) (Rounds.Below.Ans J)) (.inr z))
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) e.1, serve_up base_up, Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
    replace h : May g (Rounds.Control.top T F n s x ((u.front, u.fallen), v, z) >>= fun r => (k r.1).serve (Rounds.Control.top T F n s) r.2) P := h
    rw [left, bind_map_left] at h
    refine may_serve ?_
    rw [right]
    exact may_bind (may_mono (may_split h) fun r next => ih r.1.1 (e.2 _) (u := { u with front := r.1.2 }) next)
end Graupel.Adaptive.Keygen.ManyRounds.Control

import Moulin.Proof.Majority.Roster.LinesPartOthers
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Whole.Flat.SureHost
open Common Common.Hop MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Listed
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task Act Move)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Whole.StrongWin.Flat (law_beside)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Real.Firm (adds)
open MoulinUnaided.Whole.Parts (rules)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine.Maj.Dig.Lines (val_sim val_up)
variable {G : Setup} {α β : Type} (k : Places) (g : Table G) (nb : ℕ) (last : α → State G → Book → X Bool) (x : Fin 128)

abbrev none' (α : Type) : α → State G → X Bool := fun _ _ => pure false
abbrev hostAt (q : Ask G) (s : (line nb last x).σ) := fixed g (raise ((line nb last x).host q s))
abbrev beneath := Hyb.both (hostAt g nb last x) (V := Nothing) fun e : Empty => e.elim
theorem host_ora (z : Ora) (s) : (line nb last x).host (up (.ora z) trivial) s =
    (·, s) <$> .ask (.inr (.inl z)) fun o => .ret (some ((o, none), []), []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> Moulin.Engine.After.beside _
    ((ofCoins (Engine.Shared.answer (rules G nb) _ _ (.base _) _)).serve _ _)) _) _ = _
  rw [Parts.Shapes.answer_base]
  simp only [Moulin.Engine.answer]
  erw [if_pos ⟨_, rfl⟩]; rfl
theorem val_read (z) (v : St G × Book) (F) :
    Hop.val (hostAt g nb last x) F (ask k nb (none' α) z) (fullAt nb last x v) = F (g z) (fullAt nb last x v) := by
  rcases z with z | p | b
  · refine (val_ask ..).trans ?_
    erw [hostAt, host_ora]
    exact (avg_pure ..).trans (val_ret ..)
  all_goals exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
theorem val_side (p : Prog (Empty ⊕ (Lines.flat k nb (none' α) false).Z) (Common.Two Nothing (Lines.flat k nb (none' (G := G) α) false).V) β)
    (F) (v : St G × Book) (e) :
    Hop.val (beneath g nb last x) F (p.via fun | .inl e => e.elim | .inr z => (ask k nb (none' α) z).via fun q => call (Sum.inl q))
      (fullAt nb last x v, e) = avg (fixed g (raise p)) fun r => F r (fullAt nb last x v, e) := by
  induction p with
  | ret b => exact (val_ret ..).trans (avg_pure b fun r => F r (fullAt nb last x v, e)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind' ..).symm)
  | ask y k ih =>
    rcases y with e | z; · exact e.elim
    exact (Hyb.val_bind ..).trans ((val_up ..).trans ((val_read ..).trans (ih _)))
def sides' (q : Bool × Ask G) (t : (Bool → St G) × Book) : PMF (Reply q.2 × (Bool → St G) × Book) :=
  (sides k g nb q t.1).map fun r => (r.1, r.2, if q.1 then noted q.2 (t.1 true) t.2 else t.2)
variable {x} (ok : G.Ok)
include ok in
theorem val_sides {S : (y : Bool × Ask G) → (Lines.flat k nb (none' α) false).σ →
      Prog (Ask G ⊕ Empty) (Common.Two (Reply (F := CrsLayer.upper (ProtocolLayer.face G))) Nothing)
        (Reply y.2 × (Lines.flat k nb (none' α) false).σ)}
    (own : ∀ q t, S (true, q) t = (·, t) <$> call (Sum.inl q))
    (rest : ∀ q t, S (false, q) t = ((Lines.flat k nb (none' α) false).host q t).via fun
      | .inl e => e.elim | .inr z => (ask k nb (none' α) z).via fun q => call (Sum.inl q))
    (p : Both G β) (h : Only (fun q => q.1 = true → Fine x q.2) p) {F F'}
    (fin : ∀ r t e, F' r t ≤ F (r, Spot.full k nb (none' α) false (t.1 false)) (fullAt nb last x (t.1 true, t.2), e)) (t e) :
    Hop.val (sides' k g nb) F' p t ≤ Hop.val (beneath g nb last x) F (p.serve S (Spot.full k nb (none' α) false (t.1 false)))
      (fullAt nb last x (t.1 true, t.2), e) := by
  induction p generalizing t with
  | ret a => rw [val_ret]; exact (fin a t e).trans (Eq.ge (val_ret ..))
  | draw q k ih => rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b (h b) t).trans (val_draw ..).ge
  | ask y k ih =>
    rw [val_ask, sides', avg_map', sides, avg_map']
    refine le_trans ?_ (Hyb.val_bind' ..).ge
    rcases y with ⟨_ | _, q⟩
    · rw [rest, val_side, Spot.host_flat, avg_map']
      exact Hyb.avg_mono _ fun r => ih r.1 (h.2 _) (update t.1 false r.2, t.2)
    · rw [own, Hyb.val_map]
      refine le_trans ?_ (val_ask ..).ge
      rw [beneath, Hyb.both, avg_map', hostAt, host_line, avg_map', stepAt_eq _ g nb ok (h.1 rfl)]
      exact Hyb.avg_mono _ fun r => (ih r.1 (h.2 _) (update t.1 true r.2, noted q (t.1 true) t.2)).trans (Eq.ge (val_ret ..))
variable (x) (idle : Party G × Moulin.Engine.Task (eng G))
def lined : Ask G → Marks G × (Bool → St G) → Book → Book
  | .move (.base (.inl (.up ⟨.turn c y, h⟩))), w, l => if (w.1.waves.getD c (false, 0)).1 then
      adds (.up ⟨.turn (rank (w.1.waves.map (·.1)) c) y, h⟩) (seven (w.2 true).2.2) l else l
  | _, _, l => l
def both' (y : Ask G) (w : (Marks G × (Bool → St G)) × Book) : PMF (Reply y × (Marks G × (Bool → St G)) × Book) :=
  (both k x g nb idle y w.1).map fun r => (r.1, r.2, lined y w.1 w.2)
def Still (q : Bool × Ask G) : Prop := ∀ z l, noted q.2 z l = l
theorem law_still {p : Both G β} (h : Only Still p) (t l) :
    lawWith (sides' k g nb) p (t, l) = (lawWith (sides k g nb) p t).map fun r => (r.1, r.2, l) :=
  law_beside (fun q s e => by rw [sides', e, ite_self]) h t
theorem still_send {s : Bool} {y : Ask G} (h : ∀ z l, noted y z l = l) : Only Still (send s y) := ⟨h, fun _ => trivial⟩
theorem still_view (s : Bool) : Only Still (view (G := G) s) := (still_send fun _ _ => rfl).map _
theorem law_lined (y : Ask G) (m : Marks G) (t l) : lawWith (sides' k g nb) (route k idle x y m) (t, l) =
    (lawWith (sides k g nb) (route k idle x y m) t).map fun r => (r.1, r.2, lined y (m, t) l) := by
  have after' (m : Marks G) (s r relay y) (h : ∀ z l, noted y z l = l) : Only Still (after m s r relay y) :=
    (still_send h).bind fun _ => (still_view s).bind fun _ => trivial
  rcases y with ((((⟨y, h⟩ | _ | _) | _) | ⟨j, u⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y
    case turn c y =>
      simp only [route, after, law_bind, send, law_call, sides', PMF.bind_map, PMF.map_bind, comp_def]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have := law_still k g nb ((still_view (m.waves.getD c (false, 0)).1).bind (k := fun v => pure (r.1, m.logged (m.waves.getD c (false, 0)).1
        (m.waves.getD c (false, 0)).2 false v.2.2)) fun _ => trivial) r.2
      simp only [law_bind, PMF.map_bind] at this
      exact this _
    case net => rw [route_net]; split_ifs; exacts [law_still k g nb (by exact trivial) .., law_still k g nb ((after' _ _ _ _ _ fun _ _ => rfl).map _) ..]
    case look => exact law_still k g nb ((still_view _).bind fun _ => (still_view _).bind fun _ => by exact trivial) ..
    case relay => exact law_still k g nb (after' _ _ _ _ _ fun _ _ => rfl) ..
    all_goals first | exact h.elim | exact law_still k g nb ((still_send fun _ _ => rfl).map _) ..
  case move.start =>
    refine law_still k g nb ?_ ..
    simp only [route]
    split_ifs
    · refine (still_send fun _ _ => rfl).bind fun o => ?_
      split_ifs
      exacts [(still_send fun _ _ => rfl).map _, trivial]
    · trivial
  case move.pass =>
    refine law_still k g nb ?_ ..
    simp only [route]
    cases m.runs[c]? with
    | none => trivial
    | some y => simp only [Option.elim]; split_ifs; exacts [trivial, (still_send fun _ _ => rfl).map _]
  case move.look => exact law_still k g nb ((still_send fun _ _ => rfl).bind fun _ => (still_send fun _ _ => rfl).bind fun _ => by exact trivial) ..
  all_goals exact law_still k g nb ((still_send fun _ _ => rfl).map _) ..
theorem two_flat (B) : fixed g ((flat k nb last true).play B) true = Hop.val (step' k g nb true) (win g last) (B ()) (.init, []) := by
  refine (fixed_run g (fun y s => raise ((flat k nb last true).host y s)) (fun a s => raise ((flat k nb last true).last a s)) (B ())
    (full k nb last true (.init, []))).trans ?_
  refine (congrArg (avg · _) (lawWith_embed (h := fun y s => fixed g (raise ((flat k nb last true).host y s))) (full k nb last true)
    (host_flat k g nb last true) ..)).trans ((avg_map' ..).trans ?_)
  exact congrArg _ (funext fun r => last_flat ..)
include ok in
theorem two_line (hi : Idle x idle) (name B) : Hop.val (both' k g nb x idle) (fun a w => win g last (name (rank w.1.1.recs) a) (w.1.2 true, w.2)) (B ())
    ((⟨[], [], [], [], [], 0⟩, fun _ => .init), []) ≤ fixed g ((line nb last x).play ((apart k nb idle x name).run B)) true := by
  refine le_trans ?_ (fixed_run g (fun y s => raise ((line nb last x).host y s)) (fun a s => raise ((line nb last x).last a s))
    ((apart k nb idle x name).run B ()) (fullAt nb last x (.init, []))).ge
  refine le_trans ?_ (Hyb.val_aside ..).ge
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine le_trans ?_ (Eq.ge (val_ret ..))
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine val_sim (fun s (t : (line nb last x).σ × Tab Nothing) (u : (Marks G × (Bool → St G)) × Book) =>
      s = (u.1.1, Spot.full k nb (none' α) false (u.1.2 false)) ∧ t.1 = fullAt nb last x (u.1.2 true, u.2))
    (fun y s t u F F' ⟨e, e'⟩ le => ?_) (B ()) (fun a s t u ⟨e, e'⟩ => ?_) (_, _)
    (fullAt nb last x (.init, []), fun _ => none) ((⟨[], [], [], [], [], 0⟩, fun _ => .init), []) ⟨rfl, rfl⟩
  · obtain ⟨t, T⟩ := t
    subst e e'
    rw [both', avg_map', both, avg_map']
    refine le_trans ?_ (Hyb.val_map ..).ge
    refine le_of_eq_of_le ?_ (val_sides k g nb last ok (fun _ _ => rfl)
      (fun _ _ => congrArg (Prog.via · _) (funext fun | .inl e => e.elim | .inr _ => rfl)) _ (only_route k hi y u.1.1)
      (F' := fun r t => F' (r.1, (r.2, t.1), t.2)) (fun r t e => le _ _ _ _ ⟨rfl, rfl⟩) (u.1.2, u.2) T)
    exact Eq.symm ((congrArg (avg · _) (law_lined k g nb x idle y u.1.1 u.1.2 u.2)).trans (avg_map' ..))
  · subst e
    refine le_trans ?_ (Eq.ge (val_ret ..))
    rw [e', last_line]
end MoulinUnaided.Whole.Marking.Spot.Listed

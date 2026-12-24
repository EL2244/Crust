import MoulinUnaided.Proof.Whole.Flat.KeyBySimBase
import MoulinUnaided.Proof.Whole.Flat.KeyBySimGate
import MoulinUnaided.Proof.Whole.Flat.Two
import MoulinUnaided.Whole.ConsistentLines
open Common Common.Hop MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads)
open MoulinUnaided.Whole.CrsLayer (Watched watch shut)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern)
open MoulinUnaided.Whole.Lines.KeyPairs (Takes spare)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine.Maj.Dig.Lines (val_sim val_up)
variable {G : Setup} {β : Type} (l : Places) (g : Table G) (nb : ℕ) (last : Unit → State G → X Bool) (x z : Fin 128)

def seen (s : St G) := (shown s.2.1).map fun y => (y.1, y.2.1.back, y.2.2)
def noted : (y : Ask G) → Reply y → St G → St G → Watched (eng G) → Watched (eng G)
  | .move (.reply c ..), o, _, s', τ => τ.heard o.2 (seen s')[c]?
  | .move (.pass c _), o, s, _, τ => if o.1.isSome then τ.passed z (seen s)[c]? else τ
  | _, _, _, _, τ => τ
def seeing (y : Ask G) (u : St G × Watched (eng G)) : PMF (Reply y × St G × Watched (eng G)) :=
  (stepAt g nb x y u.1).map fun r => (r.1, r.2, noted z y r.1 u.1 r.2 u.2)
variable (ok : G.Ok)
include l ok
theorem stepAt_look (s : St G) : stepAt g nb x (.move .look) s = .pure ((seen s, []), s) :=
  (stepAt_eq l g nb ok (by rintro _ _ ⟨⟩) s).trans (step_look ..)
theorem two_watch (A) : Hop.val (seeing g nb x z) (fun a u => win g (spare last) (a, u.2.2.2) u.1) (A ()) (.init, [], 0, []) ≤
    fixed g ((line nb (spare last) x).play ((watch (ProtocolLayer.face G) z).run A)) true := by
  refine le_trans ?_ (fixed_run g (fun y s => raise ((line nb (spare last) x).host y s)) (fun a s => raise ((line nb (spare last) x).last a s))
    ((watch (ProtocolLayer.face G) z).run A ()) (fullAt nb (spare last) x .init)).ge
  refine le_trans ?_ (Hyb.val_aside ..).ge
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine le_trans ?_ (Eq.ge (val_ret ..))
  refine le_trans ?_ (Hyb.val_bind ..).ge
  have one (q : Ask G) (s : St G) (T) (F) : Hop.val (beneath g nb (spare last) x) F (call (Sum.inl q)) (fullAt nb (spare last) x s, T) =
      avg (stepAt g nb x q s) fun r => F r.1 (fullAt nb (spare last) x r.2, T) := by
    refine (val_ask ..).trans ?_
    rw [beneath, Hyb.both, avg_map', hostAt, host_line, avg_map']
    exact congrArg _ (funext fun r => val_ret ..)
  refine val_sim (fun s (t : (line nb (spare last) x).σ × Tab Nothing) (u : St G × Watched (eng G)) =>
      s = u.2 ∧ t.1 = fullAt nb (spare last) x u.1)
    (fun y s t u F F' ⟨e, e'⟩ le => ?_) (A ()) (fun a s t u ⟨e, e'⟩ => ?_) _
    (fullAt nb (spare last) x .init, fun _ => none) (.init, [], 0, []) ⟨rfl, rfl⟩
  · obtain ⟨t, T⟩ := t
    subst e e'
    rw [seeing, avg_map']
    rcases y with (_ | _ | _ | _ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | _
    case move.pass =>
      refine le_trans ?_ ((Hyb.val_bind ..).trans (one ..)).ge
      rw [stepAt_look l g nb x ok, avg_pure]
      refine le_trans ?_ ((Hyb.val_bind ..).trans (one ..)).ge
      exact Hyb.avg_mono _ fun r => (le _ _ (_, T) (r.2, _) ⟨rfl, rfl⟩).trans (Eq.ge (val_ret ..))
    case move.reply =>
      refine le_trans ?_ ((Hyb.val_bind ..).trans (one ..)).ge
      refine Hyb.avg_mono _ fun r => le_trans ?_ ((Hyb.val_bind ..).trans (one ..)).ge
      rw [stepAt_look l g nb x ok, avg_pure]
      exact (le _ _ (_, T) (r.2, _) ⟨rfl, rfl⟩).trans (Eq.ge (val_ret ..))
    all_goals
      refine le_trans ?_ ((Hyb.val_map ..).trans (one ..)).ge
      exact Hyb.avg_mono _ fun r => le _ _ (_, T) (r.2, _) ⟨rfl, rfl⟩
  · subst e
    refine le_trans ?_ (Eq.ge (val_ret ..))
    rw [e', last_line]
theorem seeing_read (c) (u) (F) : Hop.val (seeing g nb x z) F (ask l nb last c) u = F (g c) u := by
  rcases c with c | p | b <;> refine (val_ask ..).trans ?_ <;> rw [seeing, avg_map', stepAt_eq l g nb ok (by rintro _ _ ⟨⟩)]
  · rw [show step l g nb false (up (.ora c) trivial) u.1 = .pure ((some ((g.ora c, none), []), []), u.1) from
      (step_up ..).trans (PMF.pure_map ..), avg_pure]
    exact val_ret ..
  · rw [show step l g nb false (.oracle p) u.1 = .pure (g (.inr (.inl p)), u.1) from
      (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..), avg_pure]
    exact val_ret ..
  · rw [show step l g nb false (.move (.base (.inr b))) u.1 = .pure ((some (g (.inr (.inr b))), []), u.1) from
      (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..), avg_pure]
    exact val_ret ..
omit l ok in
abbrev under := Hyb.both (seeing g nb x z) (V := Nothing) fun e : Empty => e.elim
theorem seeing_side (p : Prog (Empty ⊕ (flat l nb last false).Z) (Common.Two Nothing (flat l nb last false).V) β) (F) (u e) :
    Hop.val (under g nb x z) F (p.via fun | .inl e => e.elim | .inr z => (ask l nb last z).via fun q => call (Sum.inl q))
      (u, e) = avg (fixed g (raise p)) fun r => F r (u, e) := by
  induction p with
  | ret b => exact (val_ret ..).trans (avg_pure b fun r => F r (u, e)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind' ..).symm)
  | ask y k ih =>
    rcases y with e | c; · exact e.elim
    exact (Hyb.val_bind ..).trans ((val_up ..).trans ((seeing_read l g nb last x z ok ..).trans (ih _)))
omit ok in
def watched (q : Bool × Ask G) (v : (Bool → St G) × Watched (eng G)) : PMF (Reply q.2 × (Bool → St G) × Watched (eng G)) :=
  (step l g nb false q.2 (v.1 q.1)).map fun r => (r.1, update v.1 q.1 r.2, if q.1 then noted z q.2 r.1 (v.1 q.1) r.2 v.2 else v.2)
theorem seeing_sides {S : (y : Bool × Ask G) → (flat l nb last false).σ →
      Prog (Ask G ⊕ Empty) (Common.Two (Reply (F := CrsLayer.upper (ProtocolLayer.face G))) Nothing) (Reply y.2 × (flat l nb last false).σ)}
    (own : ∀ q t, S (true, q) t = (·, t) <$> call (Sum.inl q))
    (rest : ∀ q t, S (false, q) t = ((flat l nb last false).host q t).via fun
      | .inl e => e.elim | .inr z => (ask l nb last z).via fun q => call (Sum.inl q))
    (p : Both G β) (h : Only (fun q => q.1 = true → Fine x q.2) p) {F F'}
    (fin : ∀ r v e, F' r v ≤ F (r, full l nb last false (v.1 false)) ((v.1 true, v.2), e)) (v e) :
    Hop.val (watched l g nb z) F' p v ≤ Hop.val (under g nb x z) F (p.serve S (full l nb last false (v.1 false))) ((v.1 true, v.2), e) := by
  induction p generalizing v with
  | ret a => rw [val_ret]; exact (fin a v e).trans (Eq.ge (val_ret ..))
  | draw q k ih => rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b (h b) v).trans (val_draw ..).ge
  | ask y k ih =>
    rw [val_ask, watched, avg_map']
    refine le_trans ?_ (Hyb.val_bind' ..).ge
    rcases y with ⟨_ | _, q⟩
    · rw [rest, seeing_side l g nb last x z ok, host_flat, avg_map']
      exact Hyb.avg_mono _ fun r => ih r.1 (h.2 _) (update v.1 false r.2, v.2)
    · rw [own, Hyb.val_map]
      refine le_trans ?_ (val_ask ..).ge
      rw [under, Hyb.both, avg_map', seeing, avg_map', stepAt_eq l g nb ok (h.1 rfl)]
      exact Hyb.avg_mono _ fun r => (ih r.1 (h.2 _) (update v.1 true r.2, _)).trans (Eq.ge (val_ret ..))
omit ok
variable (idle : Party G × Moulin.Engine.Task (eng G))
def paired (y : Ask G) (w : Marks G × (Bool → St G) × Watched (eng G)) : PMF (Reply y × Marks G × (Bool → St G) × Watched (eng G)) :=
  (lawWith (watched l g nb z) (KeyPairs.route l idle x z y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
theorem route_rest {y : Ask G} (h : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) :
    KeyPairs.route l idle x z y m = Lines.route l idle x y m := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | _
  case move.start => exact absurd rfl (h j t)
  all_goals rfl
variable {idle x}
theorem only_paired (hi : Lines.Idle x idle) (y : Ask G) (m : Marks G) :
    Only (fun q => q.1 = true → Fine x q.2) (KeyPairs.route l idle x z y m) := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | _
  case move.start =>
    simp only [KeyPairs.route]
    split_ifs
    · refine (only_send ?_).bind fun o => ?_
      · obtain ⟨ρ | _ | _⟩ := t
        · by_cases e : spot G ρ = x
          · exact .inl fun _ _ q => by cases q; exact e
          · exact .inr (decide_eq_false fun c => e c.1)
        all_goals exact .inl (by rintro _ _ ⟨⟩)
      · split_ifs
        · refine (only_send (.inl fun _ _ q => ?_)).map _
          obtain ⟨-, ρ, e, e', -⟩ := hi
          injection q with q; injection q with _ q
          rw [q] at e; cases e; exact e'
        · trivial
    · trivial
  all_goals (rw [route_rest l x z idle]; exacts [only_route l hi _ m, nofun])
theorem two_line (ok : G.Ok) (hi : Lines.Idle x idle) (B) :
    Hop.val (paired l g nb x z idle) (fun a w => win g (spare last) (a, w.2.2.2.2) (w.2.1 true)) (B ())
      (⟨[], [], [], [], [], 0⟩, fun _ => .init, [], 0, []) ≤ fixed g ((line nb (spare last) x).play
        ((watch (ProtocolLayer.face G) z).run ((KeyPairs.apart l nb last idle x z).run B))) true := by
  refine le_trans ?_ (two_watch l g nb last x z ok _)
  refine le_trans ?_ (Hyb.val_aside ..).ge
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine le_trans ?_ (Eq.ge (val_ret ..))
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine val_sim (fun s (t : (St G × Watched (eng G)) × Tab Nothing) (u : Marks G × (Bool → St G) × Watched (eng G)) =>
      s = (u.1, full l nb last false (u.2.1 false)) ∧ t.1 = (u.2.1 true, u.2.2))
    (fun y s t u F F' ⟨e, e'⟩ le => ?_) (B ()) (fun a s t u ⟨e, e'⟩ => ?_) (_, _)
    ((.init, [], 0, []), fun _ => none) (⟨[], [], [], [], [], 0⟩, fun _ => .init, [], 0, []) ⟨rfl, rfl⟩
  · obtain ⟨t, T⟩ := t
    subst e e'
    rw [paired, avg_map']
    refine le_trans ?_ (Hyb.val_map ..).ge
    exact seeing_sides l g nb last x z ok (fun _ _ => rfl) (fun _ _ => rfl) _ (only_paired l z hi y u.1)
      (F' := fun r t => F' (r.1, r.2, t)) (fun r t e => le _ _ _ _ ⟨rfl, rfl⟩) u.2 T
  · subst e
    refine le_trans ?_ (Eq.ge (val_ret ..))
    rw [e']
end MoulinUnaided.Whole.Marking.Spot.Pairs

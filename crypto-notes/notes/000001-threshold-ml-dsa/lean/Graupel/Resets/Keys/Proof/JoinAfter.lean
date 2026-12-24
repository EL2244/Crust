import Graupel.Adaptive.Keys.Proof.JoinTop
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.JoinAll
/-! # Under copies, after influenced keys: the join before the change and from the change on -/
noncomputable section
namespace Graupel.Resets.After.Join
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law forgesV forgesV_mono run_forges seen fixed_raise Plain)
open Graupel.Falls.Wide.Scene (Low)
open Graupel.Resets.Wide (Setting Memory Dealt Scene Store Top table imitating ownT own_eq cell seals)
open Graupel.Resets.Wide.Scene (Left store fell)
open Graupel.Adaptive.After (rest endRight earlySums isEarly)
open Graupel.Proof.Up (beside)
open Graupel.Proof.Whole (sided costs_call costs_add costs_each costs_ite)
open scoped ENNReal
variable {E : Evaluator} (G : Scene E) (rel : Bool)

/-! ## From the change on -/
/-- The verdict of the left game. -/
def endLeft (o : Wide.Output) (s : Memory E × Left E) : ℝ≥0∞ :=
  indB (forgesV G.top G.κ.1.table o (if rel then s.1.freed else s.1.mus) &&
    decide (¬ s.1.bad ∧ ¬ s.2.seals.clash ∧ ¬ s.2.pads.1.bad ∧ ¬ s.2.coins.bad))
/-- The simulation of the join, from any states that meet its invariant. -/
theorem scene_le (p) {m w s t} (z : G.Inv m w s t) :
    val (fun x s => fixed G.left (G.codeL.serve G.P x s)) (endLeft G rel) p (m, w) ≤
      rest G.right (endRight G.toScene rel) (G.codeR.serve G.P) (fun o _ => pure o) p (m, s) t := by
  have := worth_le (I := Unit) ⟨_, .pure ((), (m, w)), fun x s => fixed G.left (G.codeL.serve G.P x s), endLeft G rel⟩
    ⟨(Memory E × Store E) × Low, .pure ((), (m, s), t),
      fun x s => (lawWith G.right (G.codeR.serve G.P x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun a s => val G.right (endRight G.toScene rel) (pure a) s.2⟩
    (fun a b => ∃ l, b.1.1 = { a.1 with freed := l } ∧ G.Inv a.1 a.2 b.1.2 b.2) (fun a => a.2.seals.clash)
    (fun x _ d => G.dead_stays x d) ?_ (.pure (.inr ⟨rfl, m.freed, rfl, z⟩)) ?_ ?_ fun _ => p
  · simpa only [Up.Fix.worth, avg_pure, rest] using this
  · intro o ⟨m, w⟩ d
    have : ¬ (¬ m.bad ∧ ¬ w.seals.clash ∧ ¬ w.pads.1.bad ∧ ¬ w.coins.bad) := fun c => c.2.1 d
    simp only [endLeft, decide_eq_false this, Bool.and_false]; rfl
  · rintro x ⟨m, w⟩ ⟨⟨_, s⟩, t⟩ ⟨l, rfl, z⟩ -
    refine Sim.congr (Sim.map (f := id) (Sim.mono (G.goal_all x m w s t l z) ?_)) (PMF.map_id _).symm rfl
    rintro a ⟨⟨r, m', s'⟩, t'⟩ (h | ⟨h, ⟨f, e⟩, z⟩)
    exacts [.inl h, .inr ⟨h, f, e, z⟩]
  · rintro o ⟨m, w⟩ ⟨⟨_, s⟩, t⟩ ⟨l, rfl, z⟩ -
    refine le_of_le_of_eq (b := endRight G.toScene rel o t) (indB_le fun c => ?_) (Eq.symm (val_ret ..))
    exact forgesV_mono (by cases rel; exacts [z.flags.mus, z.flags.freed]) (Bool.and_eq_true_iff.1 c).1
/-- The code of the left game, and its layer. -/
def leftCode (P : Setting E) (κ : Dealt) : Wide.Code (Two Nothing Table'.Ans) E (Left E) :=
  Wide.waiting P κ (Wide.Scene.padding P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
abbrev leftLayer (F : Primitives E) (n N : ℕ) (C : Finset Party) := Wide.vault F n N C rel Table'.law (fun z => table (.top z))
  leftCode (.start (.start, fun _ => none, 0) (.start _)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad ∧ ¬ s.coins.bad
theorem left_after (p m w) : let L := bottom.under (leftLayer rel G.F G.n G.N G.C) (seen G.g G.junk)
    val L.host L.fin p ((G.dealt, m, w), ()) ≤ val (fun x s => fixed G.left (G.codeL.serve G.P x s)) (endLeft G rel) p (m, w) := by
  intro L
  refine val_le_rel (fun a b => a = ((G.dealt, b), ())) ?_ ?_ p _ _ rfl
  · rintro o _ ⟨m, w⟩ rfl
    have r := run_forges (r := onHost (beside (seen G.g G.junk) bottom.host) ()) (t := G.top) (up := fun z => table (.top z))
      (fun z u => (lawWith_call ..).trans (by rcases z with (_ | _ | _ | _) | _ <;> first | exact u.elim | rfl)) G.κ.1.table o
      (if rel then m.freed else m.mus)
    refine le_of_eq ((congrArg (avg · fun r : Bool × Unit => indB r.1)
      ((lawWith_map ..).trans ((congrArg _ r).trans (PMF.pure_map ..)))).trans ?_)
    exact (avg_pure ..).trans (congrArg (indB <| _ && ·) (decide_eq_decide.2 Iff.rfl))
  · rintro x _ s F₁ F₂ rfl l
    refine (Up.avg_under ..).trans_le ?_
    have e : lawWith (beside (seen G.g G.junk) bottom.host) (G.codeL.serve G.P x s) () =
        (fixed G.left (G.codeL.serve G.P x s)).map (·, ()) := (lawWith_bottom ..).trans (congrArg _ (fixed_raise G.toScene _))
    refine (congrArg (avg · _) ((lawWith_map ..).trans (congrArg _ e))).trans_le ((avg_map ..).trans_le ((avg_map ..).trans_le ?_))
    exact avg_le_avg fun r _ => l _ _ _ rfl

/-! ## Before the change -/
/-- The state of the left code, which holds nothing but the record on coins. -/
def leftAt (r : Toss.Record Wide.coins) : Left E := .start (.start, fun _ => none, 0) r
theorem inv_at (r) : G.Inv .start (leftAt r) store (fell G.C) := { G.inv_start with tied := { G.inv_start.tied with } }
attribute [local irreducible] each in
theorem early_step (P : Setting E) (x : Wide.Call E) (r t) :
    (simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G.toScene))).J ((), t)
      (beforeChange G.P G.codeL x (.start, leftAt r)) (beforeChange P (imitating P) x (.start, store))
      fun a b w => a.1 = b.1 ∧ (∃ r, a.2 = (.start, leftAt r)) ∧ b.2 = (.start, store) ∧ w.2 = t := by
  let j := simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G.toScene))
  let T₀ (w : Unit × Low) : Prop := w.2 = t
  have less : ∀ (k k' : ℕ) w, k ≤ k' → T₀ w → T₀ w := fun _ _ _ _ => id
  have up (z) (h : Plain z) : j.Still (fun _ => T₀) 0 (table (.top z)) (Wide.top z) := by
    refine still_pure (G.top z) (fun _ => (lawWith_call ..).trans ?_) fun _ => lawWith_call ..
    rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
  have still {α β : Type} {p : Prog _ (Two Nothing Table'.Ans) α} {p'} (e : α → β) (u : j.Still (fun _ => T₀) 0 p p') :
      j.J ((), t) ((fun r => (r.1, Memory.start, r.2)) <$> ((fun y => (e y, leftAt r)) <$> p))
        ((fun r => (r.1, Memory.start, r.2)) <$> ((fun y => (e y, store)) <$> p'))
        fun (a : β × Memory E × Left E) (b : β × Memory E × Store E) w =>
          a.1 = b.1 ∧ (∃ r, a.2 = (.start, leftAt r)) ∧ b.2 = (.start, store) ∧ w.2 = t := by
    rw [Functor.map_map, Functor.map_map]
    exact j.map (u 0 _ rfl) fun _ _ _ u => ⟨congrArg e u.1, ⟨r, rfl⟩, rfl, u.2⟩
  have own (z) : j.Still (fun _ => T₀) 0 (table (.own z)) (cell (.seal z)) :=
    still_pure (G.g (.own z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  have sealing (st o) : j.Still (fun _ => T₀) 0 (G.codeL.commit st o (leftAt r)) ((imitating P).commit st o store) :=
    .read (S := seals caps engine) less (.start _) (cell' := Wide.sealed) (fun _ => .via less own _) st o
  cases x
  case ora z =>
    rcases z with _ | _ | _ | _ | _ | ⟨tid, L, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
    iterate 4 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (sealing _ _)
    · have c : j.Still (fun _ => T₀) 0 (table (.coin (tid, L, p))) (cell (.coin (tid, L, p))) :=
        still_pure (G.g (.coin (tid, L, p))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      exact j.map (j.map (j.mapL (c 0 _ rfl) (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u)
        (post := fun (a : _ × Left E) (b : _ × Store E) w => a.1 = b.1 ∧ (∃ r, a.2 = leftAt r) ∧ b.2 = store ∧ T₀ w)
        fun _ _ _ u => ⟨u.1, ⟨_, rfl⟩, rfl, u.2⟩) fun _ _ _ v =>
          ⟨v.1, v.2.1.imp fun _ => congrArg (Memory.start, ·), congrArg (Memory.start, ·) v.2.2.1, v.2.2.2⟩
    iterate 2 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (sealing _ _)
    · have c (z) : j.Still (fun _ => T₀) 0 (table (.gate z)) (cell (.gate z)) :=
        still_pure (G.g (.gate z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      exact still id fun k w u => j.mapL (j.mapL (Judge.Still.ask less c .start d i κ a k w u)
        (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) fun _ _ _ u => u
    iterate 2 exact still id (up _ trivial)
  all_goals exact j.ret ⟨rfl, ⟨r, rfl⟩, rfl, rfl⟩
/-- A program that makes early requests alone runs alike on both hosts. -/
theorem law_early {α : Type} {p : Wide.Below α} (h : Whole.Costs (sided (fun x => (!isEarly x).toNat) 0) p 0) :
    ∀ t, lawWith (beside (ownT G.g) (earlySums G.toScene)) p t = lawWith G.right p t := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih =>
    intro t
    refine PMF.ext fun r => tsum_congr fun b => ?_
    by_cases u : b ∈ q.support
    · exact congrArg (fun d : PMF _ => q b * d r) (ih b (h b u) t)
    · simp only [not_not.1 (mt (q.mem_support_iff b).2 u), zero_mul]
  | ask y k ih =>
    intro t
    have e : beside (ownT G.g) (earlySums G.toScene) y t = G.right y t := by
      rcases y with x | z
      · exact if_pos (by simpa using h.1)
      · rw [own_eq]; rfl
    exact congrArg₂ PMF.bind e (funext fun r => ih r.1 ((h.2 r.1).mono (Nat.sub_le ..)) r.2)
theorem first_early (i) : Whole.Costs (sided (fun x => (!isEarly x).toNat) 0) ((Wide.imitate G.F G.n G.N G.C).first i) 0 :=
  have more {α β : Type} {p : Wide.Below α} {f : α → Wide.Below β} {w} (a : Whole.Costs w p 0) (b : ∀ y, Whole.Costs w (f y) 0) :
    Whole.Costs w (p >>= f) 0 := costs_add a b
  more (costs_call _ le_rfl) fun _ => more (costs_call _ le_rfl) fun _ => more (costs_call _ le_rfl) fun _ =>
    more (costs_each (n := 0) fun _ => costs_ite (fun _ => costs_call _ le_rfl) trivial) fun _ _ _ => trivial
end Graupel.Resets.After.Join

import Graupel.Adaptive.Keys.Proof.LiftMoves
import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.HopKeys
import Graupel.Adaptive.Whole.Proof.MirrorCount
import Graupel.Adaptive.Whole.Proof.MirrorReply
/-! # After influenced keys: the layer front over the real steps, after the change, at fixed tables -/
noncomputable section
namespace Graupel.Adaptive.After.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (Data Floor Low reply)
open Graupel.Falls.Wide (Setting Memory Dealt Ground Follows names pair)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} {Q α σ τ : Type} {R : Q → Type}
attribute [local irreducible] deal

/-- One program under two hosts that simulate each other. -/
theorem sim_run {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → τ → PMF (R x × τ)} (Rel : σ → τ → Prop)
    (h : ∀ y s t, Rel s t → Sim (fun a b => a.1 = b.1 ∧ Rel a.2 b.2) (H y s) (H' y t)) (p : Prog Q R α) :
    ∀ s t, Rel s t → Sim (fun a b => a.1 = b.1 ∧ Rel a.2 b.2) (lawWith H p s) (lawWith H' p t) := by
  induction p with
  | ret a => exact fun _ _ r => .pure ⟨rfl, r⟩
  | draw q k ih => exact fun s t r => .draw q fun b _ => ih b s t r
  | ask y k ih => exact fun s t r => (h y s t r).bind fun ⟨_, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact ih _ _ _ r

theorem leaves_law {H : (x : Q) → σ → PMF (R x × σ)} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) :
    ∀ s, ∀ r ∈ (lawWith H p s).support, P r.1 := by
  induction p with
  | ret a => intro s b u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact h
  | draw d k ih => intro s b u; obtain ⟨c, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih c (h c) s b u
  | ask z k ih => intro s b u; obtain ⟨c, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih _ (h _) _ b u

/-! ## The game on hidden keys at a fixed table -/
variable (D : Data) (K : Picked)
def still : Fix Unit (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Bool :=
  ⟨Unit, .pure ((), ()), fun x _ => .pure (D.low (.inl x), ()), fun b _ => indB b⟩
theorem beside_still : beside D.ground (still D).host = flat D.low := by funext y t; cases y <;> rfl
/-- The data with the picked keys. -/
def keysOver : Data := { D with K := fun p => (K p).getD (D.K p) }
/-- The picked keys are shown. -/
def Shows (v : Picked) : Prop := ∀ p, v p = none → K p = none
theorem same_value {T : Unit × Unit → Prop} {D D' : Data} {p p' : Prog _ Low α} (a : α) (e : fixed D.low p = .pure a)
    (e' : fixed D'.low p' = .pure a) : (simJudge (flat D.low) (flat D'.low)).Still (fun _ => T) 0 p p' :=
  still_pure a (fun _ => (lawWith_flat ..).trans ((congrArg _ e).trans (PMF.pure_map ..)))
    fun _ => (lawWith_flat ..).trans ((congrArg _ e').trans (PMF.pure_map ..))
theorem tools_follow (P : Setting E) (κ : Dealt) : Follows (simJudge (flat (keysOver D K).low) (flat D.low)) (Wide.plain P κ Falls.Mirror.tools)
    (Wide.plain P κ (keyedTools K)) (fun _ v s s' _ => s = s' ∧ Shows K v.1) .zero := by
  have prf {T} (x : PrfInput) : (simJudge (flat (keysOver D K).low) (flat D.low)).Still (fun _ => T) 0 (Falls.Mirror.prf x)
      ((keyedTools K).prf x) := same_value (D.prf ((K (pair x)).getD (D.K (pair x))) x) rfl (by
    simp only [keyedTools]; cases K (pair x) <;> rfl)
  refine Wide.plain_follows P κ (fun _ _ _ _ _ _ _ => id) (fun _ _ _ _ => same_value _ rfl rfl) (fun _ _ _ _ => same_value _ rfl rfl)
    (fun _ _ _ _ => same_value _ rfl rfl) (fun _ _ _ _ _ _ _ => prf _) (fun _ _ _ _ => prf _) (fun _ _ _ _ _ _ => same_value _ rfl rfl)
    (fun _ _ _ _ _ _ _ => same_value _ rfl rfl) ?_ ?_ fun _ _ _ _ _ _ => id
  · rintro v x k s _ w ⟨rfl, u⟩
    exact Judge.mono _ (Judge.Still.gateReal (T := fun _ _ => True) (fun _ _ _ _ => id) (fun e => prf (.gate e.1.1 e.1.2 e.2.1 e.2.2))
      (mask := fun z => call (Sum.inr (Ground.mask z))) (mask' := fun z => call (Sum.inr (Ground.mask z)))
      (fun _ => same_value _ rfl rfl) x s 0 w trivial) fun _ _ _ e => e.1 ▸ ⟨rfl, rfl, u⟩
  · rintro v i k s _ w ⟨rfl, u⟩
    refine Judge.mono _ (Judge.Still.each0 (T := fun _ _ => True) (fun _ _ _ _ => id) (fun a => ?_) 0 w trivial)
      fun _ _ _ e => ⟨e.1, rfl, fun p q => u p ?_⟩
    · cases e : v.1 (min i a, max i a)
      · exact same_value (D.K (min i a, max i a)) (congrArg PMF.pure (by simp only [Data.low, keysOver, u _ e]; rfl)) rfl
      · exact same_value _ rfl rfl
    · unfold Wide.shownKeys at q; dsimp only at q; split_ifs at q; exact q

variable (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool) (h : Digest) (κ : Dealt)
/-- The real game on single attempts at these tables, its state after the change, and its host there. -/
abbrev floor := (still D).under (keyed S F T N rel) D.ground
def after (b : Bool) (s : Floor E) : (floor D S F T N rel).σ := (.inr (b, (h, K), κ, s), ())
def lateHost (x : Wide.Call E) (s : Floor E) : PMF (x.Reply × Floor E) := let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  fixed D.low ((Wide.plain P κ (keyedTools K)).serve P x s)
theorem floor_after (b x s) : (floor D S F T N rel).host (.inl (.inl x)) (after D K S F T N rel h κ b s) =
    (lateHost D K F T N h κ x s).map fun r => (r.1, after D K S F T N rel h κ b r.2) := by
  refine (congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_map ..)))))).trans ?_)
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
theorem reply_sim (x) (s : Floor E) (u : Shows K s.1.keys) : Sim (fun a b => a.1 = b.1 ∧ a.2 = b.2 ∧ Shows K a.2.1.keys)
    (.pure (reply (named F h) T N rel (keysOver D K) κ (.inl x) s)) (lateHost D K F T N h κ x s) := fun G G' l => by
  let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  have := (tools_follow D K P κ).serve (P := P) x s.1 0 s.2 s.2 ((), ()) ⟨rfl, u⟩ (fun a => G a.1) (fun a => G' a.1)
    fun a b r => l _ _ ⟨r.1, Prod.ext r.2.1 r.2.2.1, r.2.2.2⟩
  rw [lawWith_flat, lawWith_flat, avg_map, avg_map] at this
  refine le_of_eq_of_le ?_ this
  have quiet : NoDraw ((Wide.plain P κ Falls.Mirror.tools).serve P x s) :=
    (Wide.quiet_plain (t := Falls.Mirror.tools) _ _ (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _)
      (fun _ _ => noDraw_call _) (fun _ => noDraw_call _) fun x s => by
        dsimp only [Falls.Mirror.tools]; refine Wide.noDraw_gate ?_ ?_ x s <;> exact fun _ _ => trivial).serve _ x _
  rw [Falls.Mirror.reply_eq, fixed_eval _ quiet, avg_pure, avg_pure]; rfl
theorem end_le (o) (s : Floor E) : fixed (keysOver D K).low ((Wide.keyed (named F h) T N rel).last o (κ, s)) true ≤
    (floor D S F T N rel).fin o (after D K S F T N rel h κ true s) := by
  let j := simJudge (flat (keysOver D K).low) (flat D.low)
  have u (b : Bool) := j.map (Judge.Still.forges (j := j) (T := fun _ _ => True) (c := 0) (up := fun z => call (Sum.inr (Ground.top z)))
    (up' := fun z => call (Sum.inr (Ground.top z))) (fun _ _ _ _ => id) (fun _ => same_value _ rfl rfl) κ.1.table o
    (if rel then s.1.freed else s.1.mus) 0 ((), ()) trivial) (f := (· && b)) (f' := (· && b))
    (post := fun a b _ => a = b) (fun _ _ _ e => e.1 ▸ rfl)
    (fun a => indB a.1) (fun a => indB a.1) fun _ _ e => (congrArg indB e).le
  simp only [lawWith_flat (keysOver D K).low, avg_map] at u
  rw [← beside_still] at u
  exact (avg_true _).symm.trans_le (u _)

/-! ## The layer front -/
variable {F T N h}
/-- All states hold the handle h. -/
def Holds (h : Digest) (g : Holding F T N) : Prop := ∀ i, (g.state i).secrets.handle = h
theorem fronting_moved (x) (g : Holding F T N) (u : Holds h g) : Falls.fronting (named F h) T N (move F _ T N x) (hold F _ T N g) =
    (fun r => (forth F _ T N x r.1, hold F _ T N r.2)) <$> fronting F T N x g := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [move, Falls.fronting, fronting, u i]
    by_cases c : Steps F T N g.log i run x
    swap; · erw [if_neg c, if_neg ((steps_eq g.log i run x).symm ▸ c)]; rfl
    erw [if_pos c, if_pos ((steps_eq g.log i run x).symm ▸ c)]
    exact Eq.symm (Functor.map_map ..)
  · simp only [move, Falls.fronting, fronting]
    by_cases c : (model F T N).corruptible g.log i ∧ ¬ g.log.Corrupt i
    swap; · erw [if_neg c, if_neg (by rw [hold, may_eq, corrupt_eq]; exact c)]; rfl
    erw [if_pos c, if_pos (by rw [hold, may_eq, corrupt_eq]; exact c)]
    have e (n p) : falling (named F h) n p = falling F n p := by
      unfold falling
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        (Unshared.history ..).via fun x u => by rw [free_answers _ x u]
    rw [e]; exact Eq.symm (Functor.map_map ..)
  · exact x.elim
theorem fronting_holds (x) (g : Holding F T N) (u : Holds h g) : Leaves (fun r => Holds h r.2) (fronting F T N x g) := by
  have put (i) (t : State E) (e : t.secrets = (g.state i).secrets) (j) : (update g.state i t j).secrets.handle = h := by
    by_cases q : j = i
    · subst q; rw [update_self, e, u]
    · rw [update_of_ne q, u]
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => u
  · unfold fronting; dsimp only; split_ifs
    · cases input (g.state i).secrets x with
      | none => exact put i _ rfl
      | some y => exact fun string => leaves_bind (grows_thin ..) fun r v => put i _ v.1
    · exact u
  · simp only [fronting, Falls.fronting]; split_ifs
    exacts [leaves_map _ fun _ => u, u]
  · exact x.elim
/-- The base layer over the base answers at the new data lies below the last stage of the layer that extends it. -/
theorem front_le (e : (z : Empty) → Common.Nothing z) (p) (g : Holding F T N) (s : Floor E) (u : Holds h g) (v : Shows K s.1.keys) :
    val (Falls.Mirror.right (named F h) T N rel (keysOver D K) κ) (Falls.Mirror.rightEnd (named F h) T N rel (keysOver D K) κ) (moved F _ T N p)
      (hold F _ T N g, s) ≤ rest (beside e (floor D S F T N rel).host) (floor D S F T N rel).fin (fun x g => (fronting F T N x g).via widen)
        (fun f _ => pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)) p g (after D K S F T N rel h κ true s) := by
  rw [val_moved]
  refine val_le_rel (fun a b => ∃ g s, a = (hold F _ T N g, s) ∧ b = (g, after D K S F T N rel h κ true s) ∧ Holds h g ∧ Shows K s.1.keys)
    ?_ ?_ p _ _ ⟨g, s, rfl, rfl, u, v⟩
  · rintro f _ _ ⟨g, s, rfl, rfl, -⟩
    refine le_of_le_of_eq ?_ (Eq.symm (val_ret ..))
    rw [Falls.Mirror.rightEnd]; dsimp only
    generalize (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none : Sign.Output) = o
    exact end_le D K S F T N rel h κ o s
  rintro x _ _ G G' ⟨g, s, rfl, rfl, u, v⟩ l
  rw [Falls.Mirror.right, fronting_moved x g u, lawWith_map, avg_map, avg_map, avg_map, avg_map]
  refine le_of_le_of_eq ?_ ((congrArg (avg · _) (lawWith_widen _ (floor_after D K S F T N rel h κ true) e _ s)).trans (avg_map ..)).symm
  refine (sim_run (fun a b => a = b ∧ Shows K a.1.keys) ?_ (fronting F T N x g) s s ⟨rfl, v⟩).supp _ _ ?_
  · rintro (y | y) a _ ⟨rfl, v⟩
    exacts [reply_sim D K F T N rel h κ y a v, y.elim]
  · rintro ⟨a, s⟩ ⟨_, _⟩ ⟨m, rfl, rfl, v⟩
    refine le_of_eq_of_le (congrArg (fun r => G (r, _)) (back_forth x a.1)) (l _ _ _ ⟨_, _, rfl, rfl, ?_, v⟩)
    exact leaves_law (fronting_holds x g u) _ _ m
end Graupel.Adaptive.After.Mirror

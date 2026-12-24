import Graupel.Proof.LastMessage.MirLast
import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.Top.MirTop
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: the simulation for the count at the last message -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α : Type}
open Graupel.Proof.Up (beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)
open Graupel.LastMessage (Watched Tracks watch)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {s : Watched} {w : Under E T N C}

/-! ## The run of the adversary -/
theorem pk_encode : G.keys.table.pk.encode = G.pk.encode := rfl
theorem late_move (d : G.Sound) (h : G.Late c l H s w) (x : Move (scheme F T N))
    (Φ : x.Reply × Config (scheme F T N) × Seen E → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0)
    (next : ∀ r c' l' H' s' w', G.Late c' l' H' s' w' → Φ (r, c', l') ≤ Φ' (r, H', (G.pk, s'), G.low.up w')) :
    avg (G.leftGame.host x (c, l)) Φ ≤ avg (G.rightLate.host x (H, (G.pk, s), G.low.up w)) Φ' := by
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x Φ dead).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if G.Began r.2.1 r.2.2 then Φ r else 0)
    (avg_le_avg fun r m => (if_pos (h.began.move x r m)).ge) ((move_le d h.rel x _ (fun r => ⨅ s', ⨅ _ :
      (H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ s'.closed, d ∈ s.closed ∨ Added H r.2.1 s d) ∧ G.Follows s' r.2.2,
      Φ' (r.1, r.2.1, (G.pk, s'), r.2.2)) (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' u)).trans (ite_self 0)) fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun s' ⟨⟨sub, new⟩, f⟩ => next _ _ _ _ _ _ ⟨h', b, f.1, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.shown e m).mono (h.rel.log ▸ sub)) (h.added apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.watched (toWide F T N C) G.side x H _ Φ').symm
    refine (avg_under G.low.beneath (toWide F T N C) G.side x H _ _).trans_le ?_
    have f : G.Follows s (G.low.up w) := ⟨h.tracks, pk_encode⟩
    exact watched_ge (fun (r : x.Reply × Holding F T N) t => Φ' (r.1, r.2, t)) s _ (thinning_adds x H s) f
theorem late_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.finLate p (c, l) = 0 := by
  induction p with
  | ret a => exact fun c l u => (val_ret ..).trans ((late_fin a).trans (by simp [show ¬ G.WinsLate c l a from fun v => u v.2.1]))
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem late_run (d : G.Dealt) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : ∀ c l H s w, G.Late c l H s w →
    Hop.val G.leftGame.host G.finLate p (c, l) ≤ Hop.val G.rightLate.host G.rightLate.fin p (H, (G.pk, s), G.low.up w) := by
  induction p with
  | ret a => exact fun c l H s w h => (val_ret ..).trans_le ((late_last d h a).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H s w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l H s w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H s w h => (val_ask ..).trans_le ((late_move d.sound h x _ _ (fun r c' l' v => late_dead (k r) c' l' v)
      fun r c' l' H' s' w' h' => ih r c' l' H' s' w' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
def _root_.Graupel.Mirror.unwatched : Watched := ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none, fun _ _ _ _ => none, [], []⟩
variable (G)
theorem late_relay (z : Oracle) (Y pk u) : Hop.val (Up.beside G.side G.low.watched.host) Y (relay T N C z) ((pk, unwatched), u) =
    Y (G.ora z) ((pk, unwatched), u) := by
  have top (z Y) : Hop.val (Up.beside G.side G.low.watched.host) Y (call (Sum.inl (Wide.Call.ora z))) ((pk, unwatched), u) =
      Y (G.below z) ((pk, unwatched), u) :=
    (val_call (Up.beside G.side G.low.watched.host) (Sum.inl (Wide.Call.ora z)) ..).trans ((watched_ask ..).trans (below_ora ..))
  cases z
  case coinCommit tid i o => exact (val_map ..).trans (top (.inr (.coin tid i, o)) _)
  case wCommit rid a i o => exact (val_map ..).trans (top (.inr (.w rid a i, o)) _)
  case gate => exact (val_call (Up.beside G.side G.low.watched.host) (Sum.inr _) ..).trans (avg_pure ..)
  all_goals exact top ..
theorem late_first (Y) : avg G.rightLate.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      let s := dealt F T N t z.1 K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        (LastMessage.key κ.table.rho κ.table.T, unwatched),
        (κ.table, (floor E T N C).mem), ((κ, (held E T N C, z.2), []), fun _ => .new, fun _ => none), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_)))
  refine (val_bind ..).trans ((G.late_relay ..).trans ((val_bind ..).trans ((G.late_relay ..).trans ((val_bind ..).trans ((G.late_relay ..).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  exact (val_call (Up.beside G.side G.low.watched.host) (Sum.inl (Wide.Call.pass (.add 0))) ..).trans
    ((watched_ask ..).trans ((G.below_add ..).trans (val_pure ..)))
theorem late_start (κ a K) : let G' := G.again κ a K
    G'.Late ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (shares T κ a) K, ()⟩ []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
        ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩ unwatched (floor E T N C) := by
  refine ⟨G.rel_first κ a K, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ m => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => ?_⟩, tracks_start .., nofun⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
theorem worth_last {I Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l l' : α → σ → Prog Z V Bool) (g A) : ((Game.on ν f h l').fix g).worth A = avg ((Game.on ν f h l).fix g).first fun y =>
      Hop.val ((Game.on ν f h l).fix g).host (fun a (s : σ) => ((Game.on ν f h l').fix g).fin a s) (A y.1) y.2 := rfl
theorem late_eq (A) : ((ideal F T N .answered C true).fix G.cells).worth A =
    avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finLate (A y.1) y.2 := worth_last ..
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem late_worth (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finLate (A y.1) y.2) ≤ G.rightLate.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
  refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (G.late_first _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E T N C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  have d : (G.again κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2,
    (G.again_T κ a K).symm ▸ short⟩
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  have k := late_run d (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none)) _ _ _ _ _
    (G.late_start κ a K)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((ideal F T N .opened C true).fix g).host (fun f (s : Config (scheme F T N) × Seen E) =>
    ((ideal F T N .answered C true).fix g).fin f s) _ _)
    (G.again_cells κ a K).symm) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := ((Low.blindOn (rosters E T N C) (links F T N C) 0 G.stream g).under
      (watch (rosters E T N C) caps) fun e => e.elim).under (toWide F T N C) G.side
    Hop.val M.host M.fin _ (_, _, (_, _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightLate.host G.rightLate.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, (LastMessage.key κ.below.table.rho κ.below.table.T, unwatched),
        (κ.below.table, (floor E T N C).mem),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
variable (F T N C)
/-- All layers over the store and its table of streams. -/
def storedLate : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((watch (rosters E T N C) caps).comp
    ((Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output).comp
      ((store caps (rosters E T N C) (links F T N C) 0 (fun a _ _ => a) valid).comp (streams' (setup E T N C) true))))
theorem late_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (storedLate F T N C).chance A ≤ (LastMessage.wideGame F T N C).chance (watched F T N C A) := by
  rw [storedLate, chance_comp, chance_comp, chance_comp, chance_comp, LastMessage.wideGame,
    Wide.game, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)
def leftPartLate : Up.Part (ideal F T N .answered C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
def rightPartLate : Up.Part (storedLate F T N C) (stored F T N C).ν :=
  ⟨fun | .inl z => .inl z | .inr (.inl e) => e.elim | .inr (.inr z) => .inr z,
    fun | .inl _ => id | .inr (.inl e) => e.elim | .inr (.inr _) => id,
    by rintro (a | a | a) (b | b | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl),
    fun | .inl _ => PMF.map_id _ | .inr (.inl e) => e.elim | .inr (.inr _) => PMF.map_id _⟩
variable {F T N C} (g : (z : Joint F T N C) → (stored F T N C).V z)
theorem late_left (κ) : (leftPartLate F T N C).pull g = (ground g κ).cells := funext fun z => by
  show reading F T N C z (g (place F T N C z)) = _
  exact congrFun (left_fix g κ) z
theorem late_fix (κ) : (storedLate F T N C).fix ((rightPartLate F T N C).pull g) = (ground g κ).rightLate := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (watch (rosters E T N C) caps) h) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E T N C) (links F T N C) 0
        (fun (a : Sign.Output) _ _ => a) valid)) (funext fun z => ?_))) (funext fun e => e.elim)))
      (funext fun e => e.elim))))
  cases z <;> rfl
end Graupel.Mirror
namespace Graupel.LastMessage
open Graupel.Mirror Common
/-- The ideal game gives no more than the game on single attempts, but for long rows. -/
theorem mirrors {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) :
    (ideal F T N .answered C true).chance A ≤ (wideGame F T N C).chance (watched F T N C A) + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F T N C
  refine (Up.compare (leftPartLate F T N C) (rightPartLate F T N C) A A (longRows F T N C) fun g => ?_).trans
    (add_le_add (late_ge F T N C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [late_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((ideal F T N .answered C true).fix h).worth A) (late_left g κ)).trans_le
    (((ground g κ).late_eq A).trans_le ((ground g κ).late_worth A))
end Graupel.LastMessage

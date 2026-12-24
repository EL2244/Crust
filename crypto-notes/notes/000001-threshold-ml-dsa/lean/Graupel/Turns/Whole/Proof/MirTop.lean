import Graupel.Turns.Whole.Proof.MirFirst
import Graupel.Turns.Whole.Proof.MirLast
import Graupel.Turns.Whole.Proof.MirTopStep
open Common.Hop Graupel.Proof Graupel.Reductions
/-! Graupel with tokens: the simulation from its steps. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
open Graupel.Proof.Up (first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)
open Graupel.Proof.Two.Whole.Wide.Tokens (Watched Tracks watch tracks_start)
namespace Ground
variable {G : Ground F Z C} {c : Config (scheme F Z)} {l : Seen E} {H : Holding F Z} {s : Watched} {w : Under E Z C}

/-! ## The run of the adversary -/
theorem pk_encode : G.keys.table.pk.encode = G.pk.encode := rfl
theorem late_move (keeps : ∀ s r x, G.Keeps s r x) (d : G.Sound) (h : G.Late c l H s w) (x : Move (scheme F Z))
    (Φ : x.Reply × Config (scheme F Z) × Seen E → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0)
    (next : ∀ r c' l' H' s' w', G.Late c' l' H' s' w' → Φ (r, c', l') ≤ Φ' (r, H', (G.pk, s'), G.low.up w')) :
    avg (G.leftGame.host x (c, l)) Φ ≤ avg (G.rightLate.host x (H, (G.pk, s), G.low.up w)) Φ' := by
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x Φ dead).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if Began (shakeAt G.cells) r.2.1 r.2.2 then Φ r else 0)
    (avg_le_avg fun r m => (if_pos (h.began.move G.cells x r m)).ge) ((move_le keeps d h.rel x _ (fun r => ⨅ s', ⨅ _ :
      (H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ s'.closed, d ∈ s.closed ∨ Added H r.2.1 s d) ∧ G.Follows s' r.2.2,
      Φ' (r.1, r.2.1, (G.pk, s'), r.2.2)) (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' u)).trans (ite_self 0))
        fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun s' ⟨⟨sub, new⟩, f⟩ => next _ _ _ _ _ _ ⟨h', b, f.1, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.shown e m).mono (h.rel.log ▸ sub)) (h.added apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.watched (toWide F Z C) G.side x H _ Φ').symm
    refine (avg_under G.low.beneath (toWide F Z C) G.side x H _ _).trans_le ?_
    have f : G.Follows s (G.low.up w) := ⟨h.tracks, pk_encode⟩
    exact watched_ge (fun (r : x.Reply × Holding F Z) t => Φ' (r.1, r.2, t)) s _ (thinning_adds x H s) f
theorem late_dead (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.leftGame.fin p (c, l) = 0 := by
  induction p with
  | ret a => exact fun c l u => (val_ret ..).trans ((left_fin a).trans (by simp [show ¬ G.Wins c l a from fun v => u v.2.1]))
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem late_run (keeps : ∀ s r x, G.Keeps s r x) (d : G.Dealt) (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l H s w, G.Late c l H s w → Hop.val G.leftGame.host G.leftGame.fin p (c, l) ≤
      Hop.val G.rightLate.host G.rightLate.fin p (H, (G.pk, s), G.low.up w) := by
  induction p with
  | ret a => exact fun c l H s w h => (val_ret ..).trans_le ((late_last d h a).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H s w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l H s w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H s w h => (val_ask ..).trans_le ((late_move keeps d.sound h x _ _ (fun r c' l' v => late_dead (k r) c' l' v)
      fun r c' l' H' s' w' h' => ih r c' l' H' s' w' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
def _root_.Graupel.Turns.Whole.Mirror.unwatched : Watched :=
  ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none, fun _ _ _ _ => none, [], []⟩
variable (G)
theorem late_relay (z : Oracle) (Y pk u) : Hop.val (Up.beside G.side G.low.watched.host) Y (relay Z C z) ((pk, unwatched), u) =
    Y (G.ora z) ((pk, unwatched), u) := relay_on (fun _ _ => (watched_ask ..).trans (below_ora ..)) z Y
theorem late_first (Y) : avg G.rightLate.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K => avg (unif (Fin Z.f → Vec 5 Fq)) fun b =>
      let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.dealer (.expandA κ.table.rho), G.dealer (.halvesSk κ.table.seed),
        G.dealer (.halvesOk κ.table.seed)⟩
      let s := dealt F Z t z.1 (zeros Z b) K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        (LastMessage.key κ.table.rho κ.table.T, unwatched),
        (κ.table, (floor E Z C).mem), ((κ, (held E Z C, z.2), []), fun _ => .new, fun _ => none), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_)))
  refine (val_bind ..).trans ((G.late_relay ..).trans ((val_bind ..).trans ((G.late_relay ..).trans ((val_bind ..).trans ((G.late_relay ..).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  refine (val_sample ..).trans (congrArg _ (funext fun b => (val_bind ..).trans ?_))
  exact (val_call (Up.beside G.side G.low.watched.host) (Sum.inl (Wide.Tokens.Call.pass (.add 0))) ..).trans
    ((watched_ask ..).trans ((G.below_add ..).trans (val_pure ..)))
theorem late_start (κ a K b) {s1 : Party → Vec 5 Fq} (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) :
    (G.again κ a K b).Late ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table (shares Z κ a) s1 K, ()⟩ []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table ((rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a).1
        (zeros Z b) K, fun _ => ⟨0, 0⟩⟩ unwatched (floor E Z C) := by
  refine ⟨G.rel_first κ a K b part, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ _ m => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => ?_⟩, tracks_start .., nofun⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem late_worth (keeps : ∀ (G : Ground F Z C) s r x, G.Keeps s r x) (few : #C ≤ Z.f)
    (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    G.leftGame.worth A ≤ G.rightLate.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E Z C).Short κ κ.table)) := by
  refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (G.late_first _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E Z C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun b _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  obtain ⟨d, part⟩ := parts_shift few κ
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => (avg_shift d _).trans_le (avg_le_avg fun b _ => ?_))
  have k := late_run (keeps _) (G.again_dealt short a K b) (A (κ.table, fun i => if i ∈ C then
    some (dealt F Z κ.table (shares Z κ a) (parts Z κ (b + d)) K i) else none)) _ _ _ _ _
    (G.late_start κ a K b fun i => (part b i).1)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((ideal F Z C true).fix g).host ((ideal F Z C true).fix g).fin _ _)
    (G.again_cells κ a K b).symm) (k.trans_eq ?_)
  rw [given_eq κ a K b fun i => (part b i).2]
  refine (congrArg (fun g => let M := (((((streams' (setup E Z C) true).fix G.stream).under (Wide.Tokens.store caps
    (rosters E Z C) (links F Z C) 0 (fun (a : Sign.Output) _ _ => a) LastMessage.valid) g).under
      (Wide.Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) fun e => e.elim).under
      (watch (rosters E Z C) caps) fun e => e.elim).under (toWide F Z C) G.side
    Hop.val M.host M.fin _ (_, _, (_, _), (_, _), _)) (G.again_low κ a K b)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a
    Hop.val G.rightLate.host G.rightLate.fin (A (t, fun i => if i ∈ C then some (dealt F Z t z.1 (zeros Z b) K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F Z t z.1 (zeros Z b) K, fun _ => ⟨0, 0⟩⟩,
        (LastMessage.key κ.below.table.rho κ.below.table.T, unwatched), (κ.below.table, (floor E Z C).mem),
        ((κ.below, (held E Z C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## The tables of a family -/
variable (g : (z : Joint F Z C) → (stored F Z C).V z)
def ground (κ : Up.Keys engine) : Ground F Z C :=
  ⟨fun z => g (.inr (.inr (.inr (.inl (.inl z))))), fun c => g (.inr (.inr (.inr (.inl (.inr c))))),
    fun z => g (.inr (.inr (.inr (.inr z)))), fun c => g (.inl c), κ,
    (.start, ⟨0, fun _ => .gone, fun _ _ _ => none, fun _ => none⟩), 0, 0⟩
theorem left_fix (κ) : (leftPart F Z C).pull g = (ground g κ).cells := by
  funext z
  rcases z with (z | _) | ⟨⟨i, j⟩, (⟨i', j', m, x⟩ | _ | _) | _ | ⟨i', j', d, x⟩ | _⟩
  · cases z <;> rfl
  · rfl
  · by_cases h : i = i' ∧ j = j' ∧ m ≠ .response
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = spotCell i j (padName m x) := if_pos h
      exact (dif_pos h).trans ((congrArg (readPad m) (Graupel.Mirror.cast_at g e)).trans (if_pos h).symm)
    · have e : place F Z C (.inr ((i, j), .inl (.pad i' j' m x))) = .inl (.inr ((i, j), .inl (.pad i' j' m x))) := if_neg h
      exact (dif_neg h).trans ((Graupel.Mirror.cast_at g e).trans (if_neg h).symm)
  iterate 3 rfl
  · by_cases h : i = i' ∧ j = j'
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' d x))) = spotCell i j (nameOf (.z d) x) := if_pos h
      exact (dif_pos h).trans ((congrArg (fun p : Pads => p.2.2.2 d) (Graupel.Mirror.cast_at g e)).trans (if_pos h).symm)
    · have e : place F Z C (.inr ((i, j), .inr (.pad i' j' d x))) = .inl (.inr ((i, j), .inr (.pad i' j' d x))) := if_neg h
      exact (dif_neg h).trans ((Graupel.Mirror.cast_at g e).trans (if_neg h).symm)
  · rfl
theorem right_fix (κ) : (stored F Z C).fix g = (ground g κ).rightLate := by
  refine (fix_comp (toWide F Z C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F Z C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (watch (rosters E Z C) caps) h) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Wide.Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Wide.Tokens.store caps (rosters E Z C) (links F Z C) 0
        (fun (a : Sign.Output) _ _ => a) LastMessage.valid)) (funext fun z => ?_))) (funext fun e => e.elim)))
      (funext fun e => e.elim))))
  cases z <;> rfl
theorem long_fix (κ) : fixed g (longRows F Z C) true = avg (fixed (ground g κ).low.top (start engine)) fun κ =>
    indB (decide (¬ (rosters E Z C).Short κ κ.table)) :=
  (congrArg (· true) ((fixed_map ..).trans (congrArg _ (Up.fixed_via g (fun z => topCell z) (fun _ v => v) _)))).trans (map_true ..)
/-- Each step of a party keeps the relation, at all tables. -/
def AllKeep : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (G : Ground F Z C) s r x, G.Keeps s r x
/-- The ideal game gives no more than the game on single attempts, but for long rows. -/
theorem mirrors_of_keeps (keeps : AllKeep) : Mirrors := mirrors_of fun _ F Z C A _ few => chance_le F Z C A fun g => by
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [left_fix g κ, right_fix g κ, long_fix g κ]
  exact (ground g κ).late_worth (keeps _ F Z C) few A
end Graupel.Turns.Whole.Mirror

import Graupel.Proof.LastMessage.MirTop
import Graupel.Proof.Resharing.LastMessageLast
import Graupel.Proof.Resharing.TopAll
import Graupel.Statement.Resharing.LastMessage
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel across resharing: the simulation for the count at the last message -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under hashOf val_call)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Reshare.Runs
open Graupel.Mirror (Under)
open Graupel.Proof.Up (first_under fix_comp)
open Graupel.Proof.Two.Up (start)
open Graupel.Mirror (unwatched floor shares Low)
open Graupel.LastMessage (Watched watch)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
attribute [local irreducible] rings
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {a : Players F} {v : Vault L kem.CT} {H : Holding F}
  {d : Deep E C} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L} {s : Watched}

/-! ## The run of the adversary -/
theorem late_move (hands : Hands) (fits : Fits C) (h : g.Late κ k.2 a v H d site w P s) (x : Move (scheme F)) (Φ Φ')
    (dead : ∀ r (a' : Players F) u, Over C a' → Φ (r, a', u) = 0)
    (next : ∀ r f' a' v' H' d' site' w' P' s', g.Late κ f' a' v' H' d' site' w' P' s' →
      Φ (r, a', (k.1, v'), f') ≤ Φ' (r, (k.1, H'), (pk κ, s'), g.up κ d' w')) :
    avg ((g.leftGame .answered κ).host x (a, (k.1, v), k.2)) Φ ≤
      avg ((g.rightLate κ).host x ((k.1, H), (pk κ, s), g.up κ d w)) Φ' := by
  by_cases both : Both F a.trace
  swap; · exact (move_dead (.inl both) x Φ dead).trans_le zero_le
  refine (h.rel.shows h.shows x Φ).trans ((move_le hands fits h.rel x _ (fun r => ⨅ s', ⨅ _ : (H.log.events ⊆ r.2.1.2.log.events ∧
      ∀ e ∈ s'.closed, e ∈ s.closed ∨ Added H r.2.1.2 s e) ∧ g.Follows κ s' r.2.2, Φ' (r.1, r.2.1, (pk κ, s'), r.2.2))
    (fun r a' u o => (congrArg (ite _ · 0) (dead r a' u o)).trans (ite_self 0)) fun r f' a' v' H' d' site' w' P' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun s' ⟨⟨sub, new⟩, fol⟩ => ?_
    refine next _ _ _ _ _ _ _ _ _ _ ⟨h', b, fol.1, fun e m => ?_⟩
    rw [h'.key, ← h.rel.key, ← h'.log]
    exact (new e m).elim (fun m => (h.shown e m).mono (h.rel.log ▸ sub)) (h.added (apart_base both) sub)
  · refine le_of_le_of_eq ?_ (avg_under (g.bare κ).low.watched (toWide F C) g.side x (k.1, H) _ Φ').symm
    refine (avg_under (g.bare κ).low.beneath (toWide F C) g.side x (k.1, H) _ _).trans_le ?_
    exact watched_ge (fun (r : x.Reply × (toWide F C).σ) t => Φ' (r.1, r.2, t)) s _ (layer_adds _ x k.1 H s) ⟨h.tracks, rfl⟩
theorem late_run (hands : Hands) (fits : Fits C) (k : Lasting L kem) (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) :
    ∀ f a v H d site w P s, g.Late κ f a v H d site w P s →
      Hop.val (g.leftGame .answered κ).host (g.leftGame .answered κ).fin p (a, (k, v), f) ≤
      Hop.val (g.rightLate κ).host (g.rightLate κ).fin p ((k, H), (pk κ, s), g.up κ d w) := by
  induction p with
  | ret o => exact fun _ a v H d site w P s h => (val_ret ..).trans_le ((late_last h o).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun _ a v H d site w P s h =>
      (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b _ a v H d site w P s h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun fl a v H d site w P s h => (val_ask ..).trans_le ((late_move (k := (k, fl)) hands fits h x _ _
      (fun r a' u n => run_dead (f r) a' u n) fun r f' a' v' H' d' site' w' P' s' h' =>
        ih r f' a' v' H' d' site' w' P' s' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
variable (g κ)
theorem late_relay (z : Oracle) (Y p u) : Hop.val (Up.beside g.side (g.bare κ).low.watched.host) Y (relay C (.inl z)) ((p, unwatched), u) =
    Y ((g.bare κ).ora z) ((p, unwatched), u) := by
  cases z
  case gate => exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  all_goals exact (val_ask ..).trans ((watched_ask ..).trans ((g.below_ora ..).trans (val_ret ..)))
theorem late_first (Y) : avg (g.rightLate κ).first Y = avg (fixed (g.bare κ).low.top (start engine)) fun κ₁ =>
    avg (unif _) fun a => avg (lasting L kem) fun k =>
      let z := (rosters E C).targets.shared ((setup E C).whole κ₁) a; let t := g.whole κ κ₁
      Y (given F C t z.1 k, (k, ⟨⟨(t, k.1), C.toList.map .corrupt⟩, cores F k.1 t z.1, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2,
        ⟨[], [], []⟩⟩), (pk κ₁, unwatched), g.up κ₁ ⟨(added E C, z.2), []⟩ (floor E (L.t 0) (L.n 0) (bad C 0))) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((g.ops_first κ _).trans ?_)))
  refine congrArg _ (funext fun κ₁ => congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_)))
  refine (val_bind ..).trans ((Graupel.Mirror.law_fixed (H := Up.beside g.side (g.bare κ).low.watched.host) (r := fun e : Empty => e.elim)
    (g := fun e => e.elim) (fun e => e.elim) ..).trans (congrArg _ (funext fun k => ?_)))
  refine (val_bind ..).trans ((g.late_relay κ ..).trans ((val_bind ..).trans ((g.late_relay κ ..).trans ((val_bind ..).trans
    ((g.late_relay κ ..).trans ((val_bind ..).trans ?_))))))
  exact (val_call (Up.beside g.side (g.bare κ).low.watched.host) (Sum.inl (Wide.Call.pass (.add 0))) ..).trans
    ((watched_ask ..).trans ((g.below_add ..).trans (val_pure ..)))
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem late_worth (hands : Hands) (fits : Fits C) (A : Adversary F) : (g.leftGame .answered κ).worth A ≤ (g.rightLate κ).worth A +
    avg (fixed (g.bare κ).low.top (start engine)) fun κ => indB (decide (¬ (rosters E C).Short κ κ.table)) := by
  refine (g.left_first κ _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (g.late_first κ _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ₀ m => ?_
  by_cases short : (rosters E C).Short κ₀.below κ₀.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => run_one ..).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun k _ => ?_)
  have e : given F C κ₀.table ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 k =
      given F C κ₀.table (shares (L.t 0) κ₀ a) k := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [given, issued, cores]
    split_ifs with c u
    · have : ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 s.2 = shares (L.t 0) κ₀ a s.2 :=
        if_pos ((if_pos rfl : kept C 0 = _).ge ((bad_iff (p := 0)).2 (by rwa [show s = (0, s.2) from Prod.ext c rfl] at u)))
      rw [this]
    all_goals rfl
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have idle (s st) (m : st ∈ (cores F k.1 κ₀.table (shares (L.t 0) κ₀ a) s).held) (r) : st.run r = .idle := by
    simp only [cores] at m
    split_ifs at m <;> cases m
    rfl
  have run := late_run hands fits k (A (given F C κ₀.table (shares (L.t 0) κ₀ a) k)) _ _ _ _ _ _ _ _ unwatched
    ⟨g.rel_first κ₀ a k short, ⟨fun s st m r _ _ _ _ _ _ u => (nomatch (idle s st m r).symm.trans u),
      fun s st m r _ _ _ _ u => (nomatch (idle s st m r).symm.trans u), fun _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim⟩, tracks_start .., nofun⟩
  dsimp only
  rw [g.keyGen_table κ m, e]
  exact le_of_eq_of_le (congrArg (fun c : (z : Side L kem.CT) → z.Ans =>
    let M := (sorted F C .answered).fix c
    Hop.val M.host M.fin _ _) (g.cells_keys κ κ₀.below)) run
end Tables

/-! ## One family of tables for both games -/
variable (F C)
/-- The game on single attempts, won by any valid signature. -/
abbrev blindGame := Wide.game (rosters E C) (links F C) caps (2 ^ 32) (fun a _ _ => a) valid
/-- All layers over the store and its table of streams. -/
def storedLate : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (toWide F C).comp ((watch (rosters E C) caps).comp ((Reductions.control (rosters E C) (links F C) caps Sign.Output).comp
    ((store caps (rosters E C) (links F C) (2 ^ 32) (fun a _ _ => a) valid).comp (streams' (setup E C) true))))
theorem late_ge (A : Adversary F) : (storedLate F C).chance A ≤ (blindGame F C).chance (LastMessage.watched F C A) := by
  rw [storedLate, chance_comp, chance_comp, chance_comp, chance_comp, blindGame,
    Wide.game, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)
def latePart : Up.Part (storedLate F C) (stored F C).ν :=
  ⟨fun | .inl z => .inl z | .inr (.inl e) => e.elim | .inr (.inr z) => .inr z,
    fun | .inl _ => id | .inr (.inl e) => e.elim | .inr (.inr _) => id,
    by rintro (a | a | a) (b | b | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl),
    fun | .inl _ => PMF.map_id _ | .inr (.inl e) => e.elim | .inr (.inr _) => PMF.map_id _⟩
variable {F C}
theorem late_fix (g : (z : Joint F C) → (stored F C).V z) (κ) :
    (storedLate F C).fix ((latePart F C).pull g) = (tables g).rightLate κ := by
  refine (fix_comp (toWide F C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (watch (rosters E C) caps) h) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E C) (links F C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E C) (links F C) (2 ^ 32)
        (fun (a : Sign.Output) _ _ => a) valid)) (funext fun z => ?_))) (funext fun e => e.elim)))
      (funext fun e => e.elim))))
  cases z <;> rfl
/-- The ideal game gives no more than the game on single attempts, but for long rows. -/
theorem late_mirrors (sorted : Sorted) (hands : Hands) (fits : Fits C) (A : Adversary F) :
    (ideal F C .answered).chance A ≤ (blindGame F C).chance (LastMessage.watched F C A) + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F C
  refine (sorted E L kem F C .answered A fits).trans ((Up.compare (leftPart F C .answered) (latePart F C) A A (longRows F C)
    fun g => ?_).trans (add_le_add (late_ge F C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F C))))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (start engine)).support_nonempty
  rw [left_fix g κ, late_fix g κ, long_fix g κ]
  exact (tables g).late_worth κ hands fits A
end Graupel.Reshare.Mirror

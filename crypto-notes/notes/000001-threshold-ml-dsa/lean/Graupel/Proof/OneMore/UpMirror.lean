import Graupel.Proof.LastMessage.MirTop
import Graupel.Proof.OneMore.Plan
open Common.Hop Graupel.OneMore Graupel.Proof Graupel.Reductions
/-! # Graupel: the simulation for the packed list -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Watched Tracks waveOf watch)
open Graupel.OneMore (More counting finished present unpack)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}

namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
/-- The games below the layer, with the last step that asks only for an output. -/
def presentOn (R : Two.Up.Held.Rosters S) (N : Wide.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :
    Up.Fix (Two.Up.Given S) (Wide.Call.Reply (C := C) (S := S)) Sign.Output :=
  let B := beneathOn R N H stream g Up.Held.forging
  ⟨B.σ, B.first, B.host, (beneathOn R N H stream g present).fin⟩
theorem present_fin (w : Floor C S) (o) (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Rename.Matched G.reads) :
    (presentOn G.R G.N G.H G.stream G.cells).fin o (G.up w) = PMF.pure o.isSome true := by
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (val_pure ..) ((Up.fin_on ..).trans ?_))))))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
end Low
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {s : Watched} {w : Under E T N C}

/-- Each attempt that the record holds as finished counts as answered. -/
theorem Late.counted (h : G.Late c l H s w) (apart : Apart F l) {f : Forgery types}
    (origin : f.origin = ⟨G.table.pk, committee T N⟩) (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) :
    (finished G.low.R s (G.mu f.msg)).ncard ≤ answered F T N c.log f.origin f.msg := by
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨e, m, mu, d, md, rid, rfl, mem, all⟩
  have named {j run hd S msg a v k k' n} (ev : Event.step (S := scheme F T N) j run (.inl (.sign ⟨hd, S, msg, a⟩))
      (Output.openers v k k') n ∈ c.log.events) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, u⟩)
  rw [h.tracks.opened] at m
  obtain ⟨⟨j, W⟩, hj, rfl⟩ := List.mem_map.1 m
  obtain ⟨t, msg, run, o, k, ev, mu', b, -⟩ := h.rel.logged _ hj
  obtain rfl := named ev (mu'.symm.trans mu)
  obtain ⟨value, W', m', wave, mem'⟩ := h.tracks.closed d md
  obtain ⟨t', -, -, -, -, -, -, b', takes⟩ := h.rel.logged _ m'
  have task : W.task = d.2.1.task := by
    rw [wave] at rid ⊢
    obtain ⟨⟨L, coin, p⟩, -, p₁, p₂, p₃⟩ := b; obtain ⟨⟨L', coin', q⟩, -, q₁, q₂, q₃⟩ := b'
    have := apart _ p₂ _ q₂ (HashInput.blocks.inj (apart _ p₃ _ q₃ rid.symm)).1
    dsimp only at p q this
    rw [p, q] at this
    exact congrArg Wide.Fixed.task (p.trans ((batch_inj apart p₁ q₁ this).trans q.symm))
  have set : d.2.1.task.set = t'.signers := by rw [wave]; exact congrArg Wide.Task.set b'.task
  have own : d.2.1.mu = G.mu f.msg := by
    obtain ⟨_, msg', _, _, _, _, u, v, -⟩ := h.shown _ (all j (task ▸ h.tracks.logged _ hj))
    rw [show d.2.1.rid = W.rid (links F T N C) from rid] at u
    rw [← v, h.began.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev u _ mem (wave ▸ mem')]
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.2.1.task.set, f.msg, .inr (d.2.1.rid, d.2.1.tries)⟩
  have did (j : Party) (mem : j ∈ d.2.1.task.set) (hon : j ∉ C) :
      Finished F T N c.log (viewOf F d.2.1, d.2.2.1, d.2.2.2.1) j r := by
    obtain ⟨run, msg, k, k', z, z', u, v, x, y⟩ := h.shown _ (all j (mem_sdiff.2 ⟨mem, hon⟩))
    obtain rfl := named u (v.trans own)
    exact ⟨⟨_, value⟩, run, z, z', ⟨_, _, u⟩, ⟨_, _, _, u, List.mem_singleton_self _⟩, x, y⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest c.log f.origin j :=
    fun z => z.2 ⟨j, rfl, (h.rel.corrupt j).2 mem, fun y => y.1⟩
  refine ⟨(viewOf F d.2.1, d.2.2.1, d.2.2.2.1), r, d.2.1.tries, origin.symm, rfl, congrArg (fun x => Sum.inr (x, d.2.1.tries)) rid,
    value, ?_, fun j mem hon => did j mem fun z => bad j z hon⟩
  unfold Model.Enough
  refine le_trans (b := #t'.signers) (by rw [origin]; exact takes.1) (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
  · rw [origin]; exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
  · by_cases z : j ∈ C
    exacts [.inr (bad j z), .inl (did j (set ▸ mem) z)]

/-! ## The last step -/
variable (G) in
def finMore (f : Forgery types) (s : Config (scheme F T N) × Seen E) : ℝ≥0∞ := ((OneMore.ideal F T N C true).fix G.cells).fin f s
variable (F T N C) in
def moreOn (stream side g) := ((Low.presentOn (rosters E T N C) (links F T N C) 0 stream g).under
  (counting (rosters E T N C) caps) fun e => e.elim).under (toWide F T N C) side
variable (G) in
def finRight (f : Forgery types) (s : G.rightLate.σ) : ℝ≥0∞ := (moreOn F T N C G.stream G.side G.low.cells).fin f s
def WinsMore (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  More F T N c.log f ∧ Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem more_fin (f : Forgery types) : G.finMore f (c, l) = PMF.pure (decide (G.WinsMore c l f)) true := by
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
theorem more_last (d : G.Dealt) (h : G.Late c l H s w) (f : Forgery types) (light : weight f.sig.h ≤ 55) :
    G.finMore f (c, l) ≤ G.finRight f (H, (G.pk, s), G.low.up w) := by
  rw [more_fin]
  by_cases win : G.WinsMore c l f
  swap
  · simp [win]
  obtain ⟨⟨prot, long⟩, apart, strict⟩ := win
  have origin := h.rel.origin (f := f) prot
  rw [h.rel.pub] at strict
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ?_))
  rw [if_pos light]
  refine (gives_mu G.pk f.msg _ _ _ _).trans ((val_pure ..).trans ?_)
  refine (congrArg ((Low.presentOn G.low.R G.low.N G.low.H G.low.stream G.low.cells).fin · _)
    (if_pos ((h.counted apart origin strict).trans_lt long))).trans ((G.low.present_fin w _
    (fun x a y b => no_clash apart (h.rel.global.inputs x a) (h.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.rel.opened_le apart⟩ nofun).trans ?_)
  simp
theorem more_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.finMore p (c, l) = 0 := by
  induction p with
  | ret a => exact fun c l u => (val_ret ..).trans ((more_fin a).trans (by simp [show ¬ G.WinsMore c l a from fun v => u v.2.1]))
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem more_run (d : G.Dealt) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types))
    (light : Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) p) : ∀ c l H s w, G.Late c l H s w →
    Hop.val G.leftGame.host G.finMore p (c, l) ≤ Hop.val G.rightLate.host G.finRight p (H, (G.pk, s), G.low.up w) := by
  induction p with
  | ret a => exact fun c l H s w h => (val_ret ..).trans_le ((more_last d h a light).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H s w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (light b) c l H s w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H s w h => (val_ask ..).trans_le ((late_move d.sound h x _ _ (fun r c' l' v => more_dead (k r) c' l' v)
      fun r c' l' H' s' w' h' => ih r (light r) c' l' H' s' w' h').trans_eq (val_ask ..).symm)
variable (G)
theorem more_eq (A) : ((OneMore.ideal F T N C true).fix G.cells).worth A =
    avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finMore (A y.1) y.2 := worth_last ..
theorem right_eq (A) : (moreOn F T N C G.stream G.side G.low.cells).worth A =
    avg G.rightLate.first fun y => Hop.val G.rightLate.host G.finRight (A y.1) y.2 := rfl
theorem more_worth (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types))
    (light : ∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A x)) :
    (avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finMore (A y.1) y.2) ≤
      (avg G.rightLate.first fun y => Hop.val G.rightLate.host G.finRight (A y.1) y.2) +
      avg (fixed G.low.top (start engine)) fun κ => indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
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
  have k := more_run d (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none)) (light _)
    _ _ _ _ _ (G.late_start κ a K)
  have t := G.keyGen_table m
  have fm : G.finMore = (G.again κ a K).finMore := by
    funext f s; rw [finMore, finMore, G.again_cells κ a K]
  have sw (φ : Forgery types → Config (scheme F T N) × Seen E → ℝ≥0∞) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types))
      (s : Config (scheme F T N) × Seen E) : Hop.val G.leftGame.host φ p s = Hop.val (G.again κ a K).leftGame.host φ p s :=
    congrArg (fun g => Hop.val ((ideal F T N .opened C true).fix g).host φ p s) (G.again_cells κ a K).symm
  rw [fm]
  refine le_of_eq_of_le (sw _ _ _) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := ((Low.blindOn (rosters E T N C) (links F T N C) 0 G.stream g).under
      (watch (rosters E T N C) caps) fun e => e.elim).under (toWide F T N C) G.side
    Hop.val M.host (fun f (s : M.σ) => (moreOn F T N C G.stream G.side g).fin f s) _ (_, _, (_, _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightLate.host G.finRight (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, (LastMessage.key κ.below.table.rho κ.below.table.T, unwatched),
        (κ.below.table, (floor E T N C).mem),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
variable (F T N C)
def storedMore : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((counting (rosters E T N C) caps).comp
    ((Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output).comp
      ((store caps (rosters E T N C) (links F T N C) 0 (fun a _ _ => a) present).comp (streams' (setup E T N C) true))))
theorem more_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (storedMore F T N C).chance A ≤ (OneMore.wideGame F T N C).chance (OneMore.counted F T N C A) := by
  rw [storedMore, chance_comp, chance_comp, chance_comp, chance_comp, OneMore.wideGame,
    Wide.game, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)
def leftPartMore : Up.Part (OneMore.ideal F T N C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
def rightPartMore : Up.Part (storedMore F T N C) (stored F T N C).ν :=
  ⟨fun | .inl z => .inl z | .inr (.inl e) => e.elim | .inr (.inr z) => .inr z,
    fun | .inl _ => id | .inr (.inl e) => e.elim | .inr (.inr _) => id,
    by rintro (a | a | a) (b | b | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl),
    fun | .inl _ => PMF.map_id _ | .inr (.inl e) => e.elim | .inr (.inr _) => PMF.map_id _⟩
variable {F T N C} (g : (z : Joint F T N C) → (stored F T N C).V z)
theorem left_at (κ) (z : Cell) : @Eq z.Ans (reading F T N C z (g (place F T N C z))) ((ground g κ).cells z) :=
  congrFun (left_fix g κ) z
theorem more_left (κ) : (leftPartMore F T N C).pull g = (ground g κ).cells := funext (left_at g κ)
theorem more_fix (κ) : (storedMore F T N C).fix ((rightPartMore F T N C).pull g) =
    Ground.moreOn F T N C (ground g κ).stream (ground g κ).side (ground g κ).low.cells := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (counting (rosters E T N C) caps) h) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E T N C) (links F T N C) 0
        (fun (a : Sign.Output) _ _ => a) present)) (funext fun z => ?_))) (funext fun e => e.elim)))
      (funext fun e => e.elim))))
  cases z <;> rfl
end Graupel.Mirror
namespace Graupel.OneMore
open Graupel.Mirror Common
theorem mirrors : Mirrors := fun _ F T N C A _ _ _ light => by
  have := countable_joint F T N C
  refine (Up.compare (leftPartMore F T N C) (rightPartMore F T N C) A A (longRows F T N C) fun g => ?_).trans
    (add_le_add (more_ge F T N C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [more_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((ideal F T N C true).fix h).worth A) (more_left g κ)).trans_le
    (((ground g κ).more_eq A).trans_le (((ground g κ).more_worth A light).trans_eq
      (congrArg (· + _) ((ground g κ).right_eq A).symm)))
end Graupel.OneMore

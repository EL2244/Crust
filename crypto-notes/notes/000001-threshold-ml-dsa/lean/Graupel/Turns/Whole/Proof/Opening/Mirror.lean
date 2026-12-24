import Graupel.Proof.LastMessage.MirTop
import Graupel.Turns.Whole.Proof.MirTop
import Graupel.Turns.Whole.Proof.Opening.Plan
open Common.Hop Graupel.Proof Graupel.Reductions
/-! Graupel with tokens, the count at the opening: the simulation from its steps. -/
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
open Graupel.Mirror (yields_then yields_loop fixed_inl)
open Graupel.Proof.Up (first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)

/-! ## The games -/
namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
def beneathOn (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) (v : Up.Held.Ends E Sign.Output) :=
  (((streams' S true).fix stream).under (Wide.Tokens.store C R N H (fun (a : Sign.Output) _ _ => a) v) g).under
    (Wide.Tokens.control R N C Sign.Output) fun e => e.elim
/-- The games below the layer, with the last step that reads the list of values μ. -/
def listedOn (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :
    Up.Fix (Two.Up.Given S) (Wide.Tokens.Call.Reply (C := C) (S := S)) Sign.Output :=
  let B := beneathOn R N H stream g LastMessage.valid
  ⟨B.σ, B.first, B.host, (beneathOn R N H stream g Up.Held.forging).fin⟩
def listed := listedOn G.R G.N G.H G.stream G.cells
theorem listed_fin (w : Floor C S) (o) (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Tokens.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.Tokens.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) : G.listed.fin o (G.up w) =
      PMF.pure (Sign.forgesOf (hashOf G.top) G.keys.table.pk o (Wide.Tokens.signedMus G.R w.mem.log)) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.Tokens.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  have value (pk mus) : fixed G.top (Up.Held.forging o pk mus) = .pure (Sign.forgesOf (hashOf G.top) pk o mus) := by
    have hash (y) : Yields (fixed G.top : Prog _ _ Bool → _) (Up.hashing call y) (hashOf G.top y) := fun _ => rfl
    refine Yields.fixed ?_
    cases o
    exacts [.pure _, (Sign.yields_verify hash _ _ _).bind (yields_then (Sign.yields_digest hash _ _) _)]
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (value ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
end Low
namespace Ground
variable (G : Ground F Z C)
/-- The ideal game for this count differs from the other in its last step alone. -/
def finEarly (f : Forgery types) (s : Config (scheme F Z) × Seen E) : ℝ≥0∞ :=
  ((Whole.Opening.ideal F Z C true).fix G.cells).fin f s
def rightEarly := G.low.listed.under (toWide F Z C) G.side
variable {G} {c : Config (scheme F Z)} {l : Seen E} {H : Holding F Z} {w : Under E Z C}

/-! ## The last step -/
/-- No request for the message was approved by its honest signers and opened by its crew. -/
def _root_.Graupel.Turns.Whole.Mirror.Unopened (w : Log (scheme F Z)) (f : Forgery types) : Prop := ∀ rid view A,
  (model F Z).New w (fun c r => Approved F Z w rid c r ∧ Whole.Opening.AllOpened F Z w rid view A r.signers r.msg) false 4 f
theorem Rel.unsigned (h : G.Rel c l H w) (none : Z.approvers = false) {f : Forgery types}
    (origin : f.origin = holding Z.toSizes G.table.pk) (new : Unopened c.log f)
    (strict : G.mu f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map G.mu) :
    G.mu f.msg ∉ Wide.Tokens.signedMus (rosters E Z C) w.mem.log := fun m => by
  obtain ⟨e, u, mu⟩ := List.mem_map.1 m
  obtain ⟨m, all⟩ := List.mem_filter.1 u
  let rid := e.2.rid (links F Z C)
  let r : Request types := ⟨holding Z.toSizes G.table.pk, e.2.signers, f.msg, .opening rid e.2.tries⟩
  have member {j} (a : (j, e.2) ∈ w.mem.log) : Whole.Opening.Opened F Z c.log rid
      ((links F Z C).hash (e.2.requestIn (links F Z C))) e.2.task.set r.signers r.msg j ∧
      (j ∈ r.signers → Approved F Z c.log rid j r) := by
    obtain ⟨t, cmd, msg, run, o, k, ev, ask, mu', b, sign, -⟩ := h.logged _ a
    obtain rfl : msg = f.msg := by_contra fun ne => strict (List.mem_map.2
      ⟨msg, List.mem_filter.2 ⟨named_asked ev ask, decide_eq_true ne⟩, mu'.symm.trans mu⟩)
    have set : e.2.task.set = t.signers := congrArg Wide.Tokens.Task.set b.task
    exact ⟨⟨run, cmd, _, o, k, ask, set ▸ ev⟩, fun m => ⟨run, _, .openers .., nofun, .inl ⟨_, rfl⟩, sign m ▸ ev⟩⟩
  have logged (j) (a : j ∈ e.2.task.set) (b : j ∉ C) := member (of_decide_eq_true all j (mem_sdiff.2 ⟨a, b⟩))
  obtain ⟨t, -, -, -, -, -, -, -, -, b, -, takes, inside⟩ := h.logged e m
  have set : e.2.task.set = t.signers := congrArg Wide.Tokens.Task.set b.task
  have did (j) (a : j ∈ r.signers) (b : (model F Z).Honest c.log f.origin j) := And.intro
    ((logged j (set ▸ inside.resolve_left (by simp [none]) a) (h.honest b)).2 a)
    (show Whole.Opening.AllOpened F Z c.log rid _ _ r.signers r.msg from
      ⟨⟨e.1, (member m).1⟩, fun i a b => (logged i a (mt (h.corrupt i).2 b)).1⟩)
  exact new rid _ _ f.origin .first ⟨r, ⟨origin.symm, rfl⟩, enough_of origin takes did, did, nofun⟩
def WinsEarly (G : Ground F Z C) (c : Config (scheme F Z)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := muOf (hashOf G.low.top) c.log.pub.pk
  (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
    (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unopened c.log f) ∧
  Apart F l ∧ μ f.msg ∉ ((named F Z c.log).filter (· ≠ f.msg)).map μ
theorem early_fin (f : Forgery types) : G.finEarly f (c, l) = PMF.pure (decide (G.WinsEarly c l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Sum.inl (Graupel.Oracle.H y))) (hashOf G.low.top y) :=
    fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Sum.inl (Graupel.Oracle.H y))))
    (hashOf G.low.top y) := fun _ => rfl
  have test : fixed G.cells ((Whole.Opening.goal F Z f c).via fun z => call (Sum.inl z)) = .pure
      (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ Common.weight f.sig.h ≤ 55) ∧
        (model F Z).Protects c.log (strictAt 4) f.origin) ∧ Unopened c.log f) :=
    (fixed_inl ..).trans (Yields.fixed (yields_then (yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _) _))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed (((Yields.of_fixed test).map _).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
/-- A forgery that wins the ideal game wins the game below. -/
theorem early_last (none : Z.approvers = false) (d : G.Dealt) (h : G.Rel c l H w) (f : Forgery types) :
    G.finEarly f (c, l) ≤ G.rightEarly.fin f (H, G.low.up w) := by
  rw [early_fin]
  by_cases win : G.WinsEarly c l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.origin prot
  rw [h.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ((G.low.listed_fin w _
    (fun x a y b => no_clash apart (h.global.inputs x a) (h.global.inputs y b)) ⟨d.short, d.lists.le, h.opened_le apart⟩ nofun).trans ?_)))
  rw [if_pos light]
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig))
      (Wide.Tokens.signedMus G.low.R w.mem.log) = true := decide_eq_true ⟨valid, h.unsigned none origin new strict⟩
  rw [yes]
  simp

/-! ## The run of the adversary -/
theorem early_dead (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.finEarly p (c, l) = 0 := by
  induction p with
  | ret a => exact fun c l u => (val_ret ..).trans ((early_fin a).trans (by simp [show ¬ G.WinsEarly c l a from fun v => u v.2.1]))
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem early_run (keeps : ∀ s r x, G.Keeps s r x) (none : Z.approvers = false) (d : G.Dealt)
    (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) : ∀ c l H w, G.Rel c l H w →
    Hop.val G.leftGame.host G.finEarly p (c, l) ≤ Hop.val G.rightEarly.host G.rightEarly.fin p (H, G.low.up w) := by
  induction p with
  | ret a => exact fun c l H w h => (val_ret ..).trans_le ((early_last none d h a).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l H w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H w h => (val_ask ..).trans_le ((move_le keeps d.sound h x _ _ (fun r c' l' v => early_dead (k r) c' l' v)
      fun r c' l' H' w' h' => ih r c' l' H' w' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
variable (G)
theorem early_relay (z : Oracle) (Y u) : Hop.val (Up.beside G.side G.low.listed.host) Y (relay Z C z) u = Y (G.ora z) u :=
  val_relay z Y u
theorem right_first (Y) : avg G.rightEarly.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K => avg (unif (Fin Z.f → Vec 5 Fq)) fun b =>
      let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.dealer (.expandA κ.table.rho), G.dealer (.halvesSk κ.table.seed),
        G.dealer (.halvesOk κ.table.seed)⟩
      let s := dealt F Z t z.1 (zeros Z b) K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        (κ.table, (floor E Z C).mem), ((κ, (held E Z C, z.2), []), fun _ => .new, fun _ => none), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((G.early_relay ..).trans ((val_bind ..).trans ((G.early_relay ..).trans ((val_bind ..).trans
    ((G.early_relay ..).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  refine (val_sample ..).trans (congrArg _ (funext fun b => (val_bind ..).trans ?_))
  exact (val_call (Up.beside G.side G.low.listed.host) (Sum.inl (Wide.Tokens.Call.pass (.add 0))) ..).trans
    ((G.below_add ..).trans (val_pure ..))
theorem early_eq (A) : ((Whole.Opening.ideal F Z C true).fix G.cells).worth A =
    avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finEarly (A y.1) y.2 := Graupel.Mirror.Ground.worth_last ..
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem early_worth (keeps : ∀ (G : Ground F Z C) s r x, G.Keeps s r x) (none : Z.approvers = false) (few : #C ≤ Z.f)
    (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    (avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finEarly (A y.1) y.2) ≤ G.rightEarly.worth A +
      avg (fixed G.low.top (start engine)) fun κ => indB (decide (¬ (rosters E Z C).Short κ κ.table)) := by
  refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (G.right_first _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E Z C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun b _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  obtain ⟨d, part⟩ := parts_shift few κ
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => (avg_shift d _).trans_le (avg_le_avg fun b _ => ?_))
  have k := early_run (keeps _) none (G.again_dealt short a K b) (A (κ.table, fun i => if i ∈ C then
    some (dealt F Z κ.table (shares Z κ a) (parts Z κ (b + d)) K i) else .none)) _ _ _ _
    (G.rel_first κ a K b fun i => (part b i).1)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g : (c : Cell) → c.Ans => Hop.val ((ideal F Z C true).fix g).host
    (fun f (s : Config (scheme F Z) × Seen E) => ((Whole.Opening.ideal F Z C true).fix g).fin f s) _ _)
    (G.again_cells κ a K b).symm) (k.trans_eq ?_)
  rw [given_eq κ a K b fun i => (part b i).2]
  refine (congrArg (fun g => let M := (Low.listedOn (rosters E Z C) (links F Z C) 0 G.stream g).under (toWide F Z C) G.side
    Hop.val M.host M.fin _ (_, (_, _), (_, _), _)) (G.again_low κ a K b)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a
    Hop.val G.rightEarly.host G.rightEarly.fin (A (t, fun i => if i ∈ C then some (dealt F Z t z.1 (zeros Z b) K i) else .none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F Z t z.1 (zeros Z b) K, fun _ => ⟨0, 0⟩⟩, (κ.below.table, (floor E Z C).mem),
        ((κ.below, (held E Z C, z.2), []), fun _ => .new, fun _ => .none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
variable (F Z C)
/-- All layers over the store and its table of streams. -/
def storedEarly : Game (Given E) (Moves F Z) (Forgery types) :=
  (toWide F Z C).comp ((Wide.Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output).comp
    ((Wide.Tokens.store caps (rosters E Z C) (links F Z C) 0 (fun a _ _ => a) Up.Held.forging).comp (streams' (setup E Z C) true)))
theorem early_ge (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    (storedEarly F Z C).chance A ≤ (Whole.Opening.wideGame F Z C).chance ((toWide F Z C).run A) := by
  rw [storedEarly, chance_comp, chance_comp, chance_comp, Whole.Opening.wideGame, Wide.Tokens.game, chance_comp, composes]
  exact (Hop.Moment.renames.1 ..).symm.trans_le (Wide.Tokens.streamed ..)
def leftPartEarly : Up.Part (Whole.Opening.ideal F Z C true) (stored F Z C).ν :=
  ⟨place F Z C, reading F Z C, place_inj F Z C, place_law F Z C⟩
def rightPartEarly : Up.Part (storedEarly F Z C) (stored F Z C).ν :=
  ⟨fun | .inl z => .inl z | .inr z => .inr (.inr z), fun | .inl _ => id | .inr _ => id,
    by rintro (a | a) (b | b) h <;> cases h <;> rfl, fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _⟩
variable {F Z C} (g : (z : Joint F Z C) → (stored F Z C).V z)
theorem early_left (κ) : (leftPartEarly F Z C).pull g = (ground g κ).cells := funext fun z : Cell => by
  show reading F Z C z (g (place F Z C z)) = _
  exact congrFun (left_fix g κ) z
theorem early_fix (κ) : (storedEarly F Z C).fix ((rightPartEarly F Z C).pull g) = (ground g κ).rightEarly := by
  refine (fix_comp (toWide F Z C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F Z C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Wide.Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Wide.Tokens.store caps (rosters E Z C) (links F Z C) 0
        (fun (a : Sign.Output) _ _ => a) Up.Held.forging)) (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
/-- The ideal game gives no more than the game on single attempts, but for long rows. -/
theorem opening_of_keeps (keeps : AllKeep) : Whole.Opening.Mirrors := fun E F Z C A _ few none => by
  have := countable_joint F Z C
  refine (Up.compare (leftPartEarly F Z C) (rightPartEarly F Z C) A A (longRows F Z C) fun g => ?_).trans
    (add_le_add (early_ge F Z C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F Z C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [early_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((Whole.Opening.ideal F Z C true).fix h).worth A) (early_left g κ)).trans_le
    (((ground g κ).early_eq A).trans_le ((ground g κ).early_worth (keeps E F Z C) none few A))
end Graupel.Turns.Whole.Mirror

import Graupel.Proof.IdealKeygen.Mirrors
import Graupel.Proof.IdealKeygen.Opened.Mus
open Common Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation, first online round: the simulation -/
noncomputable section
namespace Graupel.IdealKeygen.Opened.Mirrored
open Classical Finset Function Common.Threshold Graupel.Mirror Graupel.Mirror.Ground
open Common (Game Layer)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (first_under avg_under fix_comp val_call)
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Two.Up (start)
open Graupel.Tamper (Change Named Short any late mm mb bm play_abs silent waiting changed changed_T rel_changed pure_of_avg only_silent
  early_le' passing given kept under sent val_right val_left left_host under_fix sent_fix withKeys)
open Graupel.IdealKeygen.Mirrored (filled late_ora worth_eq avg_mapped)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

theorem served {D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N : Wide.Links S) {C : Sign.Caps} {H : ℕ}
    (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (store : D → Up.Keys E → Wide.Store S → Wide.Store S)
    (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (B) :
    let K := Whole.store C R N H given forging; let L := Wide.shares R N C H given forging
    let M := keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)
    let M' := twice K Wide.Op.isOra any false (fun d s => (pass d s.1.1, (low d s.1.1, store d s.1.1 s.1.2.1, s.1.2.2), s.2))
      (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> K.first i) (fun c _ s => μ c s.1.1) fun κ s => (cut κ, (κ, s.1.2), s.2)
    play (M'.first ()) M'.host M'.last B = (play (M.first ()) M.host M.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
  play_served (no := any) (Wide.shares R N C H given forging) serving' (fun _ => .new, fun _ => none)
    (fun d s => (pass d s.1, low d s.1, store d s.1 s.2.1, s.2.2)) (Prod.map blank id) (fun c _ s => μ c s.1) (fun κ s => (cut κ, κ, s.2)) B
def storing := twice (kept F T N C) Wide.Op.isOra any false
  (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2))
  (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> (kept F T N C).first i) (fun (c : Choice) _ s => c.low s.1.1)
  fun κ s => (halves κ, (κ, s.1.2), s.2)
open Graupel.Proof.Two.Whole.Routed in
theorem streamed (B) : (streams' (setup E T N C) false).chance ((storing F T N C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run B) := by
  have := left_countable (C := caps) (S := setup E T N C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E T N C)) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := shares F T N C
  have e : play ((storing F T N C).first ()) (storing F T N C).host (storing F T N C).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    served (rosters E T N C) (links F T N C) Change.passes Change.low (Change.store E T N C) Choice.low halves B
  rw [e]
  generalize play (L.first ()) L.host L.last B = P
  have k := served_le g P indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
/-- The view and the state below the layer toWide at the start. -/
abbrev blanked (y : Up.Given (setup E T N C) × (under F T N C).σ) : Up.Given (setup E T N C) × Unit × (under F T N C).σ :=
  (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), y.2.2)
abbrev redrawn (κ : Up.Keys engine) (s : (under F T N C).σ) : (under F T N C).σ :=
  ((below (halves κ) s.1.1, s.1.2), ((κ, s.2.1.1.2), s.2.1.2), s.2.2)
def stored : Game (Given E) (Reply F T N) (Forgery types) := drawn (I'' := Unit) (Tamper.stored F T N C) (onBelow Move.isOracle)
  (refusal F T N) (fun i => Common.right (blanked F T N C <$> (under F T N C).first i) >>= fun y =>
    (fun r => (hide r.1.1, (), none, r.1.2, r.2)) <$> ((silent F T N C).first y.1).serve ((under F T N C).inner Cell.Ans) y.2.2)
  fun (c : Choice) _ s => (fun κ => (halves κ, s.1, filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2)) <$> sample (c.low s.2.2.2.1.1.1)
theorem stored_eq (A : Adversary F T N) : (streams' (setup E T N C) true).chance ((storing F T N C).run ((control F T N C).run ((toWide F T N C).run A))) =
    (stored F T N C).chance A := by
  refine (chance_boxed' (no := any) (kept F T N C) (streams' (setup E T N C) true) (fun b m => b && decide (Rename.Matched m)) (fun _ _ => rfl)
    (fun _ => rfl) (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2)) (Prod.map blank id)
    (fun (c : Choice) _ s => c.low s.1.1) (fun κ s => (halves κ, (κ, s.1.2), s.2)) _).trans ?_
  refine (chance_relayed' (no := any) (no' := any) (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) _
    (Wide.counts_control ..).profile (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => (below b s.1, s.2)) _ _ _ (blanked F T N C) (fun _ => rfl) _).trans ?_
  refine congrArg odds (congrFun ((run_relayed (Tamper.toWide F T N C) _ (onBelow Move.isOracle) (onBelow Wide.Call.isOra) (refusal F T N) any
    (Tamper.profile_passing profile_toWide) (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun a s => ?_) _ _ _ _ _ A).trans (drawn_abs (apart (silent F T N C) (under F T N C))
      (passing_host (silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra _ _ none false profile_toWide id _ _)
      (passing_last (silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra _ _ none false id _ _) (fun i => ?_) (fun d t s => rfl) A)) ())
  · obtain ⟨_ | b, s⟩ := s <;> trivial
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Tamper.serve_widen (under F T N C) Wide.Call.isOra _ false _ _ none
      (.inr (only_silent F T N C _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
variable {F T N C} (G : Ground F T N C)
abbrev upperG := Tamper.left G
abbrev lowerG := Tamper.right G
abbrev leftMove (d : Change) (s : (upperG G).σ) : PMF (Bool × (upperG G).σ) :=
  .pure (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)
/-- The change in the game below, from a state before it. -/
def Moves (mv : Change → (lowerG G).σ → PMF (Bool × (lowerG G).σ)) : Prop := ∀ d H κ z Φ, avg (mv d (H, waiting G κ z)) Φ =
  Φ (d.passes κ, d.holding F T N C H, ((d.low κ).table, (floor E T N C).mem),
    ((d.low κ, (Mirror.held E T N C, d.records E T N C κ z), []), fun _ => .new, fun _ => none), [])
variable {mv : Change → (lowerG G).σ → PMF (Bool × (lowerG G).σ)}
theorem changed_le (move : Moves G mv) (κ : Keys) (a K d q) :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    avg (leftMove G d (κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩, [])) (Tamper.after (upperG G) q) ≤
      avg (mv d (⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩, waiting G κ.below z.2))
        (Tamper.after (lowerG G) q) := by
  intro z
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (move ..).symm)
  by_cases ok : Short (d.moved κ)
  swap; · exact (if_neg (by simpa using ok)).trans_le zero_le
  refine (if_pos (decide_eq_true ok)).trans_le ((val_left ..).trans (le_of_le_of_eq ?_ (if_pos (decide_eq_true ok)).symm))
  have sound : (changed G d κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2
    ⟨_, congrArg (Option.map (d.share C (ringElement κ.ok) j)) (if_pos ⟨rfl, rfl, a, b⟩)⟩, Ground.held_e.2,
    (changed_T G d κ a K).symm ▸ Tamper.Short.low T N C (κ := d.low κ.below) ok⟩
  have cells : (changed G d κ a K).cells = G.cells := by funext z; rcases z with z | ⟨_, z⟩ <;> cases z <;> rfl
  have low : (changed G d κ a K).low.cells = G.low.cells := by funext z; cases z <;> rfl
  refine le_of_eq_of_le (congrArg (fun g => val ((Graupel.ideal F T N .opened C true).fix g).host
    ((Graupel.ideal F T N .opened C true).fix g).fin _ _) cells.symm) ((Ground.run_le sound q _ _ _ _ (rel_changed G d κ a K)).trans_eq ?_)
  refine (congrArg (fun g => let M := ((((streams' (setup E T N C) true).fix G.stream).under (kept F T N C) g).under
    (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) fun e => e.elim).under (Graupel.toWide F T N C) G.side
    val M.host M.fin _ (_, (_, _), (_, _), _)) low).trans ?_
  exact val_right G ..
theorem left_ora (z s) : (upperG G).host (.oracle z) s = .pure (G.ora z, s) :=
  (left_host G _ s.1 s.2).trans ((congrArg _ (Up.host_on ..)).trans (PMF.pure_map ..))
theorem right_ora (z s) : (lowerG G).host (.oracle z) s = .pure (G.ora z, s) :=
  pure_of_avg fun _ => (avg_under ..).trans ((val_map _ _ (relay T N C z) (·, s.1) _).trans (Ground.val_relay ..))
theorem drawn_le (move : Moves G mv) (κ : Keys) (a K g H) :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    (∀ d : Change, d.config F T N C κ g = d.config F T N C κ ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩) →
    (∀ d : Change, d.holding F T N C H = d.holding F T N C ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩) → ∀ q,
    let M := (upperG G).late Move.isOracle (Tamper.refusal F T N) (leftMove G); let M' := (lowerG G).late Move.isOracle (Tamper.refusal F T N) mv
    val M.host M.fin q (none, κ, g, []) ≤ val M'.host M'.fin q (none, H, waiting G κ.below z.2) := by
  intro z e e' q
  refine early_le' Move.isOracle (Tamper.refusal F T N) (M := upperG G) (M' := lowerG G)
    (fun s u => s = (κ, g, []) ∧ u = (H, waiting G κ.below z.2)) (fun x s u hx h => ?_) (fun d s u q h => ?_) _ ⟨rfl, rfl⟩
  · rcases x with y | _ | _ | _ <;> try cases hx
    exact ⟨G.ora y, left_ora G y _, right_ora G y _⟩
  · obtain ⟨rfl, rfl⟩ := h
    refine le_of_eq_of_le (congrArg (fun c => avg (PMF.pure (decide (Short (d.moved κ)), κ, c, [])) (Tamper.after (upperG G) q)) (e d))
      ((changed_le G move κ a K d q).trans_eq ((move ..).trans (Eq.trans ?_ (move d H κ.below z.2 _).symm)))
    exact congrArg (fun h => Tamper.after (lowerG G) q (_, h, _)) (e' d).symm
theorem ahead_le (move : Moves G mv) (κ : Keys) (a K t) (ht : t = fill 0 κ.table) (p p') (hp : p = p') :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a; let w := waiting G κ.below z.2
    before ((upperG G).late Move.isOracle (Tamper.refusal F T N) (leftMove G)) (onBelow Move.isOracle) (refusal F T N)
      (fun (c : Choice) _ s => (c.draw s.2.1).map fun κ => (bodies κ, s.1, κ, fillConfig F T N (bodies κ) s.2.2.1, s.2.2.2)) p ()
      (none, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩, []) ≤
    before ((lowerG G).late Move.isOracle (Tamper.refusal F T N) mv) (onBelow Move.isOracle) (refusal F T N)
      (fun (c : Choice) _ s => (c.low s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2)) p' ()
      (none, ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, (blank w.1.1, w.1.2), w.2) := by
  intro z w
  subst ht hp
  set t := fill 0 κ.table
  refine before_all _ _ (fun _ => rfl) (fun x X Y hx le => ?_) (fun c q => ?_) p
  · rcases x with (y | _ | _ | _) | _ <;> try cases hx
    exact (late_ora rfl (left_ora G y _) X).trans_le ((le _).trans_eq (late_ora rfl (right_ora G y _) Y).symm)
  refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq (avg_le_avg fun k m => ?_) ((Hyb.avg_map ..).trans (Hyb.avg_map ..)).symm)
  obtain ⟨Γ, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b', -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact drawn_le G move { κ with table := fill (b, b') κ.table, Γ, sk := (κ.sk.1, v) } a K
    (fillConfig F T N (b, b') ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩)
    (filled F T N (b, b') ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩) (fun _ => rfl) (fun _ => rfl) (q (b, b'))
theorem ideal_fix (A : Adversary F T N) : ((ideal F T N C true).fix G.cells).worth A = avg (upperG G).first fun y =>
    before ((upperG G).late Move.isOracle (Tamper.refusal F T N) (leftMove G)) (onBelow Move.isOracle) (refusal F T N)
      (fun (c : Choice) _ s => (c.draw s.2.1).map fun κ => (bodies κ, s.1, κ, fillConfig F T N (bodies κ) s.2.2.1, s.2.2.2))
      (A (hide y.1)) () (none, y.2) :=
  worth_mapped (Γ := withKeys F T N C) (M := upperG G) (no := refusal F T N) rfl (φ := fun y => (hide y.1, (), y.2)) rfl
    (fun d s => (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)) (fun y => (hide y.1, (), y.2))
    (fun (c : Choice) _ s => c.draw s.1) (fun κ s => (bodies κ, κ, fillConfig F T N (bodies κ) s.2.1, s.2.2)) .rfl .rfl .rfl .rfl A
variable (g : (z : Joint F T N C) → (Graupel.stored F T N C).V z) (κ₀ : Up.Keys engine)
omit G in
theorem late_fix : Game.fix (Tamper.stored F T N C) g =
    (lowerG (ground g κ₀)).late Move.isOracle (Tamper.refusal F T N) fun d s => fixed g (raise (sent F T N C d s)) := by
  refine (Tamper.fix_late ((silent F T N C).comp (under F T N C)) Move.isOracle (Tamper.refusal F T N) (sent F T N C) g).trans ?_
  have same {M M' : Up.Fix (Given E) (Graupel.Moves F T N) (Forgery types)} (e : M = M') {mv mv'} (h : HEq mv mv') :
    M.late (D := Change) Move.isOracle (Tamper.refusal F T N) mv = M'.late Move.isOracle (Tamper.refusal F T N) mv' := by subst e; cases h; rfl
  exact same ((fix_comp (silent F T N C) (under F T N C) g).trans
    (congrArg (fun X => Up.Fix.under X (silent F T N C) _) (under_fix g κ₀))) .rfl
omit G in
theorem first_blank (Φ) : avg (fixed (fun z => g (.inr z)) (raise (blanked F T N C <$> (under F T N C).first ()))) Φ =
    avg (ground g κ₀).low.beneath.first fun y => Φ (blanked F T N C y) :=
  avg_mapped (under F T N C) _ (under_fix g κ₀) (blanked F T N C) (blanked F T N C) .rfl Φ
omit G in
theorem stored_fix (A : Adversary F T N) : let G := ground g κ₀
    ((stored F T N C).fix g).worth A = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a => avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a; let w := waiting G κ z.2
      let t := Table.above ⟨bare κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      before ((lowerG G).late Move.isOracle (Tamper.refusal F T N) fun d s => fixed g (raise (sent F T N C d s))) (onBelow Move.isOracle) (refusal F T N)
        (fun (c : Choice) _ s => (c.low s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2))
        (A (hide (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))) ()
        (none, ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, (blank w.1.1, w.1.2), w.2) := by
  intro G
  refine (congrArg (Up.Fix.worth · A) (fix_drawn (Tamper.stored F T N C) _ _ _ _ g)).trans ((worth_eq (late_fix g κ₀) .rfl .rfl A).trans ?_)
  refine (avg_first (under F T N C) g (under_fix g κ₀) (β := Up.Given (setup E T N C) × Unit × (under F T N C).σ)
    (δ := Given E × Unit × Option Bool × Holding F T N × (under F T N C).σ) _ (fun y => (silent F T N C).first y.1) (·.2.2)
    (fun _ r => (hide r.1.1, (), none, r.1.2, r.2)) (·.2.2) (fun _ r => (hide r.1.1, (), none, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (first_blank g κ₀ _).trans ((first_under ..).trans ((G.ops_first _).trans ?_))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((Ground.val_relay ..).trans ((val_bind ..).trans ((Ground.val_relay ..).trans
    ((val_bind ..).trans ((Ground.val_relay ..).trans ?_)))))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => val_pure ..)))
omit G in
theorem fixed_le (A : Adversary F T N) : ((ideal F T N C true).fix (ground g κ₀).cells).worth A ≤ ((stored F T N C).fix g).worth A := by
  let G := ground g κ₀
  refine ((ideal_fix G A).trans (Tamper.left_first G _)).trans_le (le_of_le_of_eq ?_ (stored_fix g κ₀ A).symm)
  rw [← G.keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => avg_le_avg fun K _ => ?_
  have t : Table.above ⟨bare κ.below.table.toPublic, G.ora (.expandA κ.table.ρ), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩ =
    fill 0 κ.table := congrArg (fill 0) (G.keyGen_table m)
  have e : hide (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (Mirror.shares T κ a) K i) else none) = hide (fill 0 κ.table, fun i =>
      if i ∈ C then some (dealt (E := E) F T N (fill 0 κ.table) ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none) := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases u : i ∈ C
    · refine (congrArg (Option.map _) (if_pos u)).trans (Eq.trans ?_ (congrArg (Option.map _) (if_pos u)).symm)
      exact congrArg (fun x : RQ => some (fillState 0 { dealt F T N κ.table (fun _ => x) K i with secrets.handle := 0 })) (if_pos u).symm
    · exact (congrArg (Option.map _) (if_neg u)).trans (congrArg (Option.map _) (if_neg u)).symm
  exact ahead_le G (mv := fun d s => fixed g (raise (sent F T N C d s))) (sent_fix g κ₀) κ a K _ t _ _ (congrArg A (e.trans (congrArg (fun t : Table =>
    hide (t, fun i => if i ∈ C then some (dealt (E := E) F T N t ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i)
      else none)) t.symm)))
end Graupel.IdealKeygen.Opened.Mirrored
namespace Graupel.IdealKeygen.Opened
open Graupel.Mirror Graupel.Proof.Two
theorem mirrors {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) : (ideal F T N C true).chance A ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((control F T N C).run ((toWide F T N C).run A))) := by
  have := countable_joint F T N C
  refine le_trans ?_ ((Mirrored.stored_eq F T N C A).symm.trans_le ((Moment.renames.1 ..).symm.trans_le (Mirrored.streamed F T N C _)))
  refine Up.compare' (ν := (Graupel.stored F T N C).ν) (Γ := ideal F T N C true)
    ⟨place F T N C, Graupel.reading F T N C, place_inj F T N C, place_law F T N C⟩ (.self (Mirrored.stored F T N C)) A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Up.start engine)).support_nonempty
  have a := Mirrored.fixed_le g κ A
  rw [← left_fix g κ] at a
  exact a
theorem upper : Upper := fun _ F T N C A _ _ _ v M gains sends => by
  have a := random_le F T N C A
  have b := mus F T N C A v M gains sends
  have c := mirrors F T N C A
  generalize (1 / 2 ^ 257 : ℝ) = e at a ⊢
  linarith
end Graupel.IdealKeygen.Opened

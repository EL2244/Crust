import Graupel.Proof.IdealKeygen.Resharing.Mirror
import Graupel.Proof.IdealKeygen.Strong.Mirrors
import Graupel.Reshare.Strong.Proof.Plan
open Common Common.Hop Graupel.Proof Graupel.LastMessage
/-! # Graupel across resharing after the ideal key generation, by points: the simulation in three phases -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common.Threshold Graupel.Reshare.Mirror
open Common (Game Layer)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (first_under avg_under fix_comp val_call)
open Graupel.Tamper (Change Short any late mm mb bm passing Only upto pure_of_avg host_of_eq)
open Graupel.Tamper.Strong.Mirrored (listing_ask)
open Graupel.IdealKeygen (Choice fill drawn before blank bare halves bodies)
open Graupel.Reshare.Out (cell)
open Graupel.Reshare.AfterKeygen (Rings Tail Player Held store silent held refused refusal view title shares scene tested whole tail
  ahead heard fixed_whole)
open Graupel.Reshare.AfterKeygen.Mirrored (anew filled silent_ora profile_silent only_silent ahead_before val_named compare_at)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short
namespace Mirrored

/-! ## All layers over the store, as one game -/
abbrev storage := Graupel.Release.Marks.store (rosters E C) (links F C) caps (2 ^ 32)
def storing := IdealKeygen.twice (storage F C) Wide.Op.isOra any false
  (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, store E C d s.1.1 s.1.2.1, s.1.2.2), s.2))
  (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> (storage F C).first i) (fun (c : Choice) _ s => c.low s.1.1)
  fun κ s => (halves κ, (κ, s.1.2), s.2)
open Graupel.Proof.Two.Whole.Routed in
theorem streamed (B) : (streams' (setup E C) false).chance ((storing F C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((sharing F C).run B) := by
  have := left_countable (C := caps) (S := setup E C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E C)) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let S := sharing F C
  have e : play ((storing F C).first ()) (storing F C).host (storing F C).last B =
      (play (S.first ()) S.host S.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    IdealKeygen.Strong.Mirrored.served (rosters E C) (links F C) Change.passes Change.low (store E C) Choice.low halves B
  rw [e]
  generalize play (S.first ()) S.host S.last B = P
  have k := served_le g P indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
abbrev under := (Graupel.Release.Marks.control (rosters E C) (links F C) caps).comp ((storage F C).comp (streams' (setup E C) true))
def sent (d : Change) (s : ((silent F C).comp (under F C)).σ) :=
  (fun r => (d.passes s.2.2.1.1.1, r.1, r.2)) <$> ((fun _ => anew F C d s.1) <$> call (Sum.inl (Wide.Call.pass (.add 0)))).serve
    ((under F C).inner (silent F C).V) (((d.below s.2.1.1.1, s.2.1.1.2), s.2.1.2),
      ((d.low s.2.2.1.1.1, store E C d s.2.2.1.1.1 s.2.2.1.1.2.1, s.2.2.1.1.2.2), s.2.2.1.2), s.2.2.2)
def changing : Game (Given F) (Tamper.Named (Moves F) Change) (Forgery (types L kem.EK)) :=
  late ((silent F C).comp (under F C)) Move.isOracle (refused F) false (sent F C)
/-- The view and the state below the layer toWide at the start, and that state after the draw. -/
abbrev blanked (y : Up.Given (setup E C) × (under F C).σ) : Up.Given (setup E C) × Unit × (under F C).σ :=
  (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)
abbrev redrawn (κ : Up.Keys engine) (s : (under F C).σ) : (under F C).σ :=
  (((IdealKeygen.below (halves κ) s.1.1.1, s.1.1.2), s.1.2), ((κ, s.2.1.1.2), s.2.1.2), s.2.2)
def stored : Game (Given F) (Reply F) (Forgery (types L kem.EK)) := drawn (I'' := Unit) (changing F C) (onBelow Move.isOracle)
  (refusal F) (fun i => Common.right (blanked F C <$> (under F C).first i) >>= fun y =>
    (fun r => (r.1.1, (), none, r.1.2, r.2)) <$> ((silent F C).first y.1).serve ((under F C).inner (silent F C).V) y.2.2)
  fun (c : Choice) _ s => (fun κ => (halves κ, s.1, filled F (halves κ) s.2.1, redrawn F C κ s.2.2)) <$> sample (c.low s.2.2.2.1.1.1)
open Graupel.IdealKeygen (chance_boxed' chance_relayed' run_relayed drawn_abs passing_host passing_last) in
theorem stored_eq (A : Adversary F) : (streams' (setup E C) true).chance ((storing F C).run ((listing F C).run ((AfterKeygen.toWide F C).run A))) =
    (stored F C).chance A := by
  have wide {Q Z β : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only o p) :
      Only (onBelow o) (p.via (Tamper.widen (D' := Change))) := by
    induction p with
    | ret a => trivial
    | draw q f ih => exact fun b => ih b (h b)
    | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
  refine (chance_boxed' (no := any) (storage F C) (streams' (setup E C) true) (fun b m => b && decide (Rename.Matched m)) (fun _ _ => rfl)
    (fun _ => rfl) (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, store E C d s.1.1 s.1.2.1, s.1.2.2), s.2)) (Prod.map blank id)
    (fun (c : Choice) _ s => c.low s.1.1) (fun κ s => (halves κ, (κ, s.1.2), s.2)) _).trans ?_
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.control (rosters E C) (links F C) caps) _
    (Graupel.Release.Marks.counts_control ..).profile (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => ((IdealKeygen.below b s.1.1, s.1.2), s.2)) _ _ _ (blanked F C) (fun _ => rfl) _).trans ?_
  refine congrArg odds (congrFun ((run_relayed _ _ (onBelow Move.isOracle) (onBelow Wide.Call.isOra) (refusal F) any
    (Tamper.profile_passing (profile_silent F C)) (fun _ => (wide (only_silent F C _)).map _)
    (fun a s => ?_) _ _ _ _ _ A).trans (drawn_abs (IdealKeygen.apart (silent F C) (under F C))
      (passing_host (silent F C) (under F C) Move.isOracle Wide.Call.isOra _ _ none false (profile_silent F C) id _ _)
      (passing_last (silent F C) (under F C) Move.isOracle Wide.Call.isOra _ _ none false id _ _) (fun i => ?_) (fun d t s => rfl) A)) ())
  · obtain ⟨_ | b, s⟩ := s <;> trivial
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Tamper.serve_widen (under F C) Wide.Call.isOra _ false _ _ none
      (.inr (only_silent F C _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..

/-! ## The two games at one family of tables -/
variable {F C} (g : Tables F C) (κ₀ : Up.Keys engine)
abbrev lower := (g.bare κ₀).low.listing.under (silent F C) g.side
/-- The states below before the change, and after it. -/
abbrev idle := AfterKeygen.Mirrored.ready g κ₀
abbrev begun (κ : Up.Keys engine) (z : Up.Held.Disks (setup E C)) : (g.bare κ₀).low.listing.σ :=
  (g.bare κ₀).low.booked (g.up κ ⟨(added E C, z), []⟩ (Graupel.Mirror.floor E (L.t 0) (L.n 0) (bad C 0))) ([], [])
theorem free_relay (z : Oracles) (Y) (u l) : val (Up.beside g.side (g.bare κ₀).low.listing.host) Y (relay C z) ((g.bare κ₀).low.booked u l) =
    Y (g.cells κ₀ (.inl z)) ((g.bare κ₀).low.booked u l) := by
  rcases z with z | z
  swap; · exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  cases z
  case gate => exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
  all_goals exact (val_ask ..).trans ((listing_ask _ (fun _ _ => rfl) ..).trans ((g.below_ora ..).trans (val_ret ..)))
theorem lower_ora (z H u l) : (lower g κ₀).host (.oracle z) (H, (g.bare κ₀).low.booked u l) =
    .pure (g.cells κ₀ (.inl z), H, (g.bare κ₀).low.booked u l) :=
  pure_of_avg fun _ => (avg_under ..).trans ((congrArg (val _ _ · _) (silent_ora F C z H)).trans ((val_map ..).trans (free_relay ..)))
variable (F C) in
abbrev sorting : Tail F (Out.Cells L kem.CT) := tail F C (fun F => Runs.sorting F C) strictly
theorem changed_le (h : Simulated) (fits : Fits C) (κ : Keys) (a) (k : Rings L kem) (d : Change) (q : Player F) :
    let z := (rosters E C).targets.shared ((setup E C).whole κ.below) a; let t := d.table κ.table
    fixed (g.cells κ₀) (tested F (sorting F C) (scene C k (Graupel.Mirror.shares (L.t 0) κ a) κ d) q) true ≤
      Tamper.after (lower g κ₀) q (d.passes κ.below, held F C (AfterKeygen.picked C d k) t z.1 (title d.handle t),
        begun g κ₀ (d.low κ.below) (d.records E _ _ _ κ.below z.2)) := by
  intro z t
  by_cases ok : Short (d.moved κ)
  swap; · exact (congrArg (fixed _ · true) (if_neg ok)).trans_le ((PMF.pure_apply_of_ne false true nofun).trans_le zero_le)
  refine (congrArg (fixed _ · true) (if_pos ok)).trans_le (le_of_le_of_eq ?_ ((if_pos (decide_eq_true ok)).trans (val_named ..)).symm)
  let g' : Tables (F.naming (title d.handle t)) C := ⟨g.below, g.spot, g.stream, g.side⟩
  have cells : g.cells κ₀ = g'.cells (d.moved κ).below := (g.cells_keys ..).trans rfl
  have records : d.records E _ _ _ κ.below z.2 = ⟨0, fun _ => .gone, fun r name i => if r = 0 ∧ name = 0 ∧ (rosters E C).targets.Honest 0 i
      then some (AfterKeygen.shares C d κ (Graupel.Mirror.shares (L.t 0) κ a) i) else none, fun _ => none⟩ :=
    congrArg (fun f => (⟨0, fun _ => .gone, f, fun _ => none⟩ : Up.Held.Disks (setup E C)))
      (funext fun r => funext fun name => funext fun i => apply_ite (Option.map _) ..)
  rw [cells, records]
  exact h E L kem _ C g' (d.moved κ) _ z.1 (AfterKeygen.picked C d k) _ fits (Tamper.Short.low (L.t 0) (L.n 0) (bad C 0) (κ := d.low κ.below) ok)
    fun i hi => if_neg fun m => hi (kept_bad (p := 0) m)
theorem ahead_le (h : Simulated) (fits : Fits C) (mv : Change → (lower g κ₀).σ → PMF (Bool × (lower g κ₀).σ))
    (move : ∀ d H κ z Φ, avg (mv d (H, (g.bare κ₀).low.booked (idle g κ₀ κ z) ([], []))) Φ =
      Φ (d.passes κ, anew F C d H, begun g κ₀ (d.low κ) (d.records E _ _ _ κ z))) (κ : Keys) (a) (k : Rings L kem) (t) (ht : t = fill 0 κ.table) (p) :
    let z := (rosters E C).targets.shared ((setup E C).whole κ.below) a; let w := idle g κ₀ κ.below z.2
    ahead F (fun z => g.cells κ₀ (.inl z)) κ (fun κ' d q => fixed (g.cells κ₀) (tested F (sorting F C)
      (scene C k (Graupel.Mirror.shares (L.t 0) κ a) κ' d) q) true) p ≤
    before ((lower g κ₀).late Move.isOracle (refused F) mv) (onBelow Move.isOracle) (refusal F)
      (fun (c : Choice) _ s => (c.low s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F (halves κ) s.2.1, redrawn F C κ s.2.2)) p ()
      (none, held F C k t z.1 (title none t), (g.bare κ₀).low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro z w
  subst ht
  refine ahead_before F (M := lower g κ₀) (fun y => lower_ora g κ₀ y _ _ ([], [])) (fun c q => ?_) p
  refine le_of_le_of_eq (avg_le_avg fun κ' m => ?_) ((Hyb.avg_map ..).trans (Hyb.avg_map ..)).symm
  obtain ⟨Γ, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b', -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  let κ' : Keys := { κ with table := fill (b, b') κ.table, Γ, sk := (κ.sk.1, v) }
  refine le_of_le_of_eq (Tamper.upto_mono _ fun d q => ?_) (Tamper.val_early (lower g κ₀) Move.isOracle (refused F) mv
    (a := heard F fun z => g.cells κ₀ (.inl z)) (s := (filled F (b, b') (held F C k (fill 0 κ.table) z.1 (title none (fill 0 κ.table))),
      (g.bare κ₀).low.booked (idle g κ₀ κ'.below z.2) ([], []))) (fun x hx => ?_) (fun x hx => ?_) (q (b, b'))).symm
  · exact (changed_le g κ₀ h fits κ' a k d q).trans (Eq.ge (move ..))
  · rcases x with y | _ | _ | _ <;> try cases hx
    exact lower_ora ..
  · rcases x with y | _ | _ | ⟨_, x⟩
    exacts [(hx rfl).elim, rfl, rfl, x.elim]
omit g
variable (g : (z : Mirror.Joint F C) → (Mirror.stored F C).V z)
theorem under_fix : Game.fix (under F C) (fun z => g (.inr z)) = ((tables g).bare κ₀).low.listing :=
  (fix_comp ..).trans (congrArg₂ (fun X h => Up.Fix.under X (Graupel.Release.Marks.control (rosters E C) (links F C) caps) h)
    ((fix_comp ..).trans (congrArg (Up.Fix.under _ (storage F C)) (funext fun z => by cases z <;> rfl))) (funext fun e => e.elim))
theorem sent_fix (d H κ z Φ) : avg (fixed g (raise (sent F C d (H, ((tables g).bare κ₀).low.booked (idle (tables g) κ₀ κ z) ([], []))))) Φ =
    Φ (d.passes κ, anew F C d H, begun (tables g) κ₀ (d.low κ) (d.records E _ _ _ κ z)) := by
  refine (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (Up.fixed_right ..)).trans ((host_of_eq (under_fix κ₀ g) (.pass (.add 0)) _
    (((tables g).bare κ₀).low.booked (idle (tables g) κ₀ (d.low κ) (d.records E _ _ _ κ z)) ([], [])) HEq.rfl _ _ HEq.rfl).trans ?_)
  exact (listing_ask _ (fun _ _ => rfl) ..).trans (((tables g).below_add κ₀ (d.low κ) (d.records E _ _ _ κ z) _).trans (avg_pure ..))
theorem late_fix : Game.fix (changing F C) g =
    (lower (tables g) κ₀).late Move.isOracle (refused F) fun d s => fixed g (raise (sent F C d s)) := by
  refine (Tamper.fix_late ((silent F C).comp (under F C)) Move.isOracle (refused F) (sent F C) g).trans ?_
  have same {M M' : Up.Fix (Given F) (Moves F) (Forgery (types L kem.EK))} (e : M = M') {mv mv'} (h : HEq mv mv') :
    M.late (D := Change) Move.isOracle (refused F) mv = M'.late Move.isOracle (refused F) mv' := by subst e; cases h; rfl
  exact same ((fix_comp (silent F C) (under F C) g).trans (congrArg (fun X => Up.Fix.under X (silent F C) _) (under_fix κ₀ g))) .rfl
theorem stored_fix (A : Adversary F) : let G := tables g
    ((stored F C).fix g).worth A = avg (fixed (G.bare κ₀).low.top (Up.start engine)) fun κ => avg (unif _) fun a => avg (lasting L kem) fun k =>
      let z := (rosters E C).targets.shared ((setup E C).whole κ) a; let w := idle G κ₀ κ z.2; let t := fill 0 (G.whole κ₀ κ)
      before ((lower G κ₀).late Move.isOracle (refused F) fun d s => fixed g (raise (sent F C d s))) (onBelow Move.isOracle) (refusal F)
        (fun (c : Choice) _ s => (c.low s.2.2.2.1.1.1).map fun κ => (halves κ, s.1, filled F (halves κ) s.2.1, redrawn F C κ s.2.2))
        (A (view F (issued C k) t z.1)) ()
        (none, held F C k t z.1 (title none t), (G.bare κ₀).low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro G
  refine (congrArg (Up.Fix.worth · A) (IdealKeygen.fix_drawn (changing F C) _ _ _ _ g)).trans
    ((IdealKeygen.Mirrored.worth_eq (late_fix κ₀ g) .rfl .rfl A).trans ?_)
  refine (IdealKeygen.avg_first (under F C) g (under_fix κ₀ g) (β := Up.Given (setup E C) × Unit × (under F C).σ)
    (δ := Given F × Unit × Option Bool × (Σ g, Held F g) × (under F C).σ) _ (fun y => (silent F C).first y.1) (·.2.2)
    (fun _ r => (r.1.1, (), none, r.1.2, r.2)) (·.2.2) (fun _ r => (r.1.1, (), none, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (IdealKeygen.Mirrored.avg_mapped (under F C) _ (under_fix κ₀ g) (blanked F C) (blanked F C) .rfl _).trans
    ((Graupel.Mirror.Low.listing_first ..).trans ((first_under ..).trans ((G.ops_first κ₀ _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((Graupel.Mirror.law_fixed (H := Up.beside G.side (G.bare κ₀).low.listing.host) (r := fun e : Empty => e.elim)
    (g := fun e => e.elim) (fun e => e.elim) ..).trans (congrArg _ (funext fun k => ?_)))
  refine (val_bind ..).trans ((free_relay G κ₀ _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans
    ((free_relay G κ₀ _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans ((free_relay G κ₀ _ _ ((blank κ.table, _), _) ([], [])).trans ?_)))))
  exact val_pure ..
theorem fixed_le (h : Simulated) (fits : Fits C) (A : Adversary F) :
    fixed ((tables g).cells κ₀) (whole F C cell (sorting F C) A) true ≤ ((stored F C).fix g).worth A := by
  let G := tables g
  refine (fixed_whole F C (G.cells κ₀) _ A).trans_le (le_of_le_of_eq ?_ (stored_fix κ₀ g A).symm)
  rw [← G.keyGen_below, Hyb.avg_map, fixed_closed]
  refine (Hyb.avg_comm ..).trans_le ((congrArg (avg · _) (fixed_bind ..)).trans_le ((Hyb.avg_bind' ..).trans_le (avg_le_avg fun κ m => ?_)))
  refine (Hyb.avg_bind' ..).trans_le (avg_le_avg fun a _ => (avg_pure ..).trans_le (avg_le_avg fun k _ => ?_))
  have t := congrArg (fill 0) (G.keyGen_table κ₀ m)
  have e : view F (issued C k) κ.table (Graupel.Mirror.shares (L.t 0) κ a) =
      view F (issued C k) (fill 0 (G.whole κ₀ κ.below)) ((rosters E C).targets.shared ((setup E C).whole κ.below) a).1 := by
    rw [t]
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [view, issued, AfterKeygen.machines, cores]
    split_ifs with c u
    · have : ((rosters E C).targets.shared ((setup E C).whole κ.below) a).1 s.2 = Graupel.Mirror.shares (L.t 0) κ a s.2 :=
        if_pos ((if_pos rfl : kept C 0 = _).ge ((bad_iff (p := 0)).2 (by rwa [show s = (0, s.2) from Prod.ext c rfl] at u)))
      rw [this]; rfl
    all_goals rfl
  exact (ahead_le G κ₀ h fits (fun d s => fixed g (raise (sent F C d s))) (sent_fix κ₀ g) κ a k _ t _).trans_eq
    (congrArg (before _ _ _ _ · _ _) (congrArg A e))
end Mirrored
theorem mirrors_of (h : Simulated) : Mirrors := fun E L kem F C A fits => by
  have : ∀ z, Countable ((Mirrored.stored F C).V z) := Mirror.countable_joint F C
  refine le_trans ?_ ((Mirrored.stored_eq F C A).symm.trans_le ((Moment.renames.1 ..).symm.trans_le (Mirrored.streamed F C _)))
  refine compare_at (ν := Out.Cells.law) (Mirrored.stored F C) (Mirror.place F C) (Mirror.reading F C) (Mirror.place_inj F C)
    (Mirror.place_law F C .opened) _ A ?_
  intro (g : (z : Mirror.Joint F C) → (Mirror.stored F C).V z)
  obtain ⟨κ, -⟩ := (fixed (fun z => g (Mirror.topCell z)) (Two.Up.start engine)).support_nonempty
  have e : (fun z => Mirror.reading F C z (g (Mirror.place F C z))) = (Mirror.tables g).cells κ := Mirror.left_fix (moment := .opened) g κ
  exact le_of_eq_of_le (congrArg (fixed · _ true) e) (Mirrored.fixed_le κ g h fits A)
end Graupel.Reshare.Strong.Generated

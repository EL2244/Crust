import Graupel.Turns.Keys.Strong.Proof.Plain.MirrorMarks
open Common Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the simulation -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain.Mirrored
open Classical Finset Function Common.Threshold Graupel.Mirror Graupel.Mirror.Ground
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (first_under)
open Graupel.Proof.Two.Up (start)
open Graupel.Tamper (Change Short any mm mb bm waiting)
open Graupel.Tamper.Strong.Mirrored (kept under sent Light Carries right_ora list_relay under_fix sent_fix)
open Graupel.IdealKeygen (halves blank bare before)
open Graupel.IdealKeygen.Mirrored (late_ora worth_eq)
open Graupel.IdealKeygen.Strong.Mirrored (served blanked redrawn leaves_erase late_fix first_blank)
open WithTokens (low)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)
attribute [local irreducible] Short

/-! ## The store keeps the draws -/
def storing := IdealKeygen.twice (kept F T N C) Wide.Op.isOra any false
  (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2))
  (fun i => (fun y => (Prod.map blank id y.1, (), y.2)) <$> (kept F T N C).first i) (fun (c : o.Choice) _ s => low o c s.1.1)
  fun κ s => (halves κ, (κ, s.1.2), s.2)
open Graupel.Proof.Two.Whole.Routed in
theorem streamed (B) : (streams' (setup E T N C) false).chance ((storing F T N o C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N o C).run B) := by
  have := left_countable (C := caps) (S := setup E T N C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E T N C)) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := shares F T N o C
  have e : play ((storing F T N o C).first ()) (storing F T N o C).host (storing F T N o C).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    served (rosters E T N C) (links F T N C) Change.passes Change.low (Change.store E T N C) (low o) halves B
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

/-! ## All layers over the store, as one game -/
def stored : Game (Given E) (Reply o (Moves F T N) Change) (Forgery types) := IdealKeygen.drawn (I'' := Unit)
  (Tamper.Strong.Mirrored.stored F T N C) (onBelow Move.isOracle) (IdealKeygen.refusal F T N)
  (fun i => Common.right (blanked F T N C <$> (under F T N C).first i) >>= fun y => (fun r => (IdealKeygen.hide r.1.1, (), none, r.1.2, r.2)) <$>
    ((Tamper.silent F T N C).first y.1).serve ((under F T N C).inner Cell.Ans) y.2.2)
  fun (c : o.Choice) _ s => (fun κ => (halves κ, s.1, IdealKeygen.Mirrored.filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2)) <$>
    sample (low o c s.2.2.2.1.1.1)
theorem stored_eq (A : Forger F T N o) : (streams' (setup E T N C) true).chance
    ((storing F T N o C).run ((listing F T N o C).run ((toWide F T N o C).run A))) = (stored F T N o C).chance A := by
  refine (IdealKeygen.chance_boxed' (no := any) (kept F T N C) (streams' (setup E T N C) true) (fun b m => b && decide (Rename.Matched m))
    (fun _ _ => rfl) (fun _ => rfl)
    (fun (d : Change) s => (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2)) (Prod.map blank id)
    (fun (c : o.Choice) _ s => low o c s.1.1) (fun κ s => (halves κ, (κ, s.1.2), s.2)) _).trans ?_
  refine (IdealKeygen.chance_relayed' (no := any) (no' := any) (Release.Marks.control (rosters E T N C) (links F T N C) caps) _
    (Release.Marks.counts_control ..).profile (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => ((IdealKeygen.below b s.1.1, s.1.2), s.2)) _ _ _ (blanked F T N C) (fun _ => rfl) _).trans ?_
  refine congrArg odds (congrFun ((IdealKeygen.run_relayed (Tamper.toWide F T N C) _ (onBelow Move.isOracle) (onBelow Wide.Call.isOra)
    (IdealKeygen.refusal F T N) any (Tamper.profile_passing profile_toWide) (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun a s => ?_) _ _ _ _ _ A).trans (IdealKeygen.drawn_abs (IdealKeygen.apart (Tamper.silent F T N C) (under F T N C))
      (IdealKeygen.passing_host (Tamper.silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra _ _ none false profile_toWide id _ _)
      (IdealKeygen.passing_last (Tamper.silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra _ _ none false id _ _) (fun i => ?_)
      (fun d t s => rfl) A)) ())
  · obtain ⟨_ | b, s⟩ := s <;> trivial
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Tamper.serve_widen (under F T N C) Wide.Call.isOra _ false _ _ none
      (.inr (Tamper.only_silent F T N C _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
/-- The ideal game, as a choice and then a change. -/
def upper := IdealKeygen.twice (recording F T N C) Move.isOracle (IdealKeygen.refusal F T N) false ((graupel F T N C).moved fun _ u => u)
  (fun i => (fun y => (IdealKeygen.hide y.1, (), y.2)) <$> (recording F T N C).first i) (fun (c : o.Choice) _ s => Dealt.law o c s)
  (graupel F T N C).put
theorem ideal_eq : ideal F T N o C true = upper F T N o C := by
  have e : (graupel F T N C).early = IdealKeygen.refusal F T N := by
    funext x; rcases x with (_ | _ | _ | ⟨_, x⟩) | _ <;> first | rfl | exact x.elim
  unfold upper; rw [← e]; unfold ideal
  exact Dealt.playing_twice (graupel F T N C) o C ..

/-! ## The two games at one family of tables -/
variable {F T N o C} (G : Ground F T N C)
abbrev lower := Tamper.Strong.Mirrored.right G
theorem ahead_le (fits : (setup E T N C).Fits) (mv : Change → (lower G).σ → PMF (Bool × (lower G).σ)) (move : Carries G mv) (κ : Keys)
    (a K t) (ht : t = IdealKeygen.fill 0 κ.table) (p p') (hp : p = p') (light : Leaves Light p) :
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a; let w := waiting G κ.below z.2
    IdealKeygen.ahead (left G) Move.isOracle (IdealKeygen.refusal F T N) (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (graupel F T N C).put p () ((κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩, []), []) ≤
    before ((lower G).late Move.isOracle (Tamper.refusal F T N) mv) (onBelow Move.isOracle) (IdealKeygen.refusal F T N)
      (fun (c : o.Choice) _ s => (low o c s.2.2.2.1.1.1).map fun κ =>
        (halves κ, s.1, IdealKeygen.Mirrored.filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2)) p' ()
      (none, ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩,
        G.low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro z w
  subst ht hp
  set t := IdealKeygen.fill 0 κ.table
  refine (IdealKeygen.before_le _ _ (c := 1) (e := 0) (Leaves Light) (fun _ _ _ h b _ => h b) (fun _ _ h => h) (fun _ => rfl)
    (fun x X Y hx le => le_of_le_of_eq ?_ ((add_zero _).trans (one_mul _)).symm)
    (fun c q u => le_of_le_of_eq ?_ ((add_zero _).trans (one_mul _)).symm) p light).trans_eq ((add_zero _).trans (one_mul _))
  · rcases x with (y | _ | _ | _) | _ <;> try cases hx
    exact (late_ora rfl (left_ora G y _) X).trans_le ((le _).trans_eq (((add_zero _).trans (one_mul _)).trans
      (late_ora rfl (right_ora G y _ _ _) Y).symm))
  refine (Hyb.avg_map ..).trans_le (le_of_le_of_eq (avg_le_avg fun k m => ?_) ((Hyb.avg_map ..).trans (Hyb.avg_map ..)).symm)
  obtain ⟨b, Γ, v, rfl⟩ := Origin.of_draw m
  exact (late_left G ..).trans (Tamper.Strong.Mirrored.early_le fits move
    { κ with table := IdealKeygen.fill b κ.table, Γ, sk := (κ.sk.1, v) } a K
    (IdealKeygen.fillConfig F T N b ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩)
    (IdealKeygen.Mirrored.filled F T N b ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩) (fun _ => rfl) (fun _ => rfl)
    (IdealKeygen.erase (q b)) (leaves_erase (u _)))
theorem upper_fix (A : Forger F T N o) : (Game.fix (upper F T N o C) G.cells).worth A = avg (left G).first fun y =>
    IdealKeygen.ahead (left G) Move.isOracle (IdealKeygen.refusal F T N) (leftMove G) (fun (c : o.Choice) (_ : Unit) s => Dealt.law o c s)
      (graupel F T N C).put (A (IdealKeygen.hide y.1)) () y.2 :=
  IdealKeygen.worth_mapped (Γ := recording F T N C) (M := left G) rfl (φ := fun y => (IdealKeygen.hide y.1, (), y.2)) rfl
    (leftMove G) (fun y => (IdealKeygen.hide y.1, (), y.2)) _ _ .rfl .rfl .rfl .rfl A
omit G
variable (g : (z : Joint F T N C) → (Graupel.stored F T N C).V z) (κ₀ : Up.Keys engine)
theorem stored_fix (A : Forger F T N o) : let G := ground g κ₀
    ((stored F T N o C).fix g).worth A = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
      avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a; let w := waiting G κ z.2
      let t := Table.above ⟨bare κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed),
        G.ora (.halvesOk κ.table.seed)⟩
      before ((lower G).late Move.isOracle (Tamper.refusal F T N) fun d s => fixed g (raise (sent F T N C d s))) (onBelow Move.isOracle)
        (IdealKeygen.refusal F T N) (fun (c : o.Choice) _ s => (low o c s.2.2.2.1.1.1).map fun κ =>
          (halves κ, s.1, IdealKeygen.Mirrored.filled F T N (halves κ) s.2.1, redrawn F T N C κ s.2.2))
        (A (IdealKeygen.hide (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))) ()
        (none, ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩,
          G.low.booked ((blank w.1.1, w.1.2), w.2) ([], [])) := by
  intro G
  refine (congrArg (Up.Fix.worth · A) (IdealKeygen.fix_drawn (Tamper.Strong.Mirrored.stored F T N C) _ _ _ _ g)).trans
    ((worth_eq (late_fix g κ₀) .rfl .rfl A).trans ?_)
  refine (IdealKeygen.avg_first (under F T N C) g (under_fix g κ₀) (β := Up.Given (setup E T N C) × Unit × (under F T N C).σ)
    (δ := Given E × Unit × Option Bool × Graupel.Holding F T N × (under F T N C).σ) _ (fun y => (Tamper.silent F T N C).first y.1) (·.2.2)
    (fun _ r => (IdealKeygen.hide r.1.1, (), none, r.1.2, r.2)) (·.2.2) (fun _ r => (IdealKeygen.hide r.1.1, (), none, r.1.2, r.2))
    .rfl .rfl _).trans ?_
  refine (first_blank g κ₀ _).trans ((Mirror.Low.listing_first ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((list_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans
    ((list_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ((val_bind ..).trans
      ((list_relay G _ _ ((blank κ.table, _), _) ([], [])).trans ?_)))))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => val_pure ..)))
theorem fixed_le (fits : (setup E T N C).Fits) (A : Forger F T N o) (light : ∀ x, Leaves Light (A x)) :
    (Game.fix (upper F T N o C) (ground g κ₀).cells).worth A ≤ ((stored F T N o C).fix g).worth A := by
  let G := ground g κ₀
  refine ((upper_fix G A).trans ((left_start G _).trans (Tamper.left_first G _))).trans_le (le_of_le_of_eq ?_ (stored_fix g κ₀ A).symm)
  rw [← G.keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => avg_le_avg fun K _ => ?_
  have t : Table.above ⟨bare κ.below.table.toPublic, G.ora (.expandA κ.table.ρ), G.ora (.halvesSk κ.table.seed),
    G.ora (.halvesOk κ.table.seed)⟩ = IdealKeygen.fill 0 κ.table := congrArg (IdealKeygen.fill 0) (G.keyGen_table m)
  let view (t : Table) := IdealKeygen.hide (t, fun i => if i ∈ C then some (dealt (E := E) F T N t
    ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none)
  have e : IdealKeygen.hide (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (Mirror.shares T κ a) K i) else none) =
      view (IdealKeygen.fill 0 κ.table) := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases u : i ∈ C
    · refine (congrArg (Option.map _) (if_pos u)).trans (Eq.trans ?_ (congrArg (Option.map _) (if_pos u)).symm)
      exact congrArg (fun x : RQ => some (IdealKeygen.fillState 0 { dealt F T N κ.table (fun _ => x) K i with secrets.handle := 0 }))
        (if_pos u).symm
    · exact (congrArg (Option.map _) (if_neg u)).trans (congrArg (Option.map _) (if_neg u)).symm
  exact ahead_le G fits (fun d s => fixed g (raise (sent F T N C d s))) (sent_fix g κ₀) κ a K _ t _ _
    (congrArg A (e.trans (congrArg view t.symm))) (light _)
end Graupel.Turns.Keys.Strong.Plain.Mirrored
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Mirror Graupel.Proof.Two
theorem mirrors : Mirrors := fun E F T N o C A tn most few light => by
  have := countable_joint F T N C
  refine le_trans ?_ ((Mirrored.stored_eq F T N o C A).symm.trans_le ((Moment.renames.1 ..).symm.trans_le (Mirrored.streamed F T N o C _)))
  rw [Mirrored.ideal_eq]
  refine Up.compare' (ν := (Graupel.stored F T N C).ν) (Γ := Mirrored.upper F T N o C)
    ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩ (.self (Mirrored.stored F T N o C)) A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Up.start engine)).support_nonempty
  have a := Mirrored.fixed_le g κ (Two.Actual.fits _ _ _ E.host T N C tn most few) A light
  rw [← left_fix g κ] at a
  exact a
end Graupel.Turns.Keys.Strong.Plain

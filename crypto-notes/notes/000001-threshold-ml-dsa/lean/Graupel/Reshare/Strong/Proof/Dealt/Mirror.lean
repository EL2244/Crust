import Graupel.Proof.IdealKeygen.Resharing.MirrorRun
import Graupel.Proof.Strong.Release.Mirror
import Graupel.Reshare.Strong.Proof.Plan
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel across resharing from a dealt key, the strong form by points: the simulation from the set-up on -/
noncomputable section
namespace Graupel.Reshare.Strong.Dealt
open Classical Finset Function Common Common.Threshold Graupel.Reshare.Mirror Graupel.Reshare.Mirror.Tables
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up (start)
open Graupel.Mirror (Makes Low shares)
open Graupel.Reshare.Mirror.Keyed (leftHost)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} (g : Tables F C) (κ : Two.Up.Keys engine)
  {α : Type}
attribute [local irreducible] rings PK.encode

/-! ## The record under the dealt shares and under the opening key -/
theorem entries_eq {κ : Keys} (fits : Fits C) {core : Seat L → Core E L} (h : TrueShares κ.below C core) (x r) :
    Release.entries F core x r = AfterKeygen.entries F Opens κ core x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals rfl
  have same (s : State E) (a k l) : Graupel.Release.Opens (fun j => (core (0, j)).held.getD s) {j | j.val < L.t 0} s.secrets a k l =
      Opens κ s.secrets a k l := by
    unfold Graupel.Release.Opens Graupel.Release.plaintext
    rw [Tables.phase h fits, Tables.phase h fits]; rfl
  simp only [Release.entries, AfterKeygen.entries, same]
  rfl
def leftList := (sorted F C).fix (g.cells κ)
theorem list_ask (x s k Φ) : avg ((leftList g κ).host x (s, k)) Φ =
    avg ((g.leftGame .opened κ).host x s) fun r => Φ (r.1, r.2, Release.entries F s.1.core x r.1 ++ k) := by
  refine Eq.trans ?_ (congrArg (avg · _) (host_on ..)).symm
  exact (congrArg (avg · Φ) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
/-- The state of both hosts. -/
abbrev HostState (F : Prims E L kem.CT) := (Players F × (Mirror.Lasting L kem × Vault L kem.CT) × Flags L) × List (Release.Entry L)
theorem keyed_le {κ : Keys} (fits : Fits C) (fin : _ → HostState F → _) (q : AfterKeygen.Player F) : ∀ (a : Players F) n v fl k, TrueShares κ.below C a.core →
    val (leftList g κ.below).host fin q ((a, (n, v), fl), k) ≤ val (leftHost g κ.below κ) fin q ((a, (n, v), fl), k) := by
  induction q with
  | ret a => exact fun _ _ _ _ _ _ => (val_ret ..).trans_le (Eq.ge (val_ret ..))
  | draw p f ih =>
    exact fun a n v fl k u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b a n v fl k u).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro a n v fl k u
    refine ((val_ask ..).trans (list_ask ..)).trans_le (le_of_le_of_eq ?_ ((val_ask ..).trans (Keyed.left_ask ..)).symm)
    refine (shares_kept (n := (n, fl)) u x _).trans (avg_le_avg fun r _ => ?_)
    split_ifs with b
    exacts [entries_eq fits u x r.1 ▸ ih _ _ _ _ _ _ b, zero_le]
theorem keyed_run (fits : Fits C) (κ : Keys) (a) (k : Mirror.Lasting L kem) (q : AfterKeygen.Player F) :
    let M := leftList g κ.below; let x := shares (L.t 0) κ a
    val M.host M.fin q ((⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ.table x, .first k.1 κ.table⟩, (k, .start C 6 k.2),
      ⟨[], [], []⟩), []) ≤ fixed (g.cells κ.below) (AfterKeygen.run F C Out.cell (Runs.sorting F C) κ k.1 x (k, .start C 6 k.2) q >>=
        Release.judged F (strictly F)) true := by
  intro M x
  have fin : M.fin = fun f (w : HostState F) => fixed (g.cells κ.below) (Release.judged F (strictly F) (f, w)) true := funext₂ fun _ _ => fin_on ..
  rw [fin]
  refine (keyed_le g fits _ q _ _ _ _ _ ⟨a, fun j => ⟨_, by simp only [cores]; exact if_pos trivial, rfl, rfl⟩⟩).trans_eq ?_
  simp only [AfterKeygen.run]
  exact (fixed_run (g.cells κ.below) (AfterKeygen.noted F C Out.cell (Runs.sorting F C) κ)
    (fun f w => Release.judged F (strictly F) (f, w)) q _).symm

/-! ## The first step -/
theorem quiet_ge {p : Lower E L kem C α} (h : Makes (onLeft fun y => (∃ x, y = .ora x) ∨ ∃ x, y = .pass x) (fun _ => True) p) (X) :
    ∀ u, val (Up.beside g.side (g.bare κ).low.beneath.host) (fun a u => X a ((g.bare κ).low.booked u ([], []))) p u ≤
      val (Up.beside g.side (g.bare κ).low.listing.host) X p ((g.bare κ).low.booked u ([], [])) := by
  induction p with
  | ret a => exact fun u => (val_ret ..).trans_le (Eq.ge (val_ret ..))
  | draw q k ih => exact fun u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · refine Low.listing_step y u _ fun r u' l' m => ?_
      obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := h.1 <;> rw [m.2.2.2 nofun] <;> exact ih r (h.2 _ trivial) u'
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u
theorem left_start (X) : avg (leftList g κ).first X = avg (g.leftGame .opened κ).first fun y => X (y.1, y.2, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (Eq.symm ?_))
  exact (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem right_start (Y) : (avg (g.rightGame κ).first fun y => Y (y.1, y.2.1, (g.bare κ).low.booked y.2.2 ([], []))) ≤
    avg (rightList g κ).first Y := by
  refine (first_under ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((first_under ..).trans (Low.listing_first ..)).symm)
  refine quiet_ge g κ ?_ (fun (r : Given F × (toWide F C).σ) t => Y (r.1, r.2, t)) y.2
  have relay (z) := makes_relay (E := E) (kem := kem) (C := C) (c := fun y => (∃ x, y = .ora x) ∨ ∃ x, y = .pass x)
    (fun _ => .inl ⟨_, rfl⟩) z
  exact Does.then (Does.via (fun e => e.elim) _) fun _ => (relay _).then fun _ => (relay _).then fun _ => (relay _).then fun _ =>
    ⟨.inr ⟨_, rfl⟩, fun _ _ => trivial⟩
theorem list_worth (h : Simulated) (fits : Fits C) (A : Adversary F) : (leftList g κ).worth A ≤ (rightList g κ).worth A +
    avg (fixed (g.bare κ).low.top (start engine)) fun κ => indB (decide (¬ (rosters E C).Short κ κ.table)) := by
  refine ((left_start g κ _).trans (g.left_first κ _)).trans_le (le_trans ?_ (add_le_add_left ((g.right_first κ _).ge.trans
    (right_start g κ _)) _))
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ₀ m => ?_
  by_cases short : (rosters E C).Short κ₀.below κ₀.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun k _ => ?_)
  have e : given F C κ₀.table ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 k =
      given F C κ₀.table (shares (L.t 0) κ₀ a) k := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [Mirror.given, issued, cores]
    split_ifs with c u
    · have : ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 s.2 = shares (L.t 0) κ₀ a s.2 :=
        if_pos ((if_pos rfl : kept C 0 = _).ge ((bad_iff (p := 0)).2 (by rwa [show s = (0, s.2) from Prod.ext c rfl] at u)))
      rw [this]
    all_goals rfl
  have run := h E L kem F C g κ₀ (shares (L.t 0) κ₀ a) ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 k
    (A (given F C κ₀.table (shares (L.t 0) κ₀ a) k)) fits short fun i hi => if_neg fun m => hi (kept_bad (p := 0) m)
  dsimp only
  rw [g.keyGen_table κ m, e]
  refine le_of_eq_of_le (congrArg (fun c : (z : Side L kem.CT) → z.Ans => let M := (sorted F C).fix c
    val M.host M.fin _ _) (g.cells_keys κ κ₀.below)) ((keyed_run g fits κ₀ a k _).trans run)

/-! ## One family of tables for both games -/
omit g κ
variable (F C) in
def storedList : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (toWide F C).comp ((Graupel.Release.Marks.control (rosters E C) (links F C) caps).comp
    ((Graupel.Release.Marks.store (rosters E C) (links F C) caps (2 ^ 32)).comp (streams' (setup E C) true)))
theorem mirrors_of (h : Simulated) : Mirrors := fun E L kem F C A fits => by
  have := Mirror.countable_joint F C
  have ge : (storedList F C).chance A ≤
      (Graupel.Release.Marks.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run A) := by
    rw [storedList, chance_comp, chance_comp, chance_comp, Graupel.Release.Marks.wide, chance_comp, composes]
    exact (Moment.renames.1 ..).symm.trans_le (Graupel.Mirror.streamed_list ..)
  let left : Up.Part (sorted F C) (Reshare.Mirror.stored F C).ν := ⟨Reshare.Mirror.place F C, Reshare.Mirror.reading F C, Reshare.Mirror.place_inj F C, Reshare.Mirror.place_law F C .opened⟩
  let right : Up.Part (storedList F C) (Reshare.Mirror.stored F C).ν := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
  refine (Up.compare left right A A (Reshare.Mirror.longRows F C) fun g => ?_).trans
    (add_le_add ge (ENNReal.toReal_le_of_le_ofReal (by positivity) (Reshare.Mirror.longRows_le F C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (Reshare.Mirror.topCell z)) (start engine)).support_nonempty
  have fix : (storedList F C).fix (right.pull g) = rightList (Reshare.Mirror.tables g) κ := by
    refine (fix_comp (toWide F C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F C) _) ((fix_comp ..).trans
      (congrArg₂ (fun X h => Up.Fix.under X (Graupel.Release.Marks.control (rosters E C) (links F C) caps) h)
        ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Graupel.Release.Marks.store (rosters E C) (links F C) caps (2 ^ 32)))
          (funext fun z => ?_))) (funext fun e => e.elim))))
    cases z <;> rfl
  rw [fix, Reshare.Mirror.long_fix g κ]
  exact (congrArg (fun h => ((sorted F C).fix h).worth A) (Reshare.Mirror.left_fix (moment := .opened) g κ)).trans_le (list_worth (Reshare.Mirror.tables g) κ h fits A)
end Graupel.Reshare.Strong.Dealt

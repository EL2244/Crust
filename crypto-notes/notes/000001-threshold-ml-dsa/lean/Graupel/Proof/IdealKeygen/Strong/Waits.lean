import Graupel.Proof.IdealKeygen.Known
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Agrees
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after the ideal key generation: from the commitments down to the noisy sums, for the list of released attempts -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Two.Up.Held (Rosters Ask Disks)
open Graupel.Release.Marks (against)
open Graupel.Tamper (Change Begun Free any given passing controlling early_all begun_shared hands handsCall handsOp free_silent free_control
  free_toHanded resharing_eq lifted_records)
namespace Waits
variable {D D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (tab : D → Up.Table E → Up.Table E)
  (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
abbrev lists (C : Sign.Caps) := relayed (D := D₀) (Tamper.Strong.Waits.lists R N tab C) (onBelow Wide.Call.isOra) any id id
  fun (b : ρ) s => (s.1, (refill b s.2.1.1, s.2.1.2), s.2.2)
open Graupel.Tamper.Strong.Waits (soon tardy soonMove tardyMove rest) in
theorem waits_le (store : D → Up.Keys E → Store S → Store S) (B) : let L := Graupel.Release.Marks.shares R N C H; let L' := Graupel.Release.Marks.middle R N C H
    (Commit.last (Up.seals C E)).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) ≤
    (Up.Pad.real (pads R N)).chance ((IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) := by
  intro L L'
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Graupel.Release.Marks.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (Graupel.Release.Marks.counts_control R N C).profile
  refine (chance_boxed' L (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).trans_le
    (le_of_le_of_eq ?_ (chance_boxed' L' (Up.Pad.real (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s)) (fun _ _ => rfl)
      (fun _ => rfl) _ _ _ _ _).symm)
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le (le_of_le_of_eq ?_
    (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := part R N C H given (against [])
  let q : Up.Part (L'.comp (Up.Pad.real (pads R N))) (L.comp (Commit.last (Up.seals C E))).ν := ⟨p.e, p.m, p.inj, p.law⟩
  refine twice_le (V := Both.Ans (C := C) S) B _ _ ((Up.Part.self _).bare _) (q.bare _)
    (fun g => worth_mapped (M := soon R N H g) ?_ rfl
      (soonMove R N H pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := tardy R N H g) ?_ rfl
      (tardyMove R N H pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    fun g => ?_
  · have l := (fix_comp L (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => q.pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp L' (Up.Pad.real (pads R N)) (q.pull g)).trans
      (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
  have a := serves_early R N g; have b := serves_late R N g
  refine ((first_under ..).trans (first_under ..)).trans_le (le_trans ?_ ((first_under ..).trans (first_under ..)).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine ahead_all (M := soon R N H g) (M' := tardy R N H g) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k _ => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := soon R N H g) (M' := tardy R N H g) (fun x F F' hx le => ?_) (fun d q h => ⟨h, rest R N H g q _ _ _⟩) _
  all_goals cases x <;> first | exact Tamper.Strong.Waits.ora R N H g _ _ _ _ _ _ _ _ _ _ _ _ le | cases hx
open Graupel.Release.Marks.Above (leftTop rightTop first_right) in
open Graupel.Tamper.Strong.Agrees (leftMove rightMove rest) in
theorem agrees_le [Nonempty (Up.Keys E)] (disks : D → Up.Keys E → Disks S → Disks S)
    (table : ∀ d κ, (low d κ).table = tab d κ.table) (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table) (B) :
    let L := Graupel.Release.Marks.middle R N C H; let L' := Graupel.Release.holders R C H Graupel.Release.Marks.given
    (Up.Pad.ideal (pads R N)).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => ((s.1.1, disks d κ s.1.2), s.2)).run ((lists R N tab refill C).run B)) ≤
    (once Up.Draws.dist false).chance ((IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra id id
      fun d κ s => (s.1, disks d κ s.2)).run ((relayed (passing (Graupel.Release.Marks.guard R) Ask.isOra any (none, []) id
        fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut fun κ s => (s.1, κ, s.2.2)).run
        ((relayed (passing (Reductions.toHanded R N C Sign.Output) Op.isOra any none id fun (d : D) s => pure (tab d s.1, s.2))
          (onBelow Op.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
          ((relayed (controlling R N tab C none) (onBelow Wide.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run B)))) := by
  intro L L'
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Graupel.Release.Marks.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  refine (chance_boxed' L (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_boxed' L' (once Up.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).symm)
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.guard R) _ (Tamper.Strong.profile_guard R)
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) _).symm
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.toHanded R N C Sign.Output) _ (counts_toHanded R N C Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (Prod.map blank id y.1, (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun y => ?_) _).symm
  swap
  · have e : (Reductions.toHanded R N C Sign.Output).first (bare y.1.1, y.1.2) = (fun r => (Prod.map blank id r.1, blank r.2.1, r.2.2)) <$>
        (Reductions.toHanded R N C Sign.Output).first y.1 := rfl
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) e).trans ((congrArg _ (Common.serve_map ..)).trans (Tamper.mm ..))
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.control R N C) _ (Graupel.Release.Marks.counts_control R N C).profile
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le
    (le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.control R N C Sign.Output) _ (counts_control R N C Sign.Output).profile
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y : _ × (_ × _) × (_ × _) × _ => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), (blank y.2.2.1.1, y.2.2.1.2), y.2.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := Ground.leftPart C R N H given (against [])
  let p' := Ground.notedPart C H R N
  refine twice_le B _ _ (Up.Part.bare (Γ := L.comp (Up.Pad.ideal (pads R N))) ⟨p.e, p.m, p.inj, p.law⟩ _)
    (Up.Part.bare (Γ := (Reductions.toHanded R N C Sign.Output).comp ((Graupel.Release.Marks.guard R).comp (L'.comp (once Up.Draws.dist false))))
      ⟨p'.e, p'.m, p'.inj, p'.law⟩ _)
    (fun g => worth_mapped (M := leftTop R N g H) ?_ rfl (leftMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := rightTop R N g H) ?_ rfl (rightMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (fix_comp ..) (none _))))) (none _))
  refine ((first_under ..).trans ((congrArg _ (funext fun _ => val_map ..)).trans ((first_under ..).symm.trans
    (Ground.left_first R N g H given (against []) fun y => ahead (leftTop R N g H) Whole.Wide.Call.isOra any
      (leftMove R N H pass low disks tab g) _ _ (B ((blank y.2.1.1).toPublic, y.1.2)) () (((blank y.2.1.1, y.2.1.2), [], []), y.2.2))))).trans_le
    (le_of_le_of_eq ?_ (first_right ..).symm)
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [Ground.start_table g m]
  refine ahead_all (M := leftTop R N g H) (M' := rightTop R N g H) (Tamper.Strong.Agrees.ora R N H g κ _ _ _) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  refine early_all (M := leftTop R N g H) (M' := rightTop R N g H) (Tamper.Strong.Agrees.ora R N H g k _ _ _) (fun d q h => ⟨h, ?_⟩) _
  have := rest R N H g (low d k) (keep d k _ (begun_shared R (S.whole κ) a)) q
  rw [table, ← filled c κ k mk] at this
  exact this
end Waits
theorem waits : Waits := fun E F T N C _ B => Waits.waits_le (rosters E T N C) (links F T N C) 0 Change.passes Change.low Change.below
  Choice.low halves below (Change.store E T N C) B
theorem agrees : Agrees := fun E F T N C _ B => Waits.agrees_le (rosters E T N C) (links F T N C) 0 Change.passes Change.low Change.below
  Choice.low halves below (Change.records E T N C) (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (low_facts m).1) B
theorem freshly : Fresh := fun E _ T N C _ B => IdealKeygen.fresh_le (C := caps) (rosters E T N C) 0 Change.passes Change.low Choice.low
  Graupel.Release.Marks.given (fun d κ s => d.store E T N C κ s) B
theorem avoids : Avoids := fun E F T N C A _ _ _ i => by
  have a : Free (Tamper.toWide F T N C) (onBelow fun _ => false) (onBelow handsCall) := by
    refine free_silent.passing fun _ _ => ?_; exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (Tamper.control F T N C) (onBelow handsCall) (onBelow handsOp) := by
    refine (free_control ..).passing fun _ _ => ?_; trivial
  have c : Free (Tamper.toHanded F T N C) (onBelow handsOp) (onBelow hands) := by
    refine (free_toHanded ..).passing fun _ _ => ?_; trivial
  have d : Free (Tamper.Strong.guard E T N C) (onBelow hands) (onBelow hands) := by
    refine (Tamper.Strong.free_guard _).passing fun _ _ => ?_; trivial
  rw [resharing_eq]
  exact (IdealKeygen.Free.relayed d).run ((IdealKeygen.Free.relayed c).run ((IdealKeygen.Free.relayed b).run
    ((IdealKeygen.Free.relayed a).run fun i => Whole.calls_unmarked (by rintro ((_ | _) | _) <;> exact Bool.false_ne_true) (A i)))) i
theorem relays : Relayed := fun E _ T N C fits B free => IdealKeygen.relayed_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  (Change.records E T N C) (·.disks E T N C 0) Change.below Choice.low halves below Graupel.Release.Marks.given fits (none, [])
  (fun _ _ => rfl) (fun _ _ => rfl) lifted_records
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E T N C).secret (low_facts m).2.1⟩) B (resharing_eq ▸ free)
theorem hop5 : Hop5 := fun E _ T N C fits _ pos rare B => IdealKeygen.five_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  Choice.low Graupel.Release.Marks.given fits le_rfl pos rare B
end Graupel.IdealKeygen.Strong

import Graupel.Proof.IdealKeygen.LowCounts
import Graupel.Proof.IdealKeygen.Opened.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation, first online round: the calls of the layers below the table -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages)
open Graupel.Solver (shaped_profile)
open Graupel.Release (recorded relisted Freed)
open Graupel.Tamper (Stepped ora any late stepped_late steps_late profile_late own_late play_abs mm)

/-! ## A last step that reads the state through a map -/
section
variable {I Q α I' Q' α' D ν : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'}
theorem steps_reading {o c w} {Inv : L.σ → Prop} {f : L.σ → L.σ} (h : L.Steps o c Inv w) (keep : ∀ s, Inv s → Inv (f s)) :
    (reading L f).Steps o c Inv w := ⟨h.first, h.host, fun a s i => h.last a (f s) (keep s i)⟩
/-- A record that the last step does not read can be dropped. -/
theorem run_reading {start : ν} {next last o no lost} {move : D → L.σ × ν → Prog _ _ (Bool × L.σ × ν)} {move' : D → L.σ → Prog _ _ (Bool × L.σ)}
    (f : L.σ × ν → ν) (reads : ∀ a s, last a s.1 (f s) = L.last a s.1) (moved : ∀ d s, move' d s.1 = (fun r => (r.1, r.2.1)) <$> move d s) (A) :
    (reading (late (recorded L start next last) o no lost move) fun s => (s.1, s.2.1, f s.2)).run A = (late L o no lost move').run A := by
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option Bool × L.σ × ν => (s.1, s.2.1)) ?_ (fun x s => ?_) (fun a s => ?_) A).symm
  · refine Eq.symm ((mm ..).trans ?_); exact mm ..
  · obtain ⟨b, s⟩ := s
    rcases x with x | d <;> simp only [reading, late] <;> split_ifs
    · refine Eq.symm ((mm ..).trans ?_); exact mm ..
    · rfl
    · rfl
    · refine (congrArg _ (moved d s)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨_ | b, s⟩ := s
    exacts [rfl, congrArg (_ <$> ·) (reads a s).symm]
end
/-- The solvers of the generator and of the lock, with no record. -/
def bareBlocks := late (Reductions.toBlocks caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)
def bareLock := late (Reductions.toLock caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, k, s.2)) <$> sample (d.move s.1)
theorem blocks_run (B) : toBlocks.run B = bareBlocks.run B :=
  run_reading (L := Reductions.toBlocks caps engine) (start := Freed.start) (next := fun x s r n => n.next s.2.1 r.2.2.1 x)
    (last := fun o s n => (Reductions.toBlocks caps engine).last o (relisted s n.freed)) (o := Sign.Call.isOra) (no := any) (lost := false)
    (move := fun (d : Drift) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (d.move s.1.1.1))
    (move' := fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1))
    (fun s => { s.2 with freed := s.1.2.1.mus }) (fun _ _ => rfl) (fun _ _ => rfl) B
theorem lock_run (B) : toLock.run B = bareLock.run B :=
  run_reading (L := Reductions.toLock caps engine) (start := Freed.start) (next := fun x s r n => n.next s.2.1 r.2.2.1 x)
    (last := fun o s n => (Reductions.toLock caps engine).last o (relisted s n.freed)) (o := Sign.Call.isOra) (no := any) (lost := false)
    (move := fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1))
    (move' := fun (d : Drift) s => (fun k => (true, k, s.2)) <$> sample (d.move s.1))
    (fun s => { s.2 with freed := s.1.2.1.mus }) (fun _ _ => rfl) (fun _ _ => rfl) B

/-! ## Counts -/
theorem blocks_stepped : Stepped toBlocks ora (fun _ => false) (fun _ => 1) 35 :=
  let h := Graupel.Release.blocks_shaped caps engine
  ⟨IdealKeygen.blocks_stepped.1, _, steps_reading (L := IdealKeygen.toBlocks) (steps_late h.2 fun _ _ i _ _ => i) fun _ i => i⟩
theorem lock_stepped : Stepped toLock ora Lock.Call.isOracle id 6 ∧ toLock.Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, _⟩ := Graupel.Release.lock_shaped caps engine
  ⟨⟨IdealKeygen.lock_stepped.1.1, _, steps_reading (L := IdealKeygen.toLock) (steps_late a.2 fun _ _ i _ _ => i) fun _ i => i⟩,
    steps_reading IdealKeygen.lock_stepped.2 fun _ i => i⟩
theorem forger_stepped : Stepped toForger ora (fun _ => true) (max · 1) 18 := stepped_late forger_shaped fun _ _ i => i
section
open Common.Law (Calls)
variable {Q : Type} {R : Q → Type} (C : Sign.Caps) (E : Two.Sign.Engine)
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) {no} (B) :
    Sends (fun _ => false) ((late (Reductions.labelled C E make) Sign.Call.isOra no false
      fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)).run B) C.blocks := by
  refine Pass.sends_layer (profile_late (shaped_profile (Two.Sign.labelled_shaped C E make few).1)) ?_
  exact own_late (L := Reductions.labelled C E make) (move := fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1))
    (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩) (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o _) (Nat.zero_le _)) B
end
theorem blocks_asks (B) : Asks (toBlocks.run B ()) (2 ^ 64) := by
  rw [blocks_run]; exact labelled_sends caps engine _ (fun _ => calls_one _) B ()
end Graupel.IdealKeygen.Opened

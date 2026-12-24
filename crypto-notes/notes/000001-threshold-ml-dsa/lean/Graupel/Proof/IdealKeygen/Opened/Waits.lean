import Graupel.Proof.IdealKeygen.Known
import Graupel.Proof.IdealKeygen.Opened.Plan
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after the ideal key generation, first online round: from the commitments down to stored shares -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Two.Up.Held (Rosters Ask Disks Look floods)
open Graupel.Proof.Up.Held (Ends)
open Graupel.Tamper (any passing controlling soon tardy soonMove tardyMove waits_val waits_ora early_all leftMove rightMove agrees_val Begun
  begun_shared mm)
variable {α β D D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (look : Look S α β) (v : Ends E β)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (tab : D → Up.Table E → Up.Table E)
  (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
/-- The layer control, which takes the choice and the change. -/
abbrev controls (C : Sign.Caps) (lost : α) := relayed (D := D₀) (controlling R N tab C lost) (onBelow Wide.Call.isOra) any id id
  fun (b : ρ) s => (s.1, refill b s.2.1, s.2.2)
theorem waits_le (lost : α) (store : D → Up.Keys E → Store S → Store S) (B) :
    let L := Wide.shares R N C H look v; let L' := Wide.middle R N C H look v
    (Commit.last (Up.seals C E)).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((controls R N tab refill C lost).run B)) ≤
    (Up.Pad.real (pads R N)).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((controls R N tab refill C lost).run B)) := by
  intro L L'
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (counts_control R N C α).profile
  refine (chance_boxed' L (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).trans_le
    (le_of_le_of_eq ?_ (chance_boxed' L' (Up.Pad.real (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s)) (fun _ _ => rfl)
      (fun _ => rfl) _ _ _ _ _).symm)
  refine (chance_relayed' (no := any) (no' := any) (Reductions.control R N C α) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le (le_of_le_of_eq ?_
    (chance_relayed' (no := any) (no' := any) (Reductions.control R N C α) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  refine twice_le (V := Both.Ans (C := C) S) B _ _ ((Up.Part.self _).bare _) ((part R N C H look v).bare _)
    (fun g => worth_mapped (M := soon R N H look v g) ?_ rfl
      (soonMove R N H look v pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := tardy R N H look v g) ?_ rfl
      (tardyMove R N H look v pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    fun g => ?_
  · have l := (fix_comp L (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => (part R N C H look v).pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp L' (Up.Pad.real (pads R N)) ((part R N C H look v).pull g)).trans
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
  refine ahead_all (M := soon R N H look v g) (M' := tardy R N H look v g) (fun x F F' hx le => ?_) (fun _ => rfl)
    (fun c k _ => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := soon R N H look v g) (M' := tardy R N H look v g) (fun x F F' hx le => ?_)
    (fun d q h => ⟨h, waits_val R N H look v g q _ _ _⟩) _
  all_goals cases x <;> first | exact waits_ora R N H look v g _ _ _ _ _ _ _ _ _ _ _ le | cases hx
/-- The layer toHanded, which takes the choice and the change. -/
abbrev imitates (C : Sign.Caps) (lost : α) := relayed (D := D₀) (passing (Reductions.toHanded R N C α) Op.isOra any lost id
  fun (d : D) s => pure (tab d s.1, s.2)) (onBelow Op.isOra) any id id fun (b : ρ) s => (s.1, refill b s.2.1, s.2.2)
open Graupel.Proof.Two.Whole.Wide.Ground in
theorem agrees_le (lowers : Lowers v) (lost : α) (disks : D → Up.Keys E → Disks S → Disks S)
    (table : ∀ d κ, (low d κ).table = tab d κ.table) (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table) (B) :
    let L := Wide.middle R N C H look v; let L' := Wide.holders R C H look v
    (Up.Pad.ideal (pads R N)).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => ((s.1.1, disks d κ s.1.2), s.2)).run ((controls R N tab refill C lost).run B)) ≤
    (once Up.Draws.dist false).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra
      (Prod.map bare id) cut fun d κ s => (s.1, disks d κ s.2)).run ((imitates R N tab refill C lost).run
        ((controls R N tab refill C lost).run B))) := by
  intro L L'
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (counts_control R N C α).profile
  refine (chance_boxed' L (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_boxed' L' (once Up.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).symm)
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.toHanded R N C α) _ (counts_toHanded R N C α).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (Prod.map blank id y.1, (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun y => ?_) _).symm
  swap
  · have e : (Reductions.toHanded R N C α).first (bare y.1.1, y.1.2) = (fun r => (Prod.map blank id r.1, blank r.2.1, r.2.2)) <$>
        (Reductions.toHanded R N C α).first y.1 := rfl
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) e).trans ((congrArg _ (Common.serve_map ..)).trans (mm ..))
  refine (chance_relayed' (no := any) (no' := any) (Reductions.control R N C α) _ pr
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le
    (le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.control R N C α) _ pr
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y : _ × (_ × _) × (_ × _) × _ => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), (blank y.2.2.1.1, y.2.2.1.2), y.2.2.2))
    (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  refine twice_le B _ _ ((Ground.leftPart C R N H look v).bare _) ((Ground.rightPart C R N H look v).bare _)
    (fun g => worth_mapped (M := leftGame R N g H look v) ?_ rfl (leftMove R N H look v pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := rightGame R N g H look v) ?_ rfl (rightMove R N H look v pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    fun g => ?_
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (fix_comp ..))) (none _))
  refine (left_first ..).trans_le (le_of_le_of_eq ?_ (right_first ..).symm)
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [start_table g m]
  have ora (κ₁ T T' x F F') (hx : Whole.Wide.Call.isOra x)
      (le : ∀ r, F (r, (T, empty Option.none), left₀ κ₁ (R.targets.shared (S.whole κ) a).2) ≤
        F' (r, (T, empty Option.none), right₀ T' κ₁ (R.targets.shared (S.whole κ) a).2)) :
      avg ((leftGame R N g H look v).host x ((T, empty Option.none), left₀ κ₁ (R.targets.shared (S.whole κ) a).2)) F ≤
      avg ((rightGame R N g H look v).host x ((T, empty Option.none), right₀ T' κ₁ (R.targets.shared (S.whole κ) a).2)) F' := by
    refine (step_left H look v ⟨R, N, g, κ₁, 0⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ₁, 0⟩ ..).symm)
    cases x <;> try cases hx
    rw [Whole.Wide.answer, val_map, val_map]; exact ora_le _ _ _ rfl le
  refine ahead_all (M := leftGame R N g H look v) (M' := rightGame R N g H look v) (ora κ _ _) (fun _ => rfl)
    (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  refine early_all (M := leftGame R N g H look v) (M' := rightGame R N g H look v) (ora k _ _) (fun d q h => ⟨h, ?_⟩) _
  have := agrees_val R N H look v g lowers (low d k) (keep d k _ (begun_shared R (S.whole κ) a)) q
  rw [table, ← filled c κ k mk] at this
  exact this
omit [Nonempty ρ] in
open Graupel.Proof.Two.Up.Held in
theorem fresh_le (shown) (move : D → Up.Keys E → Store S → Store S) (B) :
    let L := Wide.holders R C H look v; let L' := handedWith R C H look v
    (once Up.Draws.dist true).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra shown cut move).run B) ≤
      Game.chance (keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra shown cut move) B := by
  intro L L'
  refine (Up.once_le Up.Draws.dist _ B).trans (le_of_eq ?_)
  have first : (L.first ()).via (Up.drawing Up.Draws.dist) = raise (L'.first ()) := by
    simp only [L, L', Wide.holders, handedWith, Game.on, raise_lower, Hop.via_bind, Sign.Table.via_via, Sign.Table.via_call,
      Sign.Table.via_sample, Hop.via_pure]; rfl
  have host (x s) : ((Wide.holders R C H look v).host x s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H look v).host x s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Wide.via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((Wide.holders R C H look v).last a s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H look v).last a s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  have map {β γ : Type} {p : Prog (Up.Draws ⊕ L.Z) (Two Up.Draws.Ans L.V) β} {q} (f : β → γ)
      (e : p.via (Up.drawing Up.Draws.dist) = raise (V := L'.V) q) :
      (f <$> p).via (Up.drawing Up.Draws.dist) = raise (f <$> q) := ((Hop.via_map ..).trans (congrArg _ e)).trans (raise_map ..).symm
  have both {β : Type} {c : Prop} {_ : Decidable c} {p p' : Prog (Up.Draws ⊕ L.Z) (Two Up.Draws.Ans L.V) β} {q q'}
      (e' : p'.via (Up.drawing Up.Draws.dist) = raise (V := L'.V) q') (e : p.via (Up.drawing Up.Draws.dist) = raise q) :
      (if c then p else p').via (Up.drawing Up.Draws.dist) = raise (if c then q else q') := by
    by_cases h : c
    · exact (congrArg _ (if_pos h)).trans (e.trans (congrArg raise (if_pos h).symm))
    · exact (congrArg _ (if_neg h)).trans (e'.trans (congrArg raise (if_neg h).symm))
  rw [chance_on, chance_eq]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (congrFun (congr (congr (congrArg play ?_)
    (funext fun x => funext fun ⟨t, b, s⟩ => ?_)) (funext fun a => funext fun ⟨t, b, s⟩ => ?_)) B)
  · exact map _ (map _ (map _ first))
  · rcases x with (x | d) | c
    · exact both rfl (map _ (both rfl (map _ (host ..))))
    · cases b <;> exact both rfl rfl
    · cases t <;> rfl
  · cases b
    exacts [rfl, map _ (last ..)]
end Graupel.IdealKeygen.Opened

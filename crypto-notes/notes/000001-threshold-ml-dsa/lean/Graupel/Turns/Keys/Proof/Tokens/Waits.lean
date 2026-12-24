import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Upward
import Graupel.Turns.Whole.Proof.Pass.Waits
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # After key generation, Graupel with tokens: committed values are chosen at their opening -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Tokens.Wait
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Look)
open Graupel.Proof.Up (avg_under first_under fix_comp fix_on val_call)
open Graupel.Release (against)
open Graupel.Tamper (any early_all)
open Graupel.IdealKeygen (blank chance_boxed' chance_relayed' twice_le worth_mapped ahead_all)
open Graupel.Turns.Whole.Pass.Wait (sooner later)
namespace Waits
variable {D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Tokens.Links S) {C : Sign.Caps} (H : ℕ)
section
variable (g : (z : Both C E) → z.Ans S)
/-- The state of the layer control with no run. -/
abbrev unused : Tokens.Memory S := ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩
/-- The comparison from any keys, table and stored shares, with no run. -/
theorem rest (p) (T κ d) : val (sooner R N H g).host (sooner R N H g).fin p (((T, unused), []), (κ, d, []), .start _, fun _ => none) ≤
    val (later R N H g).host (later R N H g).fin p (((T, unused), []), (κ, d, .start _, fun _ => none), []) := by
  let look : Look S Sign.Output Sign.Output := fun a _ _ => a
  refine val_le_rel (fun s t => s.1 = t.1 ∧ Tokens.Wait.Holding s.1.1.2.run s.2.1.2.1 ∧ Level R N H look (against []) g s.2 t.2) ?_ ?_ p _ _
    ⟨rfl, fun _ _ u => (by cases u), rfl, rfl, rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ => id⟩
  · rintro o ⟨⟨c, l⟩, ⟨κ, d, m⟩, s⟩ ⟨_, ⟨κ', d', m'⟩, t⟩ ⟨rfl, -, e⟩
    obtain rfl : κ = κ' := e.1
    obtain rfl : d = d' := e.2.1
    exact (val_pure ..).trans_le ((last_le R N H look (against (Whole.Pass.freed R κ (Up.Held.added κ.table d.1.e) l)) g (o, c.2.log)
      ((κ, d, m), s) ((κ, d, m'), t) e).trans (Eq.ge (val_pure ..)))
  · rintro x ⟨⟨c, l⟩, s⟩ ⟨_, t⟩ F F' ⟨rfl, h, e⟩ le
    refine ((avg_under ..).trans ((val_map ..).trans (val_map ..))).trans_le
      (le_trans ?_ ((avg_under ..).trans ((val_map ..).trans (val_map ..))).ge)
    exact safe_le (Level R N H look (against []) g) (·.1.2.1) (host_le R N H look (against []) g)
      (fun y s t e h => le y.1 (((c.1, y.2), _), s) (((c.1, y.2), _), t) ⟨rfl, h, e⟩) s t e (answer_safe R N _ x c.2 h)
/-- A call of an oracle gets one answer in both games and changes no state. -/
theorem ora (z) (c L κ d l σ f k m F F') (le : ∀ r, F (r, (c, L), (κ, d, l), σ, f) ≤ F' (r, (c, L), (κ, d, σ, k), m)) :
    avg ((sooner R N H g).host (.ora z) ((c, L), (κ, d, l), σ, f)) F ≤ avg ((later R N H g).host (.ora z) ((c, L), (κ, d, σ, k), m)) F' := by
  refine ((avg_under ..).trans ((val_map ..).trans ((val_map ..).trans (val_map ..)))).trans_le
    (le_trans ?_ ((avg_under ..).trans ((val_map ..).trans ((val_map ..).trans (val_map ..)))).ge)
  refine (val_call _ (Sum.inl (Tokens.Op.ora z)) ..).trans_le (le_trans ?_ (val_call _ (Sum.inl (Tokens.Op.ora z)) ..).ge)
  refine ((avg_under (earlyBox g) (Whole.Pass.shares R N C H) _ (.ora z) ..).trans (val_map ..)).trans_le
    (le_trans ?_ ((avg_under (lateBox R N g) (Whole.Pass.middle R N C H) _ (.ora z) ..).trans (val_map ..)).ge)
  rcases z with z | y
  · exact ((val_map ..).trans ((serves_early R N g).up ..)).trans_le ((le _).trans
      (le_of_eq_of_le (by rfl) ((val_map ..).trans ((serves_late R N g).up ..)).ge))
  · exact ((val_map ..).trans (early_read ..)).trans_le ((avg_le_avg fun _ _ => le _).trans
      (le_of_eq_of_le (by rfl) ((val_map ..).trans (late_read ..)).ge))
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (tab : D → Up.Table E → Up.Table E)
  (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E) [Nonempty ρ]
/-- The layer that lists the locks, which stores the halves and changes its table. -/
abbrev lists (C : Sign.Caps) := IdealKeygen.relayed (D := D₀) (Tamper.passing (Whole.Pass.control R N C) Tokens.Call.isOra any
  ((none, []), []) id fun (d : D) s => pure ((tab d s.1.1, s.1.2), s.2)) (onBelow Tokens.Call.isOra) any id id
  fun (b : ρ) s => (s.1, (refill b s.2.1.1, s.2.1.2), s.2.2)
theorem waits_le (store : D → Up.Keys E → Tokens.Store S → Tokens.Store S) (B) :
    let L := Whole.Pass.shares R N C H; let L' := Whole.Pass.middle R N C H
    (Commit.last (Up.seals C E)).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Tokens.Op.isOra
      (Prod.map blank id) cut fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) ≤
    (Up.Pad.real (Tokens.pads R N)).chance ((IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Tokens.Op.isOra
      (Prod.map blank id) cut fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) := by
  intro L L'
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Whole.Pass.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (Whole.Pass.counts_control R N C).profile
  refine (chance_boxed' L (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).trans_le
    (le_of_le_of_eq ?_ (chance_boxed' L' (Up.Pad.real (Tokens.pads R N)) (fun b s => b && decide (Up.Pad.Clear (Tokens.pads R N) s))
      (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).symm)
  refine (chance_relayed' (no := any) (no' := any) (Whole.Pass.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le
    (le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Whole.Pass.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial)
      _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
      (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := part R N C H (fun (a : Sign.Output) _ _ => a) (against [])
  let q : Up.Part (L'.comp (Up.Pad.real (Tokens.pads R N))) (L.comp (Commit.last (Up.seals C E))).ν := ⟨p.e, p.m, p.inj, p.law⟩
  refine twice_le (V := Both.Ans (C := C) S) B _ _ ((Up.Part.self _).bare _) (q.bare _)
    (fun g => worth_mapped (M := sooner R N H g) ?_ rfl (fun d s => (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2),
      (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := later R N H g) ?_ rfl (fun d s => (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2),
      (low d s.2.1.1, store d s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · have l := (fix_comp L (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => q.pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp L' (Up.Pad.real (Tokens.pads R N)) (q.pull g)).trans
      (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (Tokens.pads R N)).fix _ = lateBox R N g from fix_on ..) e)
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
  have a := serves_early R N g; have b := serves_late R N g
  refine ((first_under ..).trans (first_under ..)).trans_le (le_trans ?_ ((first_under ..).trans (first_under ..)).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine ahead_all (M := sooner R N H g) (M' := later R N H g) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k _ => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := sooner R N H g) (M' := later R N H g) (fun x F F' hx le => ?_) (fun d q h => ⟨h, rest R N H g q _ _ _⟩) _
  all_goals cases x <;> first | exact ora R N H g _ _ _ _ _ _ _ _ _ _ _ _ le | cases hx
end Waits
theorem waits_holds : Waits := fun E F Z o C _ B => Waits.waits_le (rosters E Z C) (links F Z C) 0 Tamper.Change.passes Tamper.Change.low
  Tamper.Change.below (low o) IdealKeygen.halves IdealKeygen.below (store E Z C) B
end Graupel.Turns.Keys.WithTokens

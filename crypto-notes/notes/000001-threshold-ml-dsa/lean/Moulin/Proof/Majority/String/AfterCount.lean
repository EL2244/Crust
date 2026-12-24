import Moulin.Proof.Majority.String.AfterLift
import MoulinUnaided.Proof.Whole.Channels.AfterCount
import MoulinUnaided.Proof.Whole.Channels.AfterFits
import MoulinUnaided.Proof.Whole.Channels.PadCount
open Shared.Gauss.Core Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open MoulinUnaided.Whole.Parts.Layouts (serve_calls draws_calls translate_calls)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log look Costs simSide passes forwards)
open Common (Nothing onBelow)
open Shared.Gauss.Core (calls_map calls_if)
open Moulin.Proof.Chain (spends_any)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α σ τ ι Y Q : Type} {R : Q → Type}

theorem costs_layer {w : Ask G → ℕ} {b : ℕ} (hw : ∀ y, w y ≤ b) (β : ℕ → Reading G) (K) (x : Ask G) (hx : ¬ x.isOra) (log) :
    Costs w (layer β K x log) (w look + b) := by
  have one (y : Ask G) : w y ≤ w look + b := (hw y).trans (Nat.le_add_left _ _)
  rcases x with ⟨x, h⟩ | _ | _
  · cases x with
    | net r j y => exact CheckLayer.costs_layer hw (β r) (K r) (.up ⟨.net r j y, h⟩) hx log
    | ora => exact absurd rfl hx
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact ⟨nofun, one _, fun _ => trivial⟩
  all_goals exact ⟨nofun, one _, fun _ => trivial⟩
theorem naming_calls {h : Rings G ι → (x : Ask G) → τ → Prog Q R (Reply x × τ)} {keep} {e : Q → Bool} {n : ℕ}
    (x : Ask G × Option ι) (z) (c : ∀ l, Law.Calls e (h l x.1 z.2) n) : Law.Calls e (naming h keep x z) n := by
  rcases x with ⟨_ | _ | _, _ | _⟩ <;> first | exact Shared.Gauss.Core.calls_map _ (c _) | trivial
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : Moulin.Engine.M Y)
theorem steps_late (d : Ask G ⊕ Empty → Bool) {n : ℕ} (hd : ∀ y : Ask G, ¬ y.isOra → (d (.inl y)).toNat ≤ n) :
    (late (α := α) ring k).Steps (Ask.isOra ·.1) d (fun _ => True) (2 * n) :=
  ⟨fun _ => spends_any (Shared.Gauss.Core.calls_map _ (Law.calls_mono (draws_calls _) (Nat.zero_le _))), fun x z hx _ =>
    spends_any (Shared.Gauss.Core.calls_map _ (naming_calls x z.2 fun _ => Shared.Gauss.Core.calls_map _
      (Law.calls_mono ((costs_layer (w := fun _ => n) (fun _ => le_rfl) _ _ x.1 hx z.2.2.1).calls
      (fun y _ h => Shared.Gauss.Core.calls_map _ (Hop.calls_call _ (hd y h))) (fun x _ h => by
        cases x <;> first | exact absurd rfl (h _) | trivial | exact fun _ _ => trivial) _) (by omega)))),
    fun _ _ _ => trivial⟩
theorem reads_late : (late (α := α) ring k).Reads (Ask.isOra ·.1) Ask.isOra (fun _ => ()) (fun _ x => forwards x.1) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ⟨hx, le_rfl, fun _ => trivial⟩⟩
  rcases x with ⟨⟨x, h⟩ | _ | _, i⟩ <;> (try cases hx) <;> cases x <;> first | rfl | cases hx
variable (out : α → Sim G → Box.Boxed Output)
theorem reads_own : (own ring k out).Reads (Ask.isOra ·.1) Moulin.Proof.Box.Call.isOra (fun _ => ())
    (fun _ x => passes (fun z => call (R := Two Moulin.Proof.Box.Call.Reply Nothing) (Sum.inl (Moulin.Proof.Box.Call.ora z))) x.1) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with ⟨⟨x, h⟩ | _ | _, i⟩ <;> (try cases hx) <;> cases x <;> try cases hx
  exacts [rfl, ⟨rfl, le_rfl, fun _ => trivial⟩]
theorem steps_own (d : Moulin.Proof.Box.Call ⊕ Empty → Bool) {a b : ℕ} (ha : ∀ z, (d (.inl (.ora z))).toNat ≤ a)
    (hb : ∀ x, ¬ x.isOra → (d (.inl x)).toNat ≤ b) (ho : ∀ c y m, Law.Calls c (out y m) 1) (l : 1 ≤ a * 1024 + b * 32) :
    (own ring k out).Steps (Ask.isOra ·.1) d (fun _ => True) (131 * (a * 1024 + b * 32)) := by
  have side (x : Ask G ⊕ Empty) (m : Sim G) :
      Law.Calls (fun x => d (.inl x)) (simSide x m) ((a * 1024 + b * 32) * (true : Bool).toNat) := by
    rcases x with y | e
    · exact serve_calls (c := fun _ => true) (fun x m => Law.calls_mono (calls_judged ha hb _ x m) (by simp))
        (translate_calls (fun _ _ => le_rfl) y fun _ _ => le_rfl) m
    · exact e.elim
  refine ⟨fun _ => spends_any (Shared.Gauss.Core.calls_map _ (Law.calls_mono (draws_calls _) (Nat.zero_le _))), fun x z hx _ => spends_any
    (calls_below (Shared.Gauss.Core.calls_map _ (naming_calls x z.2 fun _ => Shared.Gauss.Core.calls_map _ ?_))),
    fun y z _ => calls_below (Law.calls_mono (ho _ _ _) (by omega))⟩
  let w (y : Ask G) := (a * 1024 + b * 32) * if y = look then 1 else 130
  refine Law.calls_mono ((costs_layer (w := w) (b := (a * 1024 + b * 32) * 130) (fun y => Nat.mul_le_mul_left _ (by
    split_ifs <;> omega)) _ _ x.1 hx z.2.2.1).calls (fun y s h => Shared.Gauss.Core.calls_map _ (Shared.Gauss.Core.calls_map _ (serve_calls (c := fun _ => true) side ?_ _)))
    (fun x _ h => by cases x <;> first | exact absurd rfl (h _) | trivial | exact fun _ _ _ _ => trivial) _) (by
      simp only [w, if_true]; omega)
  split_ifs with e
  · subst e; exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_iff.2 (((PadLayer.steps_plain (α := α) (n := 1) fun _ _ => le_rfl).host y s.2.1 h trivial).imp fun _ _ _ => trivial)
theorem passing : Passing := fun _ _ _ _ ring k =>
  ⟨⟨⟨_, reads_late ring k⟩, steps_late ring k (n := 0) _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
    steps_late ring k (n := 1) _ fun _ _ => Bool.toNat_le _⟩,
  fun out ho => ⟨⟨_, reads_own ring k out⟩, steps_own ring k out (a := 1) (b := 0) _ (fun _ => le_rfl)
    (fun x h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le) ho (by decide),
    steps_own ring k out (a := 0) (b := 1) _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) ho (by decide)⟩, unlisted_all⟩
end MoulinUnaided.Whole.CheckKeys

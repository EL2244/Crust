import Moulin.Proof.Engine.WholeAdds
import MoulinUnaided.Whole.Pads
open Common.Hop Shared.Gauss.Core MoulinUnaided.Box MoulinUnaided.Whole.Parts.Layouts
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Layouts (Open Small asks tally yields_of)
open Moulin.Engine (Top Tossed)
open Common (Nothing onBelow)
open Shared.Gauss.Core (calls_map calls_if)
open Moulin.Proof.Chain (spends_any)
open Quantum (Yields yields_bind)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type} {d : Ask G ⊕ Empty → Bool} {n : ℕ} (hd : ∀ y : Ask G, ¬ y.isOra → (d (.inl y)).toNat ≤ n)

def passes : (x : Ask G) → Below G (Reply x)
  | .up x => (·, none) <$> pass (.up x) | .coin .. | .gate .. => pure none
theorem reads : (plain (G := G) (α := α)).Reads Ask.isOra Ask.isOra (fun _ => ()) (fun _ => passes) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with ⟨x, h⟩ | _ | _ <;> (try cases hx) <;> cases x <;> try cases hx
  exacts [rfl, ⟨rfl, le_rfl, fun _ => trivial⟩]
include hd
theorem calls_unpads (L : Box.Seen G) (l : List ℕ) : Law.Calls d (unpads L l) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact calls_le (calls_call _ (hd _ nofun)) (fun _ => Shared.Gauss.Core.calls_map _ ih) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem calls_cover (x m k) : Law.Calls d (cover (G := G) x m k) (129 * n) := by
  have mask (y j r L) (l : List ℕ) (h : l.length ≤ 128) : Law.Calls d (mask y j r L l k) (128 * n) :=
    Shared.Gauss.Core.calls_map _ (calls_if (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_unpads hd L l) (Nat.mul_le_mul_right _ h))) fun _ _ => trivial)
  refine calls_le (m := 128 * n) (calls_call _ (hd _ nofun)) (fun v => ?_) (by omega)
  split
  exacts [calls_if (mask _ _ _ _ _ (Nat.zero_le _)) (calls_if (mask _ _ _ _ _ (List.length_take_le _ _)) trivial), trivial]
theorem steps_plain : (plain (G := G) (α := α)).Steps Ask.isOra d (fun _ => True) (130 * n) := by
  refine ⟨fun _ => trivial, fun x k hx _ => spends_any ?_, fun _ _ _ => trivial⟩
  have one : Law.Calls d (pass x) n := calls_call _ (hd x hx)
  rcases x with ⟨x, h⟩ | _ | _
  · cases x
    case net | turn => exact calls_le one (fun _ => calls_cover hd _ _ _) (by omega)
    case unpad => trivial
    all_goals exact Shared.Gauss.Core.calls_map _ (Law.calls_mono one (by omega))
  · exact Shared.Gauss.Core.calls_map _ (Law.calls_mono one (by omega))
  · refine calls_le (m := 0) one (fun f => ?_) (by omega)
    cases f
    exacts [trivial, fun _ _ => trivial]
omit hd
theorem unread_verdict : Unread (verdict (G := G) Unmet) ∧ Unread (verdict (G := G) Unsigned) := by
  have k (New : Box.State G → StoredShare → Bytes → Bytes → Prop) (h : ∀ s : Box.State G, New { s with
      requests := s.requests.map fun a => { a with out2 := none, out3 := none, out4 := none } } = New s) : Unread (verdict New) :=
    fun b s => by cases b <;> simp only [verdict, h]
  exact ⟨k _ fun s => funext₃ fun _ _ _ => propext List.forall_mem_map, k _ fun s => funext₃ fun _ _ _ => propext List.forall_mem_map⟩
theorem passing : Passing := fun _ _ => ⟨⟨_, reads⟩, steps_plain (n := 0) fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
  steps_plain (n := 1) fun _ _ => Bool.toNat_le _, unread_verdict.1, unread_verdict.2, fun _ _ => rfl⟩
theorem open_face : Open (face G) Ask.isOra := by
  refine ⟨fun y h => ?_, fun e n h v x => ?_⟩
  · cases y <;> first | exact ⟨_, rfl⟩ | cases h
  · rcases x with _ | _
    · exact ⟨h _ nofun, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
theorem gated_quiet (z : State G) (text t r) : Law.Calls (fun _ => true) (z.final text t r) 0 ∧
    Leaves (fun y => tally y.2.w.1 = tally r.2.1) (z.final text t r) := by
  unfold State.final
  rcases r.1 with _ | f
  · exact ⟨trivial, rfl⟩
  · refine ⟨fun _ _ => trivial, fun π => ?_⟩
    cases text
    · rfl
    · show tally (shared _ _) = _
      unfold shared; split <;> rfl
theorem stepped_quiet (z : State G) (x r) : Law.Calls (fun _ => true) (z.stepped x r) 0 ∧
    Leaves (fun y => tally y.2.w.1 = tally r.2.1) (z.stepped x r) := by
  unfold State.stepped
  cases trip x r.1 r.2.1
  exacts [⟨trivial, rfl⟩, ⟨fun _ _ => trivial, fun _ => rfl⟩]
theorem small (text : Bool) {last : α → Box.State G → X Bool} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s)) :
    Parts.Layouts.Small (padded text last) Ask.isOra 1024 (tally ·.w.1) := by
  have K := Parts.Layouts.small hl
  have both {β γ : Type} {x} {z : State G} {p : X (β × Box.State G × Tossed (eng G))}
      {f : β × Box.State G × Tossed (eng G) → X (γ × State G)}
      (e₁ : Law.Calls (fun _ => true) p (1024 * x)) (e₂ : Yields p fun r => True ∧ tally r.2.1 ≤ tally z.w.1 + x)
      (h : ∀ r, Law.Calls (fun _ => true) (f r) 0 ∧ Leaves (fun y => tally y.2.w.1 = tally r.2.1) (f r)) :
      Law.Calls (fun _ => true) (p >>= f) (1024 * x) ∧ Yields (p >>= f) fun r => True ∧ tally r.2.w.1 ≤ tally z.w.1 + x :=
    ⟨calls_add (m := 0) e₁ fun r => (h r).1, yields_bind.2 (e₂.imp fun r hr =>
      (yields_of (P := fun y : γ × State G => tally y.2.w.1 = tally r.2.1) (h r).2).imp fun _ e => ⟨trivial, e.trans_le hr.2⟩)⟩
  have all (x : Moulin.Engine.Top (face G)) (z : State G) : Law.Calls (fun _ => true) ((padded text last).around x z) (1024 * (asks x).toNat) ∧
      Yields ((padded text last).around x z) fun r => True ∧ tally r.2.w.1 ≤ tally z.w.1 + (asks x).toNat := by
    rcases x with (⟨y, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩) | _ | ⟨rid, e⟩
    · have a := K.calls (.base (.up ⟨y, h⟩)) z.w
      have b := K.adds (.base (.up ⟨y, h⟩)) z.w
      cases y
      case net | turn => exact both a b fun _ => stepped_quiet ..
      case unpad => exact ⟨trivial, trivial, Nat.le_add_right _ _⟩
      all_goals exact both a b fun _ => ⟨trivial, rfl⟩
    · exact both (K.calls (.base (.coin ρ v)) z.w) (K.adds (.base (.coin ρ v)) z.w) fun _ => ⟨trivial, rfl⟩
    · exact both (K.calls (.base (.gate rid a u out)) z.w) (K.adds (.base (.gate rid a u out)) z.w) fun _ => gated_quiet ..
    · exact ⟨fun _ _ => trivial, fun _ _ => ⟨trivial, le_rfl⟩⟩
    · have := both (f := fun r => z.final text e.t (if text then r.1.map fun f j => (f j).map (unpadded e z.w.1 j) else r.1, r.2.1, z.w.2))
        (K.calls (.enter rid e) z.w) (K.adds (.enter rid e) z.w) fun _ => gated_quiet ..
      erw [show (after last).around (.enter rid e) z.w = _ <$> Join.enter rid e z.w.1 from rfl, bind_map_left] at this
      exact this
  exact ⟨open_face, ⟨fun | .up ⟨.ora z, _⟩ => (·, none) <$> call z
                         | .up x => (answer (.up x) ⟨(.init, []), fun _ => none, 0⟩).bind (.ret ·.1)
                         | .coin .. | .gate .. => pure none, by
      rintro (⟨x, hx⟩ | _ | _) s h <;> try cases h
      cases x <;> try cases h
      exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩⟩, rfl, fun x z => (all x z).1, fun x z => (all x z).2, fun a z => hl a z.w.1⟩
end MoulinUnaided.Whole.PadLayer

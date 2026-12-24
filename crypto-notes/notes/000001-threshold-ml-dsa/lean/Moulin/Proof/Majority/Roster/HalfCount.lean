import Moulin.Proof.Majority.Roster.Half
import Moulin.Proof.Majority.String.AfterCount
open Common.Hop Shared.Gauss.Core Moulin.Engine MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open MoulinUnaided.Whole.Parts.Layouts (draws_calls)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap gap)
open MoulinUnaided.Whole.CheckLayer (forwards)
open MoulinUnaided.Whole.CheckKeys (costs_layer naming_calls)
open Shared.Gauss.Core (calls_map)
open Moulin.Proof.Chain (spends_any)
open Moulin.Proof.Box (Ora X)
variable {G : MoulinUnaided.Box.Setup} {α γ ι Y Q : Type} {R : Q → Type}

theorem calls_via {e : Q → Bool} {f : (z : Ora) → Prog Q R z.Ans} {a : ℕ} (hf : ∀ z, Law.Calls e (f z) a) {p : X γ} {n : ℕ}
    (hp : Law.Calls (fun _ => true) p n) : Law.Calls e (p.via f) (n * a) := by
  induction p generalizing n with
  | ret _ => trivial
  | draw q k ih => exact fun b m => ih b (hp b m)
  | ask z k ih =>
    obtain _ | n := n
    · exact absurd hp.1 (Nat.not_succ_le_zero 0)
    · exact calls_le (hf z) (fun b => ih b (hp.2 b)) (by simp [add_mul, add_comm])
theorem calls_follow (n : Notes G) (x m) : Law.Calls (fun _ => true) (n.follow x m) (if x = look then 0 else 2) := by
  split_ifs with e
  · subst e; trivial
  unfold Notes.follow
  split
  · trivial
  · refine Shared.Gauss.Core.calls_map _ ?_
    unfold next
    split <;> first | trivial | exact ⟨one_le_two, fun _ => trivial⟩ | exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
theorem steps_late (d : MoulinUnaided.Join.Ask G ⊕ Empty → Bool) {a n : ℕ} (ha : ∀ z, (d (.inl (.up ⟨.ora z, trivial⟩))).toNat ≤ a)
    (hd : ∀ y : MoulinUnaided.Join.Ask G, ¬ y.isOra → (d (.inl y)).toNat ≤ n) :
    (late (α := α) ring k).Steps (Ask.isOra ·.1) d (fun _ => True) (2 * (a + n)) := by
  refine ⟨fun _ => spends_any (Shared.Gauss.Core.calls_map _ (Law.calls_mono (draws_calls _) (Nat.zero_le _))), fun x z hx _ =>
    spends_any (Shared.Gauss.Core.calls_map _ (naming_calls x z.2 fun _ => Shared.Gauss.Core.calls_map _ ?_)), fun _ _ _ => trivial⟩
  let w (y : MoulinUnaided.Join.Ask G) := n + (if y = look then 0 else 2) * a
  refine Law.calls_mono ((MoulinUnaided.Whole.CheckKeys.costs_layer (w := w) (b := n + 2 * a) (fun y => ?_) _ _ x.1 hx z.2.2.1).calls (fun y s h => ?_)
    (fun x s h => ?_) _) (by simp only [w, if_true]; omega)
  · simp only [w]; split_ifs <;> omega
  · exact calls_le (calls_call _ (hd y h)) (fun m => Shared.Gauss.Core.calls_map _
      (calls_via (fun z => Shared.Gauss.Core.calls_map _ (calls_call _ (ha z))) (calls_follow s y m))) le_rfl
  · cases x with
    | pass => exact absurd rfl (h _)
    | opening =>
      refine Shared.Gauss.Core.calls_map _ ?_
      split_ifs
      exacts [fun _ _ => trivial, trivial]
    | commit => exact fun _ _ => trivial
    | _ => trivial
theorem reads_late : (late (α := α) ring k).Reads (Ask.isOra ·.1) Ask.isOra (fun _ => ()) (fun _ x => forwards x.1) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ⟨hx, le_rfl, fun _ => trivial⟩⟩
  rcases x with ⟨⟨x, h⟩ | _ | _, i⟩
  · cases x <;> first | rfl | cases hx
  all_goals cases hx
theorem passing : Passing := fun _ _ _ _ ring k =>
  ⟨⟨_, reads_late ring k⟩,
    steps_late ring k (a := 1) (n := 0) _ (fun _ => le_rfl) fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
    steps_late ring k (a := 0) (n := 1) _ (fun _ => le_rfl) fun _ _ => Bool.toNat_le _⟩

theorem calls_none {c c' : Q → Bool} (h : ∀ x, c' x → c x) {p : Prog Q R γ} (hp : Law.Calls c p 0) : Law.Calls c' p 0 := by
  induction p with
  | ret _ => trivial
  | draw q k ih => exact fun b m => ih b (hp b m)
  | ask x k ih =>
    refine ⟨?_, fun b => by simpa using ih b (by simpa using hp.2 b)⟩
    have := hp.1
    cases e : c' x
    · exact le_rfl
    · rw [h x e] at this; exact this
theorem calls_false (p : Prog Q R γ) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret _ => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem strays_of_bare (Whole : Set ι) (x : MoulinUnaided.Join.Ask G × Option ι) (h : bare (Split Whole) x) : strays Whole x := by
  rcases x with ⟨_ | _ | ⟨rid, a, u, out⟩, _ | i⟩ <;> try cases h
  obtain ⟨j, l, n⟩ := of_decide_eq_true h
  have m := mem_sdiff.1 (lead_mem l)
  refine decide_eq_true ⟨fun w => n ⟨m.2, .inl w⟩, fun ρ e => n ⟨m.2, .inr ?_⟩⟩
  have o : a.t.old = G.on ρ := by rw [Task.old, e]; rfl
  rw [o] at l m
  rw [(mem_filter.1 m.1).2]; exact l
theorem meets : Meets := fun G α ι Y ring k ε => by
  refine ⟨fun Whole B h y => calls_none (strays_of_bare Whole) (h y), fun ⟨h0, h1, γ, h2, h3⟩ => ⟨h0, h1, γ, fun y i j h => ?_, h3⟩,
    fun B y => calls_none (fun x h => ?_) (calls_false _)⟩
  · refine le_trans ?_ (h2 y i (G.home j))
    generalize (ring y i).1 = K
    exact single_le_sum (f := fun j => ENNReal.ofReal (gap (K j))) (fun _ _ => zero_le) (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ j, rfl⟩, h.1⟩)
  · have := strays_of_bare Set.univ x h
    rcases x with ⟨_ | _ | _, _ | i⟩ <;> simp [strays] at this
end Moulin.Proof.Half

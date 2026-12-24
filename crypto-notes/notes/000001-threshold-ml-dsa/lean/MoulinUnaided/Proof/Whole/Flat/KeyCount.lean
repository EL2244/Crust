import MoulinUnaided.Proof.Whole.Flat.Count
import MoulinUnaided.Proof.Whole.Flat.KeySplit
open Common.Hop Moulin.Engine.Toss MoulinUnaided.Whole.DigestLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
open Common (Nothing onBelow)
open MoulinUnaided.Whole.Marking (Marks)
open Moulin.Proof.Box (X)
variable {G : Setup} (l : Places)

theorem few_route (idle : Party G × Moulin.Engine.Task (eng G)) (x : Fin 128) (i : ℕ) {y : Ask G} (h : ora G y = false) (m : Marks G) :
    Few (route l idle x i y m) 2 := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | p
  case move.start => exact .ite ((few_send _ rfl).bind fun o => .ite ((few_send _ rfl).map _) (.pure ..)) (.pure ..)
  all_goals exact Lines.few_route l idle x h m
theorem passing : Passing := fun G α l nb last idle x i => by
  have steps (d : Ask G ⊕ Empty → Bool) (k j : ℕ) (up : ∀ q, ¬ ora G q → (d (.inl q)).toNat ≤ k) (le : j * 2048 ≤ k)
      (hj : ∀ z, Law.Calls (fun y => d (.inl y)) (ask l nb last z) j) :
      (apart l nb last idle x i).Steps (ora G) d (fun _ => True) (2 * k) := by
    refine ⟨fun _ => trivial, fun y s hy _ => Law.calls_iff.1 (Moulin.Engine.Toss.calls_map _ ?_), fun _ _ _ => trivial⟩
    have h := few_route l idle x i (Bool.eq_false_iff.2 hy) s.1
    refine Lines.serve_calls (o := fun y : Bool × Ask G => ora G y.2) (fun q t hq => ?_) h.1 h.2
    obtain ⟨_ | _, q⟩ := q
    · refine Law.calls_mono (calls_via (k := j) (flat_calls l nb last false q t hq) fun y => ?_) le
      rcases y with e | z
      exacts [e.elim, Law.calls_mono (up_calls (hj z)) (Nat.mul_one j).ge]
    · exact Moulin.Engine.Toss.calls_map _ (calls_call _ (up q hq))
  refine ⟨⟨fun _ y => call (Sum.inl y), fun s y hy => ?_, fun t y k hy => ⟨hy, le_rfl, fun _ => trivial⟩⟩,
    steps _ 2048 1 (fun q hq => show (ora G q).toNat ≤ 2048 by simp [hq]) le_rfl fun z => (ask_calls l nb last z).1,
    steps _ 1 0 (fun q _ => Bool.toNat_le _) (by simp) fun z => (ask_calls l nb last z).2⟩
  rcases y with ((⟨⟨y, j⟩ | _ | _⟩ | b) | _ | _ | _ | _ | _ | _) | p <;> try cases hy
  · cases y <;> try cases hy
    rfl
  all_goals rfl
end MoulinUnaided.Whole.Lines.Key

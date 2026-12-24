import Refine.MoulinHelped.Core.Proof.Encode.Decode
import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Coordinator.Reply
import Refine.MoulinHelped.Proof.Sign.Round2
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The steps of a batch from the commit point on, as the coordinator follows them -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup}

theorem loading_shape (t' : MoulinHelped.Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    ∃ m k, openMaskedKey t' i key word told = .send m k ∧ m.spread = true ∧ m.lists = true ∧ m.echo = t'.parties ∧
      ∀ c l own, fit G.point t'.parties t'.f l = some own → ∃ m' k', k c l = .send m' k' ∧ m'.lists = decide (i ∈ t'.parties) ∧
        m'.spread = false ∧ m'.echo = t'.parties ∧ ∀ c x a, fit G.point t'.parties t'.f x = some a →
          k' c x = .ask (.matrix key.rho) fun A => .done ⟨key, A, fun k => (cut (2816, 0) (fun k => a (k % (t'.f + 1)) (k / (t'.f + 1))) k).1,
            fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t' x 0) k⟩ := by
  refine ⟨_, _, rfl, ?_, ?_, ?_, fun c l own h => ?_⟩
  rotate_left 3
  · simp only [PartySteps.bind, fitted, h, Option.elim, listing, exchange, Functor.map]
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun c x a h' => ?_⟩
    simp only [Function.comp, PartySteps.bind, h']
    rfl
  all_goals rfl
/-- No word and no packed field: the reply does not read the word or the given pieces. -/
theorem formed_free {l : Link G} {m : Party G → ByteBlame.Parts G} (h : ∀ f ∈ l.fields, routeOf f ≠ .Word ∧ (∀ n, f ≠ .image n ∧ f ≠ .clear n) ∧ ∀ e, f ≠ .packed e)
    (word given) : ByteBlame.formReply l m word given = ByteBlame.formReply l m [] 0 := by
  refine view_ext ?_ (funext fun j => ?_) rfl
  · refine List.flatMap_congr fun ⟨f, n⟩ hx => ?_
    have := h f (List.mem_of_getElem? (mem_zipIdx hx))
    cases f <;> first | rfl | simp_all [routeOf]
  · refine List.flatMap_congr fun ⟨f, n⟩ hx => ?_
    have := h f (List.mem_of_getElem? (mem_zipIdx hx))
    cases f <;> first | rfl | simp_all
end Refine.Helped.Coordinator

import Refine.Aggregate.Witness
/-! # Laws on the crate's files and on the caller's iterator -/
noncomputable section
namespace Refine.Aggregate.Laws
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify aggregate_verify.pins.two_layer
open Aggregate.Reader Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Fidelity.End (fixed)
open _root_.Aggregate core.iter.traits.iterator

/-- Files that pass the test `Unpacks` meet `Tables`, for all fixed parts that start from the crate's keys, ExpandA of FIPS 204 and
the absent key. The test reads no hash. -/
theorem tables (files file P sol) (h : Sha) (u : ∀ p ∈ TWO_LAYER.val, @Unpacks ⟨h, files⟩ file p) (F₀ : Fixed Nw)
    (h1 : F₀.eA = Built.expand) (h2 : F₀.absent = Registry.absent) (h3 : F₀.key = crateKey) :
    Tables files (fixed F₀ file P sol) ∧ Commits (fixed F₀ file P sol) := by
  have key (h' : Sha) := @fixed_meets ⟨h', files⟩ F₀ file P sol h1 h2 (h3 ▸ crateKey_ok) u
  exact ⟨⟨file, fun h' => (key h').2⟩, (key h).1⟩

/-- Each iterator and conversion that return hand over some list, so `Hands` asks no more of a caller. The iterator of a vector,
with the crate's own conversion, hands over the first `n` items of the vector. -/
theorem hands : (∀ {M I : Type} (ar : core.convert.AsRef M api.message.Message) (it : Iterator I (U32 × M)),
      (∀ p, ∃ r, it.next p = ok r) → (∀ m, ∃ f, ar.as_ref m = ok f) → ∀ n p, ∃ l, Hands ar it n p l) ∧
    ∀ n (v : alloc.vec.Vec (U32 × api.message.Message)),
      Hands api.message.Message.Insts.CoreConvertAsRefMessage (IteratorVecIntoIter _) n v (v.val.take n) := by
  refine ⟨fun ar it a b n => ?_, fun n => ?_⟩ <;> induction n with
  | zero => first | exact fun p => ⟨_, .stop p⟩ | exact fun v => .stop _
  | succ n ih => ?_
  · intro p
    obtain ⟨⟨_ | ⟨s, m⟩, p'⟩, e⟩ := a p
    · exact ⟨_, .ended e⟩
    · obtain ⟨f, g⟩ := b m
      exact (ih p').elim fun _ h => ⟨_, .item e g h⟩
  · intro v
    have e : (IteratorVecIntoIter _).next v = alloc.vec.into_iter.IteratorIntoIter.next v := rfl
    unfold alloc.vec.into_iter.IteratorIntoIter.next at e
    split at e <;> rename_i h <;> rw [h]
    · exact .ended e
    · rename_i tl
      exact .item e rfl (by have := ih (.from tl (by grind)); rwa [show (alloc.vec.Vec.from tl _).val = tl by simp] at this)
end Refine.Aggregate.Laws

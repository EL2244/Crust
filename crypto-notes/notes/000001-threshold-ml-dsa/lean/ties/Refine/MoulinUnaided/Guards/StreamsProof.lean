import Refine.MoulinUnaided.Guards.Streams
import Refine.MoulinUnaided.Guards.Proof
import Refine.MoulinUnaided.Proof.StoredTask
/-! # The specification reads each pad and draw under its own name -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Streams
open Common _root_.Moulin _root_.MoulinUnaided Classical

theorem names : Names := by
  refine ⟨by decide +kernel, by decide +kernel, fun a b => by cases a <;> cases b <;> decide +kernel, fun m hm n hn h => ?_, by decide +kernel,
    fun s s' ps ps' h h' e => ?_⟩
  · have v (x) (hx : x < 2 ^ 16) : (le 2 x).map Fin.val = [x % 256, x / 256] := by
      simp [le, pack, List.ofFn_succ]
      omega
    have := (v m hm).symm.trans (h ▸ v n hn)
    simp only [List.cons.injEq] at this
    omega
  · obtain ⟨a, b⟩ := Prod.mk.inj e
    rw [List.append_cancel_left a, encode_same h h' b]
theorem due_ok {α : Type} {o : Option α} {a} (h : due o = .ok a) : a ∈ o := by cases o <;> cases h; rfl
theorem mapM_ok {α β : Type} {f : α → Except Abort β} : ∀ {L : List α} {r}, L.mapM f = .ok r → List.Forall₂ (fun a b => f a = .ok b) L r
  | [], _, h => by cases h; exact .nil
  | a :: L, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, u, h⟩ := Guards.ok_bind h
    obtain ⟨_, v, h⟩ := Guards.ok_bind h
    cases h
    exact .cons u (mapM_ok v)
theorem pads : Pads := fun ε ω O ch => by
  refine ⟨fun _ _ _ _ => rfl, fun s x me h => ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun p E c l i r h => ?_, fun a b c δ r h => ?_,
    fun i j v h => ?_, fun _ => rfl⟩
  · obtain ⟨_, -, h⟩ := Guards.ok_bind h
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨e, a, h⟩ := Guards.ok_bind h
    obtain ⟨f, b, h⟩ := Guards.ok_bind h
    cases h
    exact ⟨e, due_ok a, f, b, rfl⟩
  · obtain ⟨rnd, a, h⟩ := Guards.ok_bind h
    cases h
    exact ⟨rnd, a, rfl, rfl⟩
  · obtain ⟨⟨x, s⟩, a, h⟩ := Guards.ok_bind h
    obtain ⟨y, b, h⟩ := Guards.ok_bind h
    cases h
    exact ⟨s, a, by rw [b]; rfl⟩
theorem draws : Draws := fun ε ω O ch c => by
  refine ⟨fun k step n x f h => ?_, fun k step n x y h => ?_, fun t y h => ?_, fun sid c' h => ?_, fun s x me ne h => ?_,
    fun d f f' i h => by simp only [wideDraw, h], fun ι L r h => ?_, fun K old new r h => (mapM_ok h).imp fun j x h => ?_,
    fun dst com masks wide r h => ?_, fun K E R s l mine r pa h => ?_, rfl⟩
  · obtain ⟨y, a, h⟩ := Guards.ok_bind h
    exact ⟨y, due_ok a, (Except.ok.inj h).symm⟩
  · rw [Coins.bytes] at h
    cases e : c.stream O k step n x <;> rw [e] at h <;> cases h
    exact ⟨_, rfl, rfl⟩
  · obtain ⟨st, a, h⟩ := Guards.ok_bind h
    exact ⟨st, due_ok a, (Except.ok.inj h).symm⟩
  · obtain ⟨st, a, h⟩ := Guards.ok_bind h
    cases h
    exact ⟨st, due_ok a, fun _ => rfl⟩
  · obtain ⟨dk, a, h⟩ := Guards.ok_bind h
    cases h
    rw [if_neg ne] at a
    refine ⟨dk, due_ok a, fun b => ?_⟩
    simp only [show 4 * (2 * slotNo b) = 8 * slotNo b by ring, show 4 * (2 * slotNo b + 1) = 8 * slotNo b + 4 by ring, implies_true, and_self]
  · obtain ⟨l, a, h⟩ := Guards.ok_bind h
    cases h
    rw [List.mapM_cons] at a
    obtain ⟨_, u, a⟩ := Guards.ok_bind a
    obtain ⟨l', v, a⟩ := Guards.ok_bind a
    cases a
    obtain ⟨piece, b, u⟩ := Guards.ok_bind u
    obtain ⟨rnd, d, u⟩ := Guards.ok_bind u
    cases u
    exact ⟨piece, rnd, _, b, d, by rw [tossing, v]; rfl, rfl⟩
  · dsimp only at h ⊢
    split at h <;> cases h
    obtain ⟨f, a, b⟩ := Option.bind_eq_some_iff.1 ‹_›
    refine ⟨f, ?_, b⟩
    revert a
    cases c.stream O .early "kem" _ [] <;> intro a <;> cases a
    rfl
  · obtain ⟨f, a, h⟩ := Guards.ok_bind h
    obtain ⟨p, b, h⟩ := Guards.ok_bind h
    obtain ⟨f', a', h⟩ := Guards.ok_bind h
    obtain ⟨p', b', h⟩ := Guards.ok_bind h
    obtain ⟨ys, d, h⟩ := Guards.ok_bind h
    cases h
    refine ⟨f, f', p, p', ys, a, a', b, b', rfl, (mapM_ok d).imp fun j y h => ?_, fun m => if_pos m⟩
    obtain ⟨v, e, h⟩ := Guards.ok_bind h
    exact ⟨v, e, (Except.ok.inj h).symm⟩
  · simp only [Making.keys, pa, if_true] at h
    obtain ⟨_, -, h⟩ := Guards.ok_bind h
    obtain ⟨f, a, h⟩ := Guards.ok_bind h
    obtain ⟨_, -, h⟩ := Guards.ok_bind h
    obtain ⟨_, -, h⟩ := Guards.ok_bind h
    obtain rfl := Except.ok.inj h
    exact ⟨f, a, rfl⟩
end Refine.MoulinUnaided.Wire.Streams

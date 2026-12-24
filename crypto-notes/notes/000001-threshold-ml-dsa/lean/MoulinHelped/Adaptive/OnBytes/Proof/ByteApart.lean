-- Counterpart under static corruption: `MoulinHelped.Proof.ByteApart`.
import MoulinHelped.Proof.ByteApart
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
open Common Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Byte
open MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Adaptive MoulinHelped.Adaptive.OnBytes
open Moulin.Engine (nth)

def Spot.tag (a : Use × Bool) : Option (String × List Bytes) := (StreamId.input ((a.1, a.2, 0, 0) : StreamId)).map fun p => (p.1, p.2.drop 2)

theorem input_eq (x : StreamId) : x.input = (Spot.tag (x.1, x.2.1)).map fun p => (p.1, [le 2 x.2.2.1, le 2 x.2.2.2] ++ p.2) := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> rfl

theorem tag_inj : ∀ a a' : Use × Bool, Spot.tag a ≠ none → Spot.tag a = Spot.tag a' → a = a' := by decide +kernel

theorem input_inj {x x' : StreamId} {y : String × List Bytes} (h : x.input = some y) (h' : x'.input = some y) : x = x' := by
  rw [input_eq] at h h'
  obtain ⟨u, b, i, j⟩ := x
  obtain ⟨u', b', i', j'⟩ := x'
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 h'
  simp only [Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨e1, ei, ej, e2⟩ := e
  have ht : Spot.tag (u, b) = Spot.tag (u', b') := by rw [hp, hp', Prod.ext e1.symm e2.symm]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (tag_inj _ _ (by rw [hp]; exact Option.some_ne_none _) ht)
  rw [le2_inj ei.symm, le2_inj ej.symm]

theorem tag_ok : ∀ a : Use × Bool, (Spot.tag a).all (fun p => decide (p.1 ∈ labels) && decide (p.2.length ≤ 3) &&
    p.2.all (fun q => decide (q.length ≤ 8))) = true := by decide +kernel

theorem input_ok {z : StreamId} {w : String × List Bytes} (hz : z.input = some w) :
    w.1 ∈ labels ∧ w.2.length ≤ 5 ∧ ∀ p ∈ w.2, p.length ≤ 8 := by
  rw [input_eq] at hz
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hz
  have h := tag_ok (z.1, z.2.1)
  rw [hp] at h
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, by simp; omega, fun q hq => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hq
  rcases hq with rfl | rfl | hq
  · simp [le_length]
  · simp [le_length]
  · exact h3 q hq

theorem input_short {z : StreamId} {w : String × List Bytes} (hz : z.input = some w) : (encode w.2).length < 2 ^ 2037 := by
  obtain ⟨-, h2, h3⟩ := input_ok hz
  refine (encode_length_le _ fun p hp => small_lt (by have := h3 p hp; omega)).trans_lt (small_lt ?_)
  have := List.sum_le_card_nsmul (w.2.map fun p => 256 + p.length) 264 (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := h3 p hp; omega)
  simp only [List.length_map, smul_eq_mul] at this
  omega

theorem inputs_apart : InputsApart := by
  intro x x' y y' hx hx' hl he
  have e1 : y.1 = y'.1 := List.inj_on_of_nodup_map labels_apart (input_ok hx).1 (input_ok hx').1 hl
  have e2 : y.2 = y'.2 := encode_inj _ _ (input_short hx) he
  have : y = y' := Prod.ext e1 e2
  subst this
  exact input_inj hx hx'
end MoulinHelped.Adaptive.OnBytes.Byte

import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LocalHere
import MoulinMajority.Proof.Packed.Base
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Classical Shared.Games
variable {G : Setup} {l : Link G} {f : MoulinMajority.Field G} {b : Bool} {common private' : Bytes} {x : Cut G}

theorem cutBy_pieces {φ : List (Form × ℕ)} {d : Bytes} {p : List Bytes} (h : cutBy φ d = some p) :
    p = pieces (sizes φ) d ∧ formsSize φ = d.length := by
  unfold cutBy at h
  dsimp only at h
  split_ifs at h with c
  refine ⟨(Option.some.inj h).symm, ?_⟩
  rw [← c.1]
  generalize pieces _ d = p at c
  have := c.2
  clear c h
  induction this with
  | nil => rfl
  | cons a _ ih => simp only [formsSize, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, a.1] at ih ⊢; omega
theorem cut_one (hf : l.fields = [f]) (h : cutAt b l common private' = some x) :
    x.cs = ((((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map fun y : Option (Party G) × Form × ℕ => (f, y.1)).zip
      (pieces (sizes (f.common l.task)) common) ∧ formsSize (f.common l.task) = common.length := by
  have e := cut_common_forms l.task [f]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  obtain ⟨rfl, h⟩ := cutBy_pieces hp
  simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map] at h ⊢
  exact ⟨rfl, h⟩
theorem sum_one {s : List (Party G)} {φ : Form} (hf : l.fields = [.sum s φ]) (h : cutAt b l common private' = some x) (l' : Link G)
    (w : Wires G) (a : MoulinMajority.Stream) (c : Bytes) : (l'.common x w a c).sum = unpack φ common := by
  obtain ⟨e, h1⟩ := cut_one hf h
  replace h1 : φ.size = common.length := by simpa [formsSize, Field.common] using h1
  cases s <;> simp [Link.common, Cut.find, e, Field.senders, Field.common, sizes, pieces, h1]
theorem listed_one (hf : l.fields = [f]) (h : cutAt b l common private' = some x) (hn : (f.senders l.task).Nodup)
    (hc : f.common l.task = (f.senders l.task).map fun j => (f.entry l.task j, 0)) (hs : ∀ s φ, f ≠ .sum s φ) (k : ℕ)
    (hk : k < (f.senders l.task).length) : x.listed (f.senders l.task)[k] = some (f, pieceAt (f.common l.task) k common) := by
  have hk' : k < (f.common l.task).length := by simpa [hc] using hk
  rw [Cut.listed, (cut_one hf h).1, pieceAt_pieces _ _ hk', Option.map_eq_some_iff]
  have len := pieces_length (sizes (f.common l.task)) common
  simp only [sizes, List.length_map] at len
  refine ⟨((f, some (f.senders l.task)[k]), _), List.find?_eq_some_iff_getElem.2 ⟨by cases f <;> simp at hs ⊢, k, ?_, ?_, fun j hj => ?_⟩, rfl⟩
  · simp [sizes, len]; omega
  · simp [List.getElem_append_left, hk, sizes]
  · have : j < (f.senders l.task).length := by omega
    simp [List.getElem_append_left, this, hn.getElem_inj_iff, hj.ne]
theorem list_one (hf : l.fields = [f]) (h : cutAt b l common private' = some x) (hn : (f.senders l.task).Nodup)
    (hc : f.common l.task = (f.senders l.task).map fun j => (f.entry l.task j, 0)) (hs : ∀ s φ, f ≠ .sum s φ) {l' : Link G} (ht : l'.task = l.task)
    (w : Wires G) (a : MoulinMajority.Stream) (c : Bytes) (k : ℕ) (hk : k < (f.senders l.task).length) : (l'.common x w a c).list (f.senders l.task)[k] =
      unpack (f.entry l.task (f.senders l.task)[k]) (pieceAt (f.common l.task) k common) := by
  simp only [Link.common, listed_one hf h hn hc hs k hk, Option.elim, ht]
end Refine.MoulinMajorityFull.Check

import Refine.MoulinMajorityFull.Proof.LandedEntry
import Refine.MoulinMajorityFull.Proof.LinkSendListSlots
open Common MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

theorem listParts_cutBy_eq_pieces {l : List (Form × ℕ)} {d : Bytes} {p : List Bytes} (h : cutBy l d = some p) :
    p = pieces (sizes l) d := by
  unfold cutBy at h
  simp only at h
  split_ifs at h
  simpa [sizes] using h.symm

theorem kind_listed {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (h : FieldIs t n kept c f) :
    (c.kind.val = 0 ∨ c.kind.val = 2) ↔ Listed f = true := by
  obtain ⟨-, -, h⟩ := h
  cases f <;> simp only at h <;> (try cases kept) <;> simp [Listed, h.1] <;> split <;> simp

theorem slots_length_eq (t : MoulinMajority.Task G) : ∀ F : List (MoulinMajority.Field G), (commonSlots t F).length = (formsOf (·.common t) F).length
  | [] => by simp [commonSlots, formsOf]
  | f :: F => by
    rw [commonSlots_cons, List.length_append, fieldSlots_length, slots_length_eq t F]
    simp [formsOf]

theorem cutAt_cs {bare : Bool} {l : Link G} {common private' : Bytes} {x : Cut G} (h : cutAt bare l common private' = some x) :
    x.cs = (commonSlots l.task l.fields).zip (pieces (sizes (formsOf (·.common l.task) l.fields)) common) := by
  unfold cutAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cb, hcb, pb, hpb, hx⟩ := h
  simp only [pure, Option.some.injEq] at hx
  subst hx
  have e : ((l.fields.flatMap fun f => ((f.senders l.task).map some ++ [none]).zip (f.common l.task) |>.map (f, ·)).map
      fun x => (x.1, x.2.1)) = commonSlots l.task l.fields := by
    simp [commonSlots, List.map_flatMap, List.map_map, Function.comp_def]
  rw [listParts_cutBy_eq_pieces hcb, cut_common_forms] at *
  simp only [e]

theorem listed_find (x : Cut G) (j : Party G) :
    x.listed j = (x.cs.find? fun y => listedTest j y.1).map fun y => (y.1.1, y.2) := rfl

theorem filter_le_one {α : Type} (p : α → Bool) (F : List α) (h : (F.filter p).length ≤ 1) (i i' : ℕ) (hi : i < F.length)
    (hi' : i' < F.length) (hne : i ≠ i') (hp : p F[i] = true) (hp' : p F[i'] = true) : False := by
  have key : ∀ a b (ha : a < F.length) (hb : b < F.length), a < b → p F[a] = true → p F[b] = true → False := by
    intro a b ha hb hab pa pb
    rw [← List.countP_eq_length_filter] at h
    have e : List.countP p (F.take b ++ F.drop b) = List.countP p (F.take b) + List.countP p (F.drop b) :=
      List.countP_append
    rw [List.take_append_drop] at e
    have m1 : F[a] ∈ F.take b := List.mem_iff_getElem.2 ⟨a, by simp; omega, by simp⟩
    have m2 : F[b] ∈ F.drop b := List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp⟩
    have c1 := List.countP_pos_iff.2 ⟨_, m1, pa⟩
    have c2 := List.countP_pos_iff.2 ⟨_, m2, pb⟩
    omega
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact key i i' hi hi' hl hp hp'
  · exact key i' i hi' hi hl hp' hp

theorem place_idx {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (h : FieldIs t n kept c f)
    (ht : t.Ok) {j : Party G} (hj : j ∈ f.senders t) {me : ℕ} (hme : (allParties t)[me]? = some j) :
    me = (placesOf t c.from).1 + (f.senders t).idxOf j := by
  have hs : sideParties t c.from = f.senders t := h.1
  have hk : (f.senders t).idxOf j < (sideParties t c.from).length := by rw [hs]; exact List.idxOf_lt_length_of_mem hj
  obtain ⟨hq, e⟩ := side_getElem t c.from _ hk
  have e2 : (sideParties t c.from)[(f.senders t).idxOf j] = j := by
    simp only [hs]; exact List.getElem_idxOf _
  obtain ⟨hme', e3⟩ := List.getElem?_eq_some_iff.1 hme
  have := (allParties_nodup ht).getElem_inj_iff.1 (e3.trans (e2.symm.trans e))
  exact this

theorem range_filter_single (n : ℕ) (q : ℕ → Bool) (i0 : ℕ) (hi : i0 < n) (hq : q i0 = true)
    (hu : ∀ i < n, i ≠ i0 → q i = false) : (List.range n).filter q = [i0] := by
  have hmem : ∀ i, i ∈ (List.range n).filter q ↔ i = i0 := fun i => by
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; by_contra ne; rw [hu i h1 ne] at h2; exact Bool.false_ne_true h2
    · rintro rfl; exact ⟨hi, hq⟩
  have hnd : ((List.range n).filter q).Nodup := (List.nodup_range).filter q
  generalize (List.range n).filter q = l at hmem hnd
  match l with
  | [] => exact absurd ((hmem i0).2 rfl) List.not_mem_nil
  | a :: l' =>
    have ha : a = i0 := (hmem a).1 List.mem_cons_self
    cases l' with
    | nil => rw [ha]
    | cons b l'' =>
      have hb : b = i0 := (hmem b).1 (by simp)
      exact absurd (List.mem_cons_self) ((List.nodup_cons.1 hnd).1 ∘ fun h => by rw [ha, ← hb]; exact h)
end Refine.MoulinMajorityFull

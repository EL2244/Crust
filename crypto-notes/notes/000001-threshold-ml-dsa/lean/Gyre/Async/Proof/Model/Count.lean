import Gyre.Async.Statement.Model.Types

namespace Gyre.Async

namespace Committee

variable {P : Type} (r : Committee P)

theorem a_le_f : r.a ≤ r.f := Nat.min_le_left _ _

theorem overlap (h : 2 * r.f + 1 ≤ r.t) {m : ℕ} (hm : m ≤ r.t + r.a) : m + r.f < 2 * r.t := by
  have := r.a_le_f
  omega

end Committee

theorem quorum_inter_card {α : Type} [DecidableEq α] {m t f : ℕ} (hn : m + f < 2 * t) {S A B : Finset α}
    (hS : S.card = m) (hA : A ⊆ S) (hB : B ⊆ S) (hAt : t ≤ A.card) (hBt : t ≤ B.card) :
    f < (A ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_le_card (Finset.union_subset hA hB)
  omega

theorem Alg.countP_le_of_subset {α : Type} {r a : List α} (p : α → Bool) (ha : a.Nodup)
    (har : ∀ x ∈ a, x ∈ r) : a.countP p ≤ r.countP p :=
  (List.subperm_of_subset ha har).countP_le p

theorem Alg.exists_good_of_lt_length {α : Type} {f : ℕ} {r a : List α} (bad : α → Bool)
    (hbad : r.countP bad ≤ f) (ha : a.Nodup) (har : ∀ x ∈ a, x ∈ r) (hat : f < a.length) :
    ∃ x ∈ a, bad x = false := by
  by_contra hcon
  have hall : ∀ x ∈ a, bad x = true := fun x hx => by
    by_contra h
    exact hcon ⟨x, hx, by simpa using h⟩
  have h1 := Alg.countP_le_of_subset bad ha har
  have h2 : a.countP bad = a.length := List.countP_eq_length.2 hall
  omega

theorem Alg.quorum_inter_length {α : Type} [DecidableEq α] {t f : ℕ} {r a b : List α} (hn : r.length + f < 2 * t)
    (hr : r.Nodup) (ha : a.Nodup) (har : ∀ x ∈ a, x ∈ r) (hat : t ≤ a.length)
    (hb : b.Nodup) (hbr : ∀ x ∈ b, x ∈ r) (hbt : t ≤ b.length) :
    f < (a.filter fun x => decide (x ∈ b)).length := by
  have h := quorum_inter_card hn (S := r.toFinset) (A := a.toFinset) (B := b.toFinset)
    (by rw [List.toFinset_card_of_nodup hr])
    (fun x hx => List.mem_toFinset.2 (har x (List.mem_toFinset.1 hx)))
    (fun x hx => List.mem_toFinset.2 (hbr x (List.mem_toFinset.1 hx)))
    (by rw [List.toFinset_card_of_nodup ha]; exact hat)
    (by rw [List.toFinset_card_of_nodup hb]; exact hbt)
  rw [← List.toFinset_card_of_nodup (ha.filter _)]
  convert h using 2
  ext x
  simp

theorem quorum_inter_good {α : Type} {t f : ℕ} {r a b : List α} (bad : α → Bool) (hn : r.length + f < 2 * t)
    (hr : r.Nodup) (hbad : r.countP bad ≤ f)
    (ha : a.Nodup) (har : ∀ x ∈ a, x ∈ r) (hat : t ≤ a.length)
    (hb : b.Nodup) (hbr : ∀ x ∈ b, x ∈ r) (hbt : t ≤ b.length) :
    ∃ x, x ∈ a ∧ x ∈ b ∧ bad x = false := by
  classical
  obtain ⟨x, hx, hg⟩ := Alg.exists_good_of_lt_length bad hbad (ha.filter _)
    (fun x hx => har x (List.mem_filter.1 hx).1)
    (Alg.quorum_inter_length hn hr ha har hat hb hbr hbt)
  have hx' := List.mem_filter.1 hx
  exact ⟨x, hx'.1, by simpa using hx'.2, hg⟩

end Gyre.Async

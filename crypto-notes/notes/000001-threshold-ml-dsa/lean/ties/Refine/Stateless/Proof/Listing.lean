import Refine.Stateless.Statement.Requests
/-! # Facts on valid sessions -/
noncomputable section
namespace Refine.Stateless
open Common _root_.Stateless _root_.Stateless.Sessions Classical

/-- In a rising list whose neighbours on one nonce are consecutive, the attempts of a nonce form an interval. -/
theorem run_range (ν : ℕ) : ∀ l : List (ℕ × ℕ), l.Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) →
    l.IsChain (fun x y => x.1 = y.1 → x.2 + 1 = y.2) →
    ∃ lo, (l.filter (·.1 = ν)).map (·.2) = List.range' lo (l.filter (·.1 = ν)).length
  | [], _, _ => ⟨0, rfl⟩
  | x :: l, hp, hc => by
    obtain ⟨hx, hp⟩ := List.pairwise_cons.1 hp
    obtain ⟨lo, ih⟩ := run_range ν l hp hc.tail
    by_cases h : x.1 = ν
    · refine ⟨x.2, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.length_cons, List.range'_succ]
      congr 1
      cases l with
      | nil => rfl
      | cons y l =>
        by_cases hy : y.1 = ν
        · have e : x.2 + 1 = y.2 := (List.isChain_cons_cons.1 hc).1 (h.trans hy.symm)
          rw [List.filter_cons_of_pos (by simpa using hy), List.map_cons, List.length_cons, List.range'_succ] at ih
          rw [List.filter_cons_of_pos (by simpa using hy), List.map_cons, List.length_cons, List.range'_succ, e]
          obtain ⟨rfl, e'⟩ := List.cons.inj ih
          rw [e']
        · have none : (y :: l).filter (·.1 = ν) = [] := by
            refine List.filter_eq_nil_iff.2 fun z hz => ?_
            have h1 := hx y (by simp)
            rcases List.mem_cons.1 hz with rfl | hz
            · simpa using hy
            · have h2 := (List.pairwise_cons.1 hp).1 z hz
              simp only [decide_eq_true_eq]; omega
          rw [none]; rfl
    · exact ⟨lo, by rwa [List.filter_cons_of_neg (by simpa using h)]⟩

namespace Listing
variable {s : Listing} (h : s.Valid)
include h
theorem Valid.sorted : s.items.Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) := h.2.2.2.2.2.2.2.2.1
theorem Valid.bound {x : ℕ × ℕ} (hx : x ∈ s.items) : x.1 < 1024 ∧ x.2 < 1024 := by
  have := h.2.2.2.2.2.2.2.2.2
  split at this
  · exact ⟨(this.1 x hx).1, (this.1 x hx).2.1⟩
  · exact ⟨(this.2 x hx).1, by rw [(this.2 x hx).2]; omega⟩
theorem Valid.chain : s.items.IsChain (fun x y => x.1 = y.1 → x.2 + 1 = y.2) := by
  have := h.2.2.2.2.2.2.2.2.2
  split at this
  · exact this.2.1
  · refine (List.Pairwise.imp_of_mem (fun {x y} hx hy r e => ?_) h.sorted).isChain
    have h1 := (this.2 x hx).2; have h2 := (this.2 y hy).2; omega
theorem Valid.length_le : s.items.length ≤ 64 := by
  have := h.2.2.2.2.2.2.2.2.2
  split at this
  · obtain ⟨h1, -, h3⟩ := this
    have lo : ∀ x ∈ s.items, s.items.head!.1 ≤ x.1 := by
      have hs := h.sorted
      cases e : s.items with
      | nil => simp
      | cons y l =>
        rw [e] at hs
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · have := (List.pairwise_cons.1 hs).1 x hx; simp only [List.head!_cons]; omega
    set b := s.items.head!.1
    have cover : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, b ≤ x.1 ∧ x.1 < b + 4) → l.length = (l.filter (·.1 = b)).length +
        (l.filter (·.1 = b + 1)).length + (l.filter (·.1 = b + 2)).length + (l.filter (·.1 = b + 3)).length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        have := ih fun y hy => hl y (by simp [hy])
        have hx := hl x (by simp)
        simp only [List.filter_cons, List.length_cons, decide_eq_true_eq]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
    have := cover s.items fun x hx => ⟨lo x hx, (h1 x hx).2.2⟩
    have := h3 b; have := h3 (b + 1); have := h3 (b + 2); have := h3 (b + 3)
    omega
  · omega
omit h in
theorem mem_nonces {ν : ℕ} : ν ∈ s.nonces ↔ ∃ a, (ν, a) ∈ s.items := by simp [nonces]
/-- The listed attempts of a nonce are the interval from the least one. -/
theorem Valid.mem_items {ν a : ℕ} : (ν, a) ∈ s.items ↔
    ν ∈ s.nonces ∧ s.least ν ≤ a ∧ a < s.least ν + (s.items.filter (·.1 = ν)).length := by
  obtain ⟨lo, e⟩ := run_range ν s.items h.sorted h.chain
  have mem : ∀ b, (ν, b) ∈ s.items ↔ lo ≤ b ∧ b < lo + (s.items.filter (·.1 = ν)).length := fun b => by
    rw [← List.mem_range'_1, ← e]; simp
  have least : ν ∈ s.nonces → s.least ν = lo := fun hν => by
    obtain ⟨b, hb⟩ := mem_nonces.1 hν
    have hb := (mem b).1 hb
    have : (List.range' lo (s.items.filter (·.1 = ν)).length).min? = some lo :=
      List.min?_eq_some_iff.2 ⟨List.mem_range'_1.2 (by omega), fun c hc => (List.mem_range'_1.1 hc).1⟩
    rw [Listing.least, e, this]; rfl
  refine ⟨fun ha => ?_, fun ⟨hν, h1⟩ => (mem a).2 (least hν ▸ h1)⟩
  have hν := mem_nonces.2 ⟨a, ha⟩
  exact ⟨hν, least hν ▸ (mem a).1 ha⟩
theorem Valid.least_mem {ν : ℕ} (hν : ν ∈ s.nonces) : (ν, s.least ν) ∈ s.items := by
  obtain ⟨a, ha⟩ := mem_nonces.1 hν
  have := h.mem_items.1 ha
  exact h.mem_items.2 ⟨hν, le_rfl, by omega⟩
theorem Valid.nonce_lt {ν : ℕ} (hν : ν ∈ s.nonces) : ν < 1024 := (h.bound (h.least_mem hν)).1
theorem Valid.least_lt {ν : ℕ} (hν : ν ∈ s.nonces) : s.least ν < 1024 := (h.bound (h.least_mem hν)).2
theorem Valid.listed_val : s.listed.map (fun i => (i.1.val, i.2.val)) = s.items := by
  rw [listed, List.map_map]
  conv_rhs => rw [← List.map_id s.items]
  refine List.map_congr_left fun x hx => ?_
  have := h.bound hx
  simp [Nat.mod_eq_of_lt this.1, Nat.mod_eq_of_lt this.2]
theorem Valid.mem_listed {i : Item} : i ∈ s.listed ↔ (i.1.val, i.2.val) ∈ s.items := by
  rw [← h.listed_val, List.mem_map]
  refine ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, e⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rwa [← Prod.ext (Fin.ext e1) (Fin.ext e2)]
theorem Valid.listed_sorted : s.listed.Pairwise (fun i j => i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2) := by
  have := h.sorted
  rw [← h.listed_val, List.pairwise_map] at this
  exact this.imp fun r => r.imp id fun q => ⟨Fin.ext q.1, q.2⟩
theorem Valid.listed_nodup : s.listed.Nodup :=
  h.listed_sorted.imp fun {i j} r e => by subst e; simp at r
/-- The model lists the attempts that the session lists. -/
theorem Valid.lists_iff {i : Item} : s.model.Lists i ↔ i ∈ s.listed := by
  rw [h.mem_listed, h.mem_items, Session.Lists]
  by_cases hν : i.1.val ∈ s.nonces <;> simp [model, hν]
omit h in
theorem model_items (ν : Index) : s.model.items ν =
    if ν.val ∈ s.nonces then some (s.least ν, s.least ν + (s.items.filter (·.1 = ν.val)).length) else none := rfl
/-- The listed nonces as indices are those of the session. -/
theorem Valid.nonces_val : ((s.listed.map (·.1)).dedup).map Fin.val = s.nonces := by
  rw [← List.dedup_map_of_injective Fin.val_injective, nonces, ← h.listed_val, List.map_map, List.map_map]; rfl
theorem Valid.mem_dedup {ν : Index} : ν ∈ (s.listed.map (·.1)).dedup ↔ (s.model.items ν).isSome := by
  rw [← List.mem_map_of_injective Fin.val_injective, h.nonces_val, model_items]
  split <;> simp [*]
theorem Valid.nonces_sorted : s.nonces.Pairwise (· < ·) := by
  have le : (s.items.map (·.1)).Pairwise (· ≤ ·) := List.pairwise_map.2 (h.sorted.imp fun r => by omega)
  exact ((le.sublist (List.dedup_sublist _)).and (List.nodup_dedup _)).imp fun r => lt_of_le_of_ne r.1 r.2
theorem Valid.dedup_sorted : ((s.listed.map (·.1)).dedup).Pairwise (· < ·) := by
  have := h.nonces_sorted
  rwa [← h.nonces_val, List.pairwise_map] at this
/-- No listed nonce passes the last one. -/
theorem Valid.le_last {ν : ℕ} (hν : ν ∈ s.nonces) : ν ≤ s.nonces.getLast! := by
  have hs := h.nonces_sorted
  rcases List.eq_nil_or_concat s.nonces with e | ⟨l, b, e⟩
  · simp [e] at hν
  · rw [e] at hν hs ⊢
    simp only [List.concat_eq_append, List.pairwise_append, List.mem_append, List.mem_singleton] at hν hs
    have : (l.concat b).getLast! = b := by simp
    rw [this]
    rcases hν with hν | rfl
    · exact (hs.2.2 ν hν b rfl).le
    · exact le_rfl
/-- An interval reaches the last attempt exactly if the session lists that attempt. -/
theorem Valid.last_iff {ν : Index} {r : ℕ × ℕ} (hr : r ∈ s.model.items ν) : 1024 ≤ r.2 ↔ (ν, (1023 : Index)) ∈ s.listed := by
  rw [model_items] at hr
  split at hr
  · rename_i hν
    obtain rfl : _ = r := by simpa using hr
    rw [h.mem_listed, h.mem_items]
    have := h.least_lt hν
    show _ ↔ _ ∧ _ ≤ 1023 ∧ 1023 < _
    simp only [hν, true_and]; omega
  · simp at hr
theorem Valid.roles : s.model.D.val = s.D ∧ s.model.E₁.val = s.E₁ ∧ s.model.E₂.val = s.E₂ :=
  ⟨Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2.1, Nat.mod_eq_of_lt h.2.2.1⟩
theorem Valid.distinct : s.model.Distinct := by
  obtain ⟨e1, e2, e3⟩ := h.roles
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := h
  exact ⟨fun e => h1 (by rw [← e1, ← e2, e]), fun e => h2 (by rw [← e1, ← e3, e]), fun e => h3 (by rw [← e2, ← e3, e])⟩
end Listing

end Refine.Stateless

import Refine.Pingo.Statement.Store
import Refine.Pingo.Proof.Seeds.Make
/-! # Subsets in lexicographic order -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Rp
open List (range range')

theorem mem_lex' (l : List ℕ) (hl : l.Nodup) (c w : ℕ) : w ∈ lex l c ↔ ∃ U : Finset ℕ, U ⊆ l.toFinset ∧ U.card = c ∧ ∑ u ∈ U, 2 ^ u = w := by
  induction l generalizing c w with
  | nil =>
    cases c with
    | zero => simp [lex, eq_comm]
    | succ c => simp [lex]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    cases c with
    | zero => simp [lex, eq_comm]
    | succ c =>
      simp only [lex, List.mem_append, List.mem_map, ih hl, List.toFinset_cons]
      constructor
      · rintro (⟨_, ⟨U, h1, h2, rfl⟩, rfl⟩ | ⟨U, h1, h2, rfl⟩)
        · have : p ∉ U := fun h => hp (List.mem_toFinset.1 (h1 h))
          exact ⟨insert p U, Finset.insert_subset_insert _ h1, by rw [Finset.card_insert_of_notMem this, h2], Finset.sum_insert this⟩
        · exact ⟨U, h1.trans (Finset.subset_insert _ _), h2, rfl⟩
      · rintro ⟨U, h1, h2, rfl⟩
        by_cases c1 : p ∈ U
        · exact .inl ⟨_, ⟨U.erase p, Finset.subset_insert_iff.1 h1, by rw [Finset.card_erase_of_mem c1, h2]; rfl, rfl⟩,
            Finset.add_sum_erase U (2 ^ ·) c1⟩
        · exact .inr ⟨U, (Finset.subset_insert_iff_of_notMem c1).1 h1, h2, rfl⟩
theorem nodup' (l : List ℕ) (hl : l.Nodup) (c : ℕ) : (lex l c).Nodup := by
  induction l generalizing c with
  | nil => cases c <;> simp [lex]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    cases c with
    | zero => simp [lex]
    | succ c =>
      refine List.Nodup.append ((ih hl c).map fun _ _ h => by simpa using h) (ih hl _) fun w h1 h2 => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
      obtain ⟨U, a1, -, rfl⟩ := (mem_lex' l hl _ _).1 hv
      obtain ⟨V, b1, -, b3⟩ := (mem_lex' l hl _ _).1 h2
      have : p ∉ U := fun h => hp (List.mem_toFinset.1 (a1 h))
      rw [← Finset.sum_insert (f := (2 ^ ·)) this] at b3
      have e : V = insert p U := Finset.geomSum_injective (n := 2) le_rfl b3
      exact hp (List.mem_toFinset.1 (b1 (e ▸ Finset.mem_insert_self _ _)))

/-- The same sets as rising lists, among s, s + 1, and so on. -/
def picks (s : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, c + 1 => (picks (s + 1) m c).map (s :: ·) ++ picks (s + 1) m (c + 1)
def mask (p : List ℕ) : ℕ := (p.map (2 ^ ·)).sum
theorem lex_picks (s m c : ℕ) : lex (range' s m) c = (picks s m c).map mask := by
  induction m generalizing s c with
  | zero => cases c <;> simp [lex, picks, mask]
  | succ m ih =>
    cases c with
    | zero => simp [lex, picks, mask]
    | succ c => simp [List.range'_succ, lex, picks, ih, mask, Function.comp_def]
theorem picks_length (s m c : ℕ) : (picks s m c).length ≤ 2 ^ m := by
  induction m generalizing s c with
  | zero => cases c <;> simp [picks]
  | succ m ih =>
    cases c with
    | zero => simp [picks]
    | succ c => have := ih (s + 1) c; have := ih (s + 1) (c + 1); simp [picks]; omega
theorem picks_mem {s m c : ℕ} {p} (h : p ∈ picks s m c) : p.length = c ∧ p.Pairwise (· < ·) ∧ ∀ x ∈ p, s ≤ x ∧ x < s + m := by
  induction m generalizing s c p with
  | zero => cases c <;> simp_all [picks]
  | succ m ih =>
    cases c with
    | zero => simp_all [picks]
    | succ c =>
      rcases List.mem_append.1 h with h | h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        obtain ⟨h1, h2, h3⟩ := ih hq
        refine ⟨by simp [h1], List.pairwise_cons.2 ⟨fun x hx => (h3 x hx).1, h2⟩, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h3 x hx; omega
      · obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨h1, h2, fun x hx => by have := h3 x hx; omega⟩
theorem mask_lt (p : List ℕ) (h : p.Pairwise (· < ·)) (lo x : ℕ) (hx : lo ≤ x) (hp : ∀ y ∈ p, lo ≤ y ∧ y < x) : mask p + 2 ^ lo ≤ 2 ^ x := by
  induction p generalizing lo with
  | nil => simpa [mask] using Nat.pow_le_pow_right (by norm_num) hx
  | cons y r ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have a := hp y (by simp)
    have := ih h2 (y + 1) a.2 fun z hz => ⟨h1 z hz, (hp z (by simp [hz])).2⟩
    have b : 2 ^ lo ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) a.1
    simp only [mask, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- The list after p among n parties. -/
def next (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | x :: r => match next n r with
    | some q => some (x :: q)
    | none => if x + r.length + 1 = n then none else some (range' (x + 1) (r.length + 1))
inductive Walk (n : ℕ) : List ℕ → List (List ℕ) → Prop
  | last {p} : next n p = none → Walk n p [p]
  | step {p q L} : next n p = some q → Walk n q L → Walk n p (p :: L)
theorem next_length {n : ℕ} {p q} (h : next n p = some q) : q.length = p.length := by
  induction p generalizing q with
  | nil => simp [next] at h
  | cons x r ih =>
    simp only [next] at h
    split at h
    · cases h; simp [ih ‹_›]
    · split_ifs at h; cases h; simp
theorem Walk.cons {n : ℕ} {p L} (h : Walk n p L) (x : ℕ) (L' : List (List ℕ))
    (h' : x + p.length + 1 = n ∧ L' = [] ∨ x + p.length + 1 ≠ n ∧ Walk n (range' (x + 1) (p.length + 1)) L') :
    Walk n (x :: p) (L.map (x :: ·) ++ L') := by
  induction h with
  | last e =>
    rcases h' with ⟨a, rfl⟩ | ⟨a, b⟩
    · exact .last (by simp [next, e, a])
    · exact .step (by simp [next, e, a]) b
  | step e _ ih => exact .step (by simp [next, e]) (ih (by rwa [next_length e]))
theorem walk_picks (s m c : ℕ) (h : c ≤ m) : Walk (s + m) (range' s c) (picks s m c) := by
  induction m generalizing s c with
  | zero => obtain rfl : c = 0 := by omega
            exact .last rfl
  | succ m ih =>
    cases c with
    | zero => exact .last rfl
    | succ c =>
      have e : s + (m + 1) = s + 1 + m := by omega
      rw [List.range'_succ, picks, e]
      refine (ih (s + 1) c (by omega)).cons s _ ?_
      rw [List.length_range']
      by_cases c1 : c = m
      · subst c1
        refine .inl ⟨by omega, List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_⟩
        obtain ⟨h1, h2, h3⟩ := picks_mem hq
        have : q.toFinset ⊆ Finset.Ico (s + 1) (s + 1 + c) := fun x hx => Finset.mem_Ico.2 (h3 x (List.mem_toFinset.1 hx))
        have := Finset.card_le_card this
        rw [List.toFinset_card_of_nodup (h2.imp ne_of_lt), h1] at this
        simp at this
      · exact .inr ⟨by omega, ih (s + 1) (c + 1) (by omega)⟩
/-- next by the last place that can rise. -/
theorem next_at (n : ℕ) (p : List ℕ) (a : ℕ) (ha : a ≤ p.length) (h1 : ∀ i, a ≤ i → i < p.length → p[i]! + p.length = n + i)
    (h2 : a = 0 ∨ p[a - 1]! + p.length ≠ n + (a - 1)) :
    next n p = if a = 0 then none else some (p.take (a - 1) ++ range' (p[a - 1]! + 1) (p.length - a + 1)) := by
  induction p generalizing a with
  | nil => obtain rfl : a = 0 := by simpa using ha
           rfl
  | cons x r ih =>
    have t (b : ℕ) (hb : a ≤ b + 1) (i : ℕ) (hi : b ≤ i) (hr : i < r.length) : r[i]! + r.length = n + i := by
      have := h1 (i + 1) (by omega) (by simpa using hr); simp only [List.getElem!_cons_succ, List.length_cons] at this; omega
    rcases a with _ | _ | a
    · have := h1 0 le_rfl (by simp)
      simp only [List.getElem!_cons_zero, List.length_cons] at this
      simp [next, ih 0 (by omega) (t 0 (by omega)) (.inl rfl), show x + r.length + 1 = n by omega]
    · have : x + r.length + 1 ≠ n := by simpa [add_assoc] using h2
      simp [next, ih 0 (by omega) (t 0 (by omega)) (.inl rfl), this]
    · have := ih (a + 1) (by simpa using ha) (t _ le_rfl) (.inr (by
        have := h2.resolve_left (by omega); simp only [Nat.add_sub_cancel, show a + 1 + 1 - 1 = a + 1 from rfl, List.getElem!_cons_succ, List.length_cons] at this ⊢; omega))
      simp [next, this]
end Rp

theorem mem_lex (n c w : ℕ) : w ∈ lex (List.range n) c ↔ ∃ U : Finset (Fin n), U.card = c ∧ word U = w := by
  rw [Rp.mem_lex' _ List.nodup_range]
  constructor
  · rintro ⟨U, h1, h2, rfl⟩
    have h (u) (hu : u ∈ U) : u < n := by simpa using h1 hu
    exact ⟨U.attachFin h, by rw [Finset.card_attachFin, h2], by
      have := Finset.sum_map (U.attachFin h) Fin.valEmbedding (2 ^ ·)
      rw [Finset.map_valEmbedding_attachFin] at this
      exact this.symm⟩
  · rintro ⟨U, h1, rfl⟩
    exact ⟨U.map Fin.valEmbedding, fun u hu => by obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hu; simp, by simpa using h1, by simp [word]⟩
theorem lex_nodup (n c : ℕ) : (lex (List.range n) c).Nodup := Rp.nodup' _ List.nodup_range c

end Refine.Pingo

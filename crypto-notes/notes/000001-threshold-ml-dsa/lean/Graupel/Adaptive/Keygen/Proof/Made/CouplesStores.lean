import Graupel.Adaptive.Keygen.Proof.Made.CouplesMiddle
/-! # Keys from the KEM: the table of the oracle beside the layer's table -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Coupling
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open RoundsKeyed (Naming)
open Graupel.Keygen.Links (Hosting)
set_option linter.unusedSectionVars false
variable {N n : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} (d : Drawn n κ N)

/-! ## Labels -/
def cellOf (l : Label κ N) : K₀ × Label κ N := (κ.decaps (d.1 l.2.1).2 l.2.2.1, l)
/-- The label is that of a capsule that was laid out between two honest parties. -/
def Ours (C : Finset Party) (l : Label κ N) : Prop :=
  l.1 ≠ l.2.1 ∧ l.1.party ∉ C ∧ l.2.1.party ∉ C ∧ ∃ i, (d.2 (l.1, i, l.2.1)).1 = l.2.2.1
variable {d}
theorem cell_inj {l l' : Label κ N} (e : cellOf d l = cellOf d l') : l = l' := congrArg Prod.snd e
theorem pairing_flip (l : Label κ N) : pairing (flip l) = pairing l := by simp [pairing, flip, min_comm, max_comm]
theorem sorted_flip {l : Label κ N} (ne : l.1 ≠ l.2.1) : sorted (flip l) = sorted l := by
  rcases lt_or_gt_of_ne ne with h | h
  · rw [sorted, sorted, if_pos h, if_neg (show ¬ (flip l).1 < (flip l).2.1 from h.not_gt)]; rfl
  · rw [sorted, sorted, if_neg h.not_gt, if_pos (show (flip l).1 < (flip l).2.1 from h)]
theorem sorted_eq {l l' : Label κ N} (e : sorted l' = sorted l) : l' = l ∨ l' = flip l := by
  unfold sorted at e
  split_ifs at e
  exacts [.inl e, .inr e, .inr (congrArg flip e), .inl (congrArg flip e)]
theorem flip_ne {l : Label κ N} (ne : l.1 ≠ l.2.1) : cellOf d l ≠ cellOf d (flip l) := fun e => ne (congrArg Prod.fst (cell_inj e))
theorem party_inj (hN : N ≤ 128) {j p : Seat N} (e : j.party = p.party) : j = p := by
  have := congrArg Fin.val e
  simp only [Net.Seat.party, Fin.val_ofNat] at this
  exact Fin.ext (by omega)
theorem party_lt (hN : N ≤ 128) {j p : Seat N} : j.party < p.party ↔ j < p := by
  simp only [Net.Seat.party, Fin.lt_def, Fin.val_ofNat]
  omega
theorem class_inj (hN : N ≤ 128) {j p j' p' : Seat N} {i i' : Fin n} (ne : p ≠ j) (ne' : p' ≠ j')
    (e : ((min j.party p.party, max j.party p.party), number j i p) = ((min j'.party p'.party, max j'.party p'.party), number j' i' p')) :
    j = j' ∧ i = i' ∧ p = p' := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  obtain ⟨a, a'⟩ := Prod.mk.inj a
  have b := congrArg Fin.val b
  simp only [number] at b
  rcases lt_or_gt_of_ne ne with h | h <;> rcases lt_or_gt_of_ne ne' with h' | h' <;>
    simp only [h, h', h.not_gt, h'.not_gt, if_true, if_false] at b
  · rw [min_eq_right ((party_lt hN).2 h).le, min_eq_right ((party_lt hN).2 h').le] at a
    rw [max_eq_left ((party_lt hN).2 h).le, max_eq_left ((party_lt hN).2 h').le] at a'
    exact ⟨party_inj hN a', Fin.ext (by omega), party_inj hN a⟩
  · omega
  · omega
  · rw [min_eq_left ((party_lt hN).2 h).le, min_eq_left ((party_lt hN).2 h').le] at a
    rw [max_eq_right ((party_lt hN).2 h).le, max_eq_right ((party_lt hN).2 h').le] at a'
    exact ⟨party_inj hN a, Fin.ext (by omega), party_inj hN a'⟩

/-! ## The two tables -/
variable (d) in
structure Stores (K : RoundsKeyed.Keys (2 * n)) (C : Finset Party) (b : Numbers N n κ) (t : K₀ × Label κ N → Option Key)
    (U : (Party × Party) × Fin (2 * n + 1) → Prop) (k : Desk n κ N) (Used : Seat N → Fin n → Seat N → Prop) : Prop where
  fallen : k.fallen = C
  numbers : k.numbers = b
  owed : ∀ o ∈ k.owed, Ours d C o.1.2 ∧ o.1 = cellOf d o.1.2 ∧ b (sorted o.1.2) ≠ none ∧ t o.1 = some (K.1 (pairing o.1.2) o.2.1 - o.2.2)
  rest : ∀ z, (∀ o ∈ k.owed, o.1 ≠ z) → t z = k.table z
  sums : ∀ l x, b (sorted l) = some x → l.1 ≠ l.2.1 →
    ∃ a a', t (cellOf d l) = some a ∧ t (cellOf d (flip l)) = some a' ∧ a' + a = K.1 (pairing l) x
  fresh : ∀ l, t (cellOf d l) ≠ none → Ours d C l → b (sorted l) ≠ none
  used : ∀ y, U y → ∃ j i p, Used j i p ∧ p ≠ j ∧ y = ((min j.party p.party, max j.party p.party), number j i p)
variable {K : RoundsKeyed.Keys (2 * n)} {C : Finset Party} {b : Numbers N n κ} {t : K₀ × Label κ N → Option Key}
  {U : (Party × Party) × Fin (2 * n + 1) → Prop} {k : Desk n κ N} {Used : Seat N → Fin n → Seat N → Prop} (h : Stores d K C b t U k Used)
theorem kept_update {z y : K₀ × Label κ N} {a x : Key} (keep : ∀ x, t z = some x → a = x) (e : t y = some x) : update t z (some a) y = some x := by
  by_cases q : y = z
  · subst q; rw [update_self, keep x e]
  · rw [update_of_ne q, e]
include h
theorem Stores.more {Used' : Seat N → Fin n → Seat N → Prop} (e : ∀ j i p, Used j i p → Used' j i p) : Stores d K C b t U k Used' :=
  { h with used := fun y m => let ⟨j, i, p, a, r⟩ := h.used y m; ⟨j, i, p, e _ _ _ a, r⟩ }
theorem Stores.holds (w) : Stores d K C b t U { k with holds := w } Used := { h with }
theorem Stores.read {z : K₀ × Label κ N} {a : Key} (keep : ∀ x, t z = some x → a = x)
    (ok : ∀ l, z = cellOf d l → Ours d C l → b (sorted l) ≠ none) :
    Stores d K C b (update t z (some a)) U { k with table := update k.table z (some a) } Used where
  fallen := h.fallen
  numbers := h.numbers
  owed o m := let ⟨x, y, u, v⟩ := h.owed o m; ⟨x, y, u, kept_update keep v⟩
  rest y m := by
    by_cases q : y = z
    · subst q; simp
    · simp only [update_of_ne q]; exact h.rest y m
  sums l x e ne := let ⟨a, a', u, v, w⟩ := h.sums l x e ne; ⟨a, a', kept_update keep u, kept_update keep v, w⟩
  fresh l m o := by
    by_cases q : cellOf d l = z
    · exact ok l q.symm o
    · rw [update_of_ne q] at m; exact h.fresh l m o
  used := h.used
theorem Stores.free {l : Label κ N} (e : ¬ Ours d C l ∨ b (sorted l) = none) : ∀ o ∈ k.owed, o.1 ≠ cellOf d l := fun o m q => by
  obtain ⟨x, y, u, -⟩ := h.owed o m
  obtain rfl := cell_inj (y.symm.trans q)
  exact e.elim (· x) u
theorem Stores.register {j p : Seat N} {i : Fin n} {l : Label κ N} (ends : l.1 = j ∧ l.2.1 = p) (ours : Ours d C l) (new : b (sorted l) = none)
    {a : Key} (keep : ∀ x, t (cellOf d (flip l)) = some x → a = x) :
    Stores d K C (update b (sorted l) (some (number j i p)))
      (update (update t (cellOf d (flip l)) (some a)) (cellOf d l) (some (K.1 (pairing l) (number j i p) - a)))
      (update U (pairing l, number j i p) True)
      { k with table := update k.table (cellOf d (flip l)) (some a), numbers := update k.numbers (sorted l) (some (number j i p))
               owed := (cellOf d l, number j i p, a) :: k.owed } fun j' i' p' => Used j' i' p' ∨ j' = j ∧ i' = i ∧ p' = p := by
  have empty : t (cellOf d l) = none := by_contra fun m => h.fresh l m ours new
  have kept {y x} (e : t y = some x) : update (update t (cellOf d (flip l)) (some a)) (cellOf d l) (some (K.1 (pairing l) (number j i p) - a)) y =
      some x := by rw [update_of_ne (fun q => by rw [q, empty] at e; cases e), kept_update keep e]
  have grows {y} (e : b y ≠ none) : update b (sorted l) (some (number j i p)) y ≠ none := by
    by_cases q : y = sorted l
    · rw [q, update_self]; nofun
    · rwa [update_of_ne q]
  refine ⟨h.fallen, by rw [h.numbers], fun o m => ?_, fun z m => ?_, fun l' x e ne => ?_, fun l' m o => ?_, fun y m => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨ours, rfl, by simp [cellOf], update_self ..⟩
    · obtain ⟨x, y, u, v⟩ := h.owed o m; exact ⟨x, y, grows u, kept v⟩
  · rw [update_of_ne (m _ List.mem_cons_self).symm]
    by_cases q : z = cellOf d (flip l)
    · subst q; simp
    · simp only [update_of_ne q]; exact h.rest z fun o e => m o (List.mem_cons_of_mem _ e)
  · by_cases q : sorted l' = sorted l
    · rw [q, update_self] at e
      obtain rfl := Option.some.inj e
      rcases sorted_eq q with rfl | rfl
      · exact ⟨_, a, update_self .., by rw [update_of_ne (flip_ne ours.1).symm, update_self], add_sub_cancel ..⟩
      · exact ⟨a, _, by rw [update_of_ne (flip_ne ours.1).symm, update_self], update_self .., by rw [pairing_flip, sub_add_cancel]⟩
    · rw [update_of_ne q] at e
      obtain ⟨y, y', u, v, w⟩ := h.sums l' x e ne
      exact ⟨y, y', kept u, kept v, w⟩
  · by_cases q : sorted l' = sorted l
    · rw [q, update_self]; nofun
    · have a₁ : cellOf d l' ≠ cellOf d l := fun e => q (by rw [cell_inj e])
      have a₂ : cellOf d l' ≠ cellOf d (flip l) := fun e => q (by rw [cell_inj e, sorted_flip ours.1])
      rw [update_of_ne a₁, update_of_ne a₂] at m
      exact grows (h.fresh l' m o)
  · by_cases q : y = (pairing l, number j i p)
    · obtain ⟨rfl, rfl⟩ := ends
      exact ⟨_, i, _, .inr ⟨rfl, rfl, rfl⟩, ours.1.symm, q⟩
    · rw [update_of_ne q] at m
      obtain ⟨j', i', p', u, v⟩ := h.used y m
      exact ⟨j', i', p', .inl u, v⟩
theorem Stores.fall (hN : N ≤ 128) (j : Seat N) : Stores d K (insert j.party C) b t U (k.fall j fun i => K.1 (min i j.party, max i j.party)) Used := by
  have less {l} (o : Ours d (insert j.party C) l) : Ours d C l :=
    ⟨o.1, fun m => o.2.1 (mem_insert_of_mem m), fun m => o.2.2.1 (mem_insert_of_mem m), o.2.2.2⟩
  refine ⟨by rw [← h.fallen]; rfl, h.numbers, fun o m => ?_, fun z m => ?_, h.sums, fun l m o => h.fresh l m (less o), h.used⟩
  · obtain ⟨m, q⟩ := List.mem_filter.1 m
    obtain ⟨x, y⟩ := h.owed o m
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or] at q
    exact ⟨⟨x.1, fun e => (mem_insert.1 e).elim (fun e => q.1 (party_inj hN e)) x.2.1,
      fun e => (mem_insert.1 e).elim (fun e => q.2 (party_inj hN e)) x.2.2.1, x.2.2.2⟩, y⟩
  · unfold Desk.fall
    dsimp only
    refine Eq.symm ((foldl_update t k.table (fun o : (K₀ × Label κ N) × Fin (2 * n + 1) × Key => o.1) _ _ (fun o e => ?_) z).trans ?_)
    · obtain ⟨e, q⟩ := List.mem_filter.1 e
      rw [(h.owed o e).2.2.2, pairing]
      simp only [decide_eq_true_eq] at q
      split_ifs with u
      · rw [u, min_comm, max_comm]
      · rw [q.resolve_left u]
    · split_ifs with e
      · rfl
      · refine (h.rest z fun o u q => ?_).symm
        by_cases v : o.1.2.1 = j ∨ o.1.2.2.1 = j
        · exact e ⟨o, List.mem_filter.2 ⟨u, by simpa using v⟩, q⟩
        · exact m o (List.mem_filter.2 ⟨u, by simpa using v⟩) q
end Graupel.Adaptive.Keygen.Made.Coupling

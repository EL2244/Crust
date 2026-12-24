import Pingo.Game.Inner.Ledger.Seats
import Pingo.Seeds.Proof.Sharing

/-! # Pingo: merged tapes

How `merge` reads at each kind of group, and what reads only the tapes of groups with a corrupt member (`Agree`). -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {L : Layout Γ} {T T' : Tapes Γ} {H H' : Hid Γ}

/-! ## Groups -/
@[simp] theorem mem_group {U : Sets Γ.row.T Γ.row.f} {p : Place Γ} : L.S p ∈ L.group U ↔ p ∉ U.1 := by
  simp [Layout.group, Seeds.group]
theorem group_injective (L : Layout Γ) : Injective L.group := fun U V e => Subtype.ext <| Finset.ext fun p => by
  rw [← not_iff_not, ← mem_group (L := L), ← mem_group (L := L), e]
theorem card_group (L : Layout Γ) (U : Sets Γ.row.T Γ.row.f) : #(L.group U) = Γ.row.T - Γ.row.f := by
  simp [Layout.group, Seeds.group, card_compl, U.2]
theorem disjoint_group {U : Sets Γ.row.T Γ.row.f} : Disjoint (L.group U) C ↔ Hidden (Seeds.within L.S.toEmbedding C) U := by
  rw [hidden_iff, disjoint_left]
  refine ⟨fun h p c => by_contra fun n => h (mem_group.2 n) c, fun h i hi c => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hi
  exact mem_compl.1 hp (h p c)
theorem group_ne_pair (r : Lasting.OnLine Γ.row) (L : Layout Γ) (U : Sets Γ.row.T Γ.row.f) (a b : Party Γ) : L.group U ≠ {a, b} := fun e => by
  have := card_group L U; have := (sized r).half; have := (sized r).two
  have : #(L.group U) ≤ 2 := e ▸ card_le_two
  omega
theorem disjoint_pair {a b : Party Γ} : Disjoint {a, b} C ↔ a ∉ C ∧ b ∉ C := by simp
theorem pair_inj {p q p' q' : Place Γ} (h : p < q) (h' : p' < q') (e : ({L.S p, L.S q} : Finset _) = {L.S p', L.S q'}) :
    (p, q) = (p', q') := by
  have a : L.S p ∈ ({L.S p', L.S q'} : Finset _) := e ▸ mem_insert_self ..
  have b : L.S q ∈ ({L.S p', L.S q'} : Finset _) := e ▸ by simp
  have c : L.S p' ∈ ({L.S p, L.S q} : Finset _) := e ▸ mem_insert_self ..
  have d : L.S q' ∈ ({L.S p, L.S q} : Finset _) := e ▸ by simp
  simp only [mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at *
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

/-! ## The cases of `merge` -/
theorem merge_known {G : Finset (Party Γ)} (h : ¬ Disjoint G C) : merge C L T H G = T G := funext fun _ => if_pos h
theorem merge_hidden {U : Sets Γ.row.T Γ.row.f} (h : Hidden (Seeds.within L.S.toEmbedding C) U) (c : Cell Γ) :
    merge C L T H (L.group U) c = H c (.inl U) := by
  have e : ∃ V, L.group U = L.group V := ⟨U, rfl⟩
  rw [merge, if_neg (not_not.2 (disjoint_group.2 h)), dif_pos e, ← group_injective L e.choose_spec]
theorem merge_group (U : Sets Γ.row.T Γ.row.f) (c : Cell Γ) : merge C L T H (L.group U) c =
    if Hidden (Seeds.within L.S.toEmbedding C) U then H c (.inl U) else T (L.group U) c := by
  split_ifs with h
  · exact merge_hidden h c
  · rw [merge_known (mt disjoint_group.1 h)]
theorem merge_pair (r : Lasting.OnLine Γ.row) {p q : Place Γ} (h : p < q) (hp : L.S p ∉ C) (hq : L.S q ∉ C) (c : Cell Γ) :
    merge C L T H {L.S p, L.S q} c = H c (.inr (p, q)) := by
  have e : ∃ x : Place Γ × Place Γ, x.1 < x.2 ∧ ({L.S p, L.S q} : Finset _) = {L.S x.1, L.S x.2} := ⟨(p, q), h, rfl⟩
  rw [merge, if_neg (not_not.2 (disjoint_pair.2 ⟨hp, hq⟩)), dif_neg fun ⟨U, u⟩ => group_ne_pair r L U _ _ u.symm, dif_pos e,
    pair_inj h e.choose_spec.1 e.choose_spec.2]
theorem merge_pair' (r : Lasting.OnLine Γ.row) {p q : Place Γ} (h : q < p) (hp : L.S p ∉ C) (hq : L.S q ∉ C) (c : Cell Γ) :
    merge C L T H {L.S p, L.S q} c = H c (.inr (q, p)) := by rw [pair_comm, merge_pair r h hq hp]
theorem merge_pair_ne (r : Lasting.OnLine Γ.row) {p q : Place Γ} (h : p ≠ q) (hp : L.S p ∉ C) (hq : L.S q ∉ C) (c : Cell Γ) :
    merge C L T H {L.S p, L.S q} c = H c (.inr (min p q, max p q)) := by
  rcases h.lt_or_gt with h | h
  · rw [merge_pair r h hp hq, min_eq_left h.le, max_eq_right h.le]
  · rw [merge_pair' r h hp hq, min_eq_right h.le, max_eq_left h.le]
theorem merge_other {G : Finset (Party Γ)} (h : ∀ U, G ≠ L.group U) (h' : ∀ p q, p < q → G ≠ {L.S p, L.S q}) :
    merge C L T H G = T G := funext fun c => by
  rw [merge, dif_neg fun ⟨U, e⟩ => h U e, dif_neg fun ⟨x, l, e⟩ => h' _ _ l e, ite_self]
theorem merge_self (r : Lasting.OnLine Γ.row) (i : Party Γ) : merge C L T H {i, i} = T {i, i} :=
  merge_other (fun U e => group_ne_pair r L U _ _ e.symm) fun p q l e => by
    have a : L.S p ∈ ({i, i} : Finset _) := e ▸ mem_insert_self ..
    have b : L.S q ∈ ({i, i} : Finset _) := e ▸ by simp
    simp only [mem_insert, mem_singleton, or_self] at a b
    exact l.ne (L.S.injective (a.trans b.symm))
/-- A cell of the merged tapes reads that cell alone. -/
theorem merge_congr {c : Cell Γ} (h : H c = H' c) {G : Finset (Party Γ)} (t : T G c = T' G c) :
    merge C L T H G c = merge C L T' H' G c := by simp only [merge, h, t]

/-! ## Cells of sets and of pairs -/
theorem cellsAt_merge (c : Cell Γ) (U : Sets Γ.row.T Γ.row.f) : cellsAt (merge C L T H) L c U =
    if Hidden (Seeds.within L.S.toEmbedding C) U then H c (.inl U) else cellsAt T L c U := merge_group U c
theorem cellsAt_merge_mix (c : Cell Γ) : cellsAt (merge C L T H) L c =
    Seeds.mixSets (Seeds.within L.S.toEmbedding C) (cellsAt T L c) fun U => H c (.inl U) := funext (cellsAt_merge c)
theorem cellsAt_merge_hidden {U : Sets Γ.row.T Γ.row.f} (h : Hidden (Seeds.within L.S.toEmbedding C) U) (c : Cell Γ) :
    cellsAt (merge C L T H) L c U = H c (.inl U) := merge_hidden h c
theorem cellsAt_merge_known {U : Sets Γ.row.T Γ.row.f} (h : ¬ Hidden (Seeds.within L.S.toEmbedding C) U) (c : Cell Γ) :
    cellsAt (merge C L T H) L c U = cellsAt T L c U := by rw [cellsAt_merge, if_neg h]
theorem cellsAt_merge_congr {c : Cell Γ} (h : ∀ U, H c (.inl U) = H' c (.inl U)) :
    cellsAt (merge C L T H) L c = cellsAt (merge C L T H') L c := funext fun U => by simp only [cellsAt_merge, h]
theorem piecesAt_merge (x : Masked Γ) (U : Sets Γ.row.T Γ.row.f) : piecesAt (merge C L T H) L x U =
    if Hidden (Seeds.within L.S.toEmbedding C) U then Masks.read (x.size + 43) (Masks.fill (H (.piece x) (.inl U))) 0
    else piecesAt T L x U := by
  rw [piecesAt, cellsAt_merge]; split_ifs <;> rfl
theorem piecesAt_merge_congr {x : Masked Γ} (h : ∀ U, H (.piece x) (.inl U) = H' (.piece x) (.inl U)) :
    piecesAt (merge C L T H) L x = piecesAt (merge C L T H') L x := funext fun U => by simp only [piecesAt_merge, h]
theorem bitsAt_merge (pid : Dig) (b k : Serial) (p : Place Γ) (m : Fin 13) (U : Sets Γ.row.T Γ.row.f) :
    bitsAt (merge C L T H) L pid b k p m U = if Hidden (Seeds.within L.S.toEmbedding C) U then H (.bit pid b k p m) (.inl U)
      else bitsAt T L pid b k p m U := cellsAt_merge _ U
theorem pairAt_comm (c : Cell Γ) (p q : Place Γ) : pairAt T L c p q = pairAt T L c q p := by rw [pairAt, pair_comm]; rfl
theorem pairAt_merge_known {p q : Place Γ} (h : L.S p ∈ C ∨ L.S q ∈ C) (c : Cell Γ) :
    pairAt (merge C L T H) L c p q = pairAt T L c p q :=
  congrFun (merge_known fun d => h.elim (disjoint_pair.1 d).1 (disjoint_pair.1 d).2) c
theorem pairAt_merge_lt (r : Lasting.OnLine Γ.row) {p q : Place Γ} (h : p < q) (c : Cell Γ) :
    pairAt (merge C L T H) L c p q = if L.S p ∉ C ∧ L.S q ∉ C then H c (.inr (p, q)) else pairAt T L c p q := by
  split_ifs with a
  · exact merge_pair r h a.1 a.2 c
  · exact pairAt_merge_known (by tauto) c
theorem pairAt_merge (r : Lasting.OnLine Γ.row) (p q : Place Γ) (c : Cell Γ) : pairAt (merge C L T H) L c p q =
    if L.S p ∉ C ∧ L.S q ∉ C ∧ p ≠ q then H c (.inr (min p q, max p q)) else pairAt T L c p q := by
  split_ifs with a
  · exact merge_pair_ne r a.2.2 a.1 a.2.1 c
  · by_cases e : p = q
    · subst e; exact congrFun (merge_self r _) c
    · exact pairAt_merge_known (by tauto) c
/-- The pads read only the entries at a lower and a higher place. -/
theorem pads_congr {n : ℕ} {Y : Type} [AddCommGroup Y] {A : Finset (Fin n)} {m m' : Fin n → Fin n → Y} {j : Fin n}
    (h : ∀ l ∈ A, (j < l → m j l = m' j l) ∧ (l < j → m l j = m' l j)) : Seeds.pads A m j = Seeds.pads A m' j :=
  sum_congr rfl fun l hl => by
    split_ifs with a b
    · exact (h l hl).1 a
    · rw [(h l hl).2 b]
    · rfl
theorem mixPairs_lt (r : Lasting.OnLine Γ.row) {p q : Place Γ} (h : p < q) (c : Cell Γ) : pairAt (merge C L T H) L c p q =
    Seeds.mixPairs (Seeds.within L.S.toEmbedding C) (pairAt T L c) (fun p q => H c (.inr (p, q))) p q := by
  simp only [pairAt_merge_lt r h, Seeds.mixPairs, mem_within]
theorem pads_merge_elem (r : Lasting.OnLine Γ.row) (x : Elem Γ) (A : Finset (Place Γ)) (j : Place Γ) :
    Seeds.pads (Γ := F) A (pairAt (merge C L T H) L (.elem x)) j = Seeds.pads (Γ := F) A
      (Seeds.mixPairs (Seeds.within L.S.toEmbedding C) (pairAt T L (.elem x)) fun p q => H (.elem x) (.inr (p, q))) j :=
  pads_congr fun _ _ => ⟨fun h => mixPairs_lt r h _, fun h => mixPairs_lt r h _⟩
theorem pads_merge_mask (r : Lasting.OnLine Γ.row) (vw : Dig) (A : Finset (Place Γ)) (j : Place Γ) :
    Seeds.pads (Γ := Vec 5 Fq) A (pairAt (merge C L T H) L (.mask vw)) j = Seeds.pads (Γ := Vec 5 Fq) A
      (Seeds.mixPairs (Seeds.within L.S.toEmbedding C) (pairAt T L (.mask vw)) fun p q => H (.mask vw) (.inr (p, q))) j :=
  pads_congr fun _ _ => ⟨fun h => mixPairs_lt r h _, fun h => mixPairs_lt r h _⟩

/-! ## One piece apart -/
theorem value_without_split {n f : ℕ} {R : Type} [AddCommMonoid R] {j : Fin n} {V : Sets n f} (h : j ∉ V.1) (x : Sets n f → R) :
    value (without j x) = value (without j fun U => if U = V then 0 else x U) + x V := by
  have : x V = ∑ U, if U = V then x V else 0 := by simp
  rw [this, value, value, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases e : U = V
  · subst e; simp [without, h]
  · simp [without, e]
theorem value_split {n f : ℕ} {R : Type} [AddCommMonoid R] (V : Sets n f) (x : Sets n f → R) :
    value x = value (fun U => if U = V then 0 else x U) + x V := by
  have : x V = ∑ U, if U = V then x V else 0 := by simp
  rw [this, value, value, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases e : U = V
  · subst e; simp
  · simp [e]
theorem others_congr {j : Place Γ} {x y : Sets Γ.row.T Γ.row.f → ℤ} (h : ∀ U, j ∉ U.1 → ¬ L.kept C j U → x U = y U) :
    others C L j x = others C L j y := congrArg value <| Seeds.Proof.without_congr fun U u => by
  split_ifs with k
  · rfl
  · exact h U u k
theorem others_eq (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {j : Place Γ} (hj : L.S j ∉ C) (x : Sets Γ.row.T Γ.row.f → ℤ) :
    others C L j x = value (without j fun U => if U = keptSet r C L j then 0 else x U) := by
  simp only [others, kept_iff r few hj]
/-- A value known to an honest place is the kept piece plus the others. -/
theorem value_without_eq (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {j : Place Γ} (hj : L.S j ∉ C) (x : Sets Γ.row.T Γ.row.f → ℤ) :
    value (without j x) = others C L j x + x (keptSet r C L j) := by
  rw [others_eq r few hj, ← value_without_split (not_mem_keptSet r few hj)]
end Pingo.Game

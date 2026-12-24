import Moulin.Proof.Engine.TossGain
import Moulin.Proof.Engine.TossTidy
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G}

def _root_.MoulinUnaided.Whole.BaseView (l : Opened G) (e : Echo) (d : Digest G) : Prop :=
  (e.pieces d.1 \ G.C).Nonempty ∧ ∀ i ∈ e.pieces d.1 \ G.C, (l.lookup (i, e, d)).isSome
def Opened.Keyed (l : Opened G) : Prop := ∀ j e d, (l.lookup (j, e, d)).isSome → Digest.under d e = d
variable (ρ : Rules G)
structure Match (κ : Reader G) (l : Opened G) (b : Book G) (w : World G) (o : Lot ρ → Option (Val G)) : Prop where
  tidy : w.Tidy ρ
  sent : ∀ j e d, (l.lookup (j, e, d)).isSome → e ≠ .final ∧ (w.tag e d j).isSome
  keyed : Opened.Keyed l
  drawn : ∀ e d, MoulinUnaided.Whole.BaseView l e d → ∃ v, o (lot ρ e d) = some v ∧ b.set (spot κ l e d) = some v
  born : ∀ k, (o k).isSome → ∃ e d, MoulinUnaided.Whole.BaseView l e d ∧ lot ρ e d = k
  count : b.count = #{k | (o k).isSome}
  few : ∃ S : Finset (Point G), #S ≤ b.count ∧ ∀ p, (b.set p).isSome → p ∈ S
variable {ρ} {κ : Reader G} {b : Book G} {w w' : World G} {o : Lot ρ → Option (Val G)} {l : Opened G}
  {e e' : Echo} {d d' : Digest G} {j : Party G} {x : Piece} {p : Point G} {v : Val G}

theorem match_empty (h : ρ.Ok) : Match ρ κ [] .empty (.empty : World G) fun _ => none :=
  have no (e d) : ¬ MoulinUnaided.Whole.BaseView ([] : Opened G) e d := fun ⟨⟨i, hi⟩, h⟩ => by simpa using h i hi
  ⟨tidy_empty h, by simp, by simp [Opened.Keyed], fun e d h => (no e d h).elim, by simp, by simp [Book.empty],
    ∅, Nat.zero_le _, by simp [Book.empty]⟩
theorem held_of_sent (h : ∀ j e d, (l.lookup (j, e, d)).isSome → e ≠ .final ∧ (w.tag e d j).isSome) (hf : MoulinUnaided.Whole.BaseView l e d) :
    w.Held e d :=
  ⟨(h _ _ _ (hf.2 _ hf.1.choose_spec)).1, hf.1, fun j hj => (h _ _ _ (hf.2 j hj)).2⟩
theorem Opened.Keyed.full (h : l.Keyed) (hf : MoulinUnaided.Whole.BaseView l e d) : d.under e = d := h _ _ _ (hf.2 _ hf.1.choose_spec)
theorem Opened.Keyed.cons (h : l.Keyed) (hu : d.under e = d) : Opened.Keyed (((j, e, d), x) :: l) := fun j' e' d' h' => by
  by_cases hk : (j', e', d') = (j, e, d)
  · cases hk; exact hu
  · rw [List.lookup_cons, beq_false_of_ne hk] at h'; exact h _ _ _ h'
theorem Match.held (M : Match ρ κ l b w o) (hf : MoulinUnaided.Whole.BaseView l e d) : w.Held e d := held_of_sent M.sent hf
theorem Match.moves {s} {y : Move F} (M : Match ρ κ l b w o) (h : Moves ρ s (real ρ s) y w w') : Match ρ κ l b w' o :=
  { M with tidy := M.tidy.moves h, sent := fun j e d hj => ⟨(M.sent j e d hj).1, h.grows.isSome_tag (M.sent j e d hj).2⟩ }
theorem Match.fix (M : Match ρ κ l b w o) (e d v) : Match ρ κ l b (w.fix e d v) o :=
  { M with tidy := M.tidy.fix e d v, sent := fun j e d hj => by simpa using M.sent j e d hj }

theorem lookup_cons_ne {α β : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) (y : β) (t : List (α × β)) :
    List.lookup a ((b, y) :: t) = List.lookup a t := by
  rw [List.lookup_cons, beq_false_of_ne h]
theorem Match.table (M : Match ρ κ l b w o) (T) : Match ρ κ l { b with table := T } w o := { M with }

theorem lookup_opened (h : ¬ (e' = e ∧ d' = d)) (i : Party G) :
    List.lookup (i, e', d') (((j, e, d), x) :: l) = l.lookup (i, e', d') :=
  lookup_cons_ne (fun h' => h (Prod.mk.inj (Prod.mk.inj h').2)) _ _
theorem full_other (h : ¬ (e' = e ∧ d' = d)) : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e' d' ↔ MoulinUnaided.Whole.BaseView l e' d' := by
  simp only [MoulinUnaided.Whole.BaseView, lookup_opened h]
theorem spot_other (h : ¬ (e' = e ∧ d' = d)) : spot κ (((j, e, d), x) :: l) e' d' = spot κ l e' d' := by
  simp only [spot, lookup_opened h]
theorem not_full (hj : j ∈ e.pieces d.1 \ G.C) (hn : l.lookup (j, e, d) = none) : ¬ MoulinUnaided.Whole.BaseView l e d :=
  fun h => by simpa [hn] using h.2 j hj
theorem full_any (x' : Piece) (h : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) : MoulinUnaided.Whole.BaseView (((j, e, d), x') :: l) e d :=
  ⟨h.1, fun i hi => by
    by_cases hij : i = j
    · subst hij; simp
    · have := h.2 i hi
      rwa [lookup_cons_ne (fun h' => hij (Prod.mk.inj h').1)] at this ⊢⟩
theorem sent_cons (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (j' e' d')
    (h : (List.lookup (j', e', d') (((j, e, d), x) :: l)).isSome) : e' ≠ .final ∧ (w.tag e' d' j').isSome := by
  by_cases hk : (j', e', d') = (j, e, d)
  · cases hk; exact ⟨he, ht⟩
  · rw [lookup_cons_ne hk] at h; exact M.sent _ _ _ h
theorem Match.opening (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (hu : d.under e = d)
    (h0 : ¬ MoulinUnaided.Whole.BaseView l e d) (h1 : ¬ MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) : Match ρ κ (((j, e, d), x) :: l) b w o := by
  have same (e' d') : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e' d' ↔ MoulinUnaided.Whole.BaseView l e' d' := by
    by_cases h : e' = e ∧ d' = d
    · obtain ⟨rfl, rfl⟩ := h; simp [h0, h1]
    · exact full_other h
  refine ⟨M.tidy, sent_cons M he ht, M.keyed.cons hu, fun e' d' h => ?_, fun k hk => ?_, M.count, M.few⟩
  · rw [spot_other fun ⟨h2, h3⟩ => h0 (h2 ▸ h3 ▸ (same ..).1 h)]; exact M.drawn _ _ ((same ..).1 h)
  · simpa only [same] using M.born k hk
theorem Match.lot_last (hG : G.Ok) (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (hu : d.under e = d)
    (h0 : ¬ MoulinUnaided.Whole.BaseView l e d) (h1 : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) (h : MoulinUnaided.Whole.BaseView l e' d') :
    lot ρ e' d' ≠ lot ρ e d := fun hl => by
  obtain ⟨rfl, hd⟩ := M.tidy.lot_inj hG (M.held h) (held_of_sent (sent_cons M he ht) h1) hl
  rw [M.keyed.full h, hu] at hd
  exact h0 (hd ▸ h)
theorem Match.none_last (hG : G.Ok) (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (hu : d.under e = d)
    (h0 : ¬ MoulinUnaided.Whole.BaseView l e d) (h1 : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) : o (lot ρ e d) = none := by
  rw [← Option.not_isSome_iff_eq_none]
  intro h
  obtain ⟨e', d', h', hl⟩ := M.born _ h
  exact M.lot_last hG he ht hu h0 h1 h' hl
theorem Match.last (hG : G.Ok) (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (hu : d.under e = d)
    (h0 : ¬ MoulinUnaided.Whole.BaseView l e d) (h1 : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) (hp : b.set (spot κ (((j, e, d), x) :: l) e d) = none)
    (y : Val G) : Match ρ κ (((j, e, d), x) :: l)
      ⟨b.count + 1, update b.set (spot κ (((j, e, d), x) :: l) e d) (some y), b.table⟩ w (update o (lot ρ e d) (some y)) := by
  have ho := M.none_last hG he ht hu h0 h1
  refine ⟨M.tidy, sent_cons M he ht, M.keyed.cons hu, fun e' d' h => ?_, fun k hk => ?_, ?_, ?_⟩
  · by_cases hn : e' = e ∧ d' = d
    · obtain ⟨rfl, rfl⟩ := hn; exact ⟨y, update_self .., update_self ..⟩
    · have h' := (full_other hn).1 h
      have hl := M.lot_last hG he ht hu h0 h1 h'
      rw [update_of_ne hl, spot_other hn]
      exact (M.drawn _ _ h').imp fun v hv => ⟨hv.1, (update_of_ne (fun hs => by rw [← hs, hv.2] at hp; cases hp) _ _).trans hv.2⟩
  · by_cases hl : k = lot ρ e d
    · exact ⟨e, d, h1, hl.symm⟩
    · rw [update_of_ne hl] at hk
      obtain ⟨e', d', h', hl'⟩ := M.born k hk
      exact ⟨e', d', (full_other fun ⟨h2, h3⟩ => h0 (h2 ▸ h3 ▸ h')).2 h', hl'⟩
  · rw [M.count, ← card_insert_of_notMem (a := lot ρ e d) (by simp [ho])]
    refine congrArg card (Finset.ext fun k => ?_)
    by_cases hl : k = lot ρ e d <;> simp [hl]
  · obtain ⟨S, hS, hm⟩ := M.few
    refine ⟨insert (spot κ (((j, e, d), x) :: l) e d) S, (card_insert_le _ _).trans (Nat.succ_le_succ hS), fun p h => ?_⟩
    by_cases e : p = spot κ (((j, e, d), x) :: l) e d
    · exact e ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (hm p ((congrArg Option.isSome (update_of_ne e (some y) b.set)).symm.trans h))
theorem Match.room (hG : G.Ok) (M : Match ρ κ l b w o) (he : e ≠ .final) (ht : (w.tag e d j).isSome) (hu : d.under e = d)
    (h0 : ¬ MoulinUnaided.Whole.BaseView l e d) (h1 : MoulinUnaided.Whole.BaseView (((j, e, d), x) :: l) e d) : b.count < 4 * ρ.nb := by
  rw [M.count, ← Nat.succ_le_iff, Nat.succ_eq_add_one, ← card_insert_of_notMem (a := lot ρ e d) (by simp [M.none_last hG he ht hu h0 h1])]
  refine (card_le_card (t := (univ ×ˢ {.one, .two, .three, .four}).image fun y : Fin ρ.nb × Echo => (some y.1, y.2))
    fun k hk => ?_).trans (card_image_le.trans ?_)
  · obtain ⟨e, d, hf, rfl⟩ : ∃ e d, w.Held e d ∧ lot ρ e d = k := (mem_insert.1 hk).elim
      (fun h => ⟨e, d, held_of_sent (sent_cons M he ht) h1, h.symm⟩) fun h =>
        let ⟨e, d, hf, h⟩ := M.born k (mem_filter.1 h).2; ⟨e, d, M.held hf, h⟩
    obtain ⟨c, -, hc, -, -, -, hl⟩ := M.tidy.lot_head hG hf
    refine mem_image.2 ⟨(⟨c, hc⟩, e), mem_product.2 ⟨mem_univ _, ?_⟩, (hl e).symm⟩
    have := hf.1
    cases e <;> simp at this ⊢
  · rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ card_le_four
theorem spot_injective (hj : j ∈ e.pieces d.1 \ G.C) : Injective fun x : Piece => spot κ (((j, e, d), x) :: l) e d :=
  fun x x' h => by
    have h' := congrArg (·.2.2) h
    have rest (x : Piece) : ∑ i ∈ (e.pieces d.1).erase j, (if i ∈ G.C then pledged κ e d i else
        (List.lookup (i, e, d) (((j, e, d), x) :: l)).getD 0) =
        ∑ i ∈ (e.pieces d.1).erase j, if i ∈ G.C then pledged κ e d i else (l.lookup (i, e, d)).getD 0 :=
      sum_congr rfl fun i hi => by rw [lookup_cons_ne fun h' => ne_of_mem_erase hi (Prod.mk.inj h').1]
    simp only [spot, point, ← add_sum_erase _ _ (mem_sdiff.1 hj).1, rest, (mem_sdiff.1 hj).2, if_false] at h'
    simpa using h'
theorem Match.met (M : Match ρ κ l b w o) {f : Piece → Point G} (hf : Injective f) :
    mean (unif Piece) (fun x => if (b.set (f x)).isSome then 1 else 0) ≤ b.count / 2 ^ 512 := by
  obtain ⟨S, hS, hm⟩ := M.few
  simp only [mean, tsum_fintype, PMF.uniformOfFintype_apply, card_piece, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine mul_le_mul_left ?_ _
  exact_mod_cast (card_le_card_of_injOn f (fun x hx => hm _ (mem_filter.1 hx).2) hf.injOn).trans hS
end Moulin.Engine

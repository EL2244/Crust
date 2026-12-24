import CoordinatorProg.RListA
/-! What the steps leave alone. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

/-- Only the entries of parties differ. -/
def Slotwise (D E : PhaseCoord) : Prop := ∃ g, E = { D with partySlot := g }
theorem tw_fold {F : PhaseCoord → Place → PhaseCoord} (h : ∀ D v, Slotwise D (F D v)) : ∀ (l : List Place) (D : PhaseCoord), Slotwise D (l.foldl F D)
  | [], D => ⟨D.partySlot, rfl⟩
  | v :: l, D => by
    obtain ⟨g, e⟩ := h D v
    obtain ⟨g', e'⟩ := tw_fold h l (F D v)
    exact ⟨g', by rw [List.foldl_cons, e', e]⟩
theorem tw_peel (D : PhaseCoord) (v : Place) : Slotwise D (peel o s D v) := by
  unfold peel; dsimp only; split
  · exact ⟨_, rfl⟩
  · exact ⟨D.partySlot, rfl⟩
theorem tw_row (D : PhaseCoord) (v : Place) : Slotwise D (row o s D j v) := by
  unfold row; dsimp only; split
  · exact ⟨D.partySlot, rfl⟩
  · split <;> exact ⟨_, rfl⟩
/-- The late coin, the challenges and the signature are the same. -/
def Still (D E : PhaseCoord) : Prop := E.C 0 = D.C 0 ∧ E.picks = D.picks ∧ E.sig = D.sig
theorem Still.trans {E E' : PhaseCoord} (a : Still D E) (b : Still E E') : Still D E' := ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩
theorem Slotwise.still {E : PhaseCoord} (h : Slotwise D E) : Still D E := by obtain ⟨g, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
theorem tw_sift : (sift s D k).picks = D.picks ∧ (sift s D k).sig = D.sig ∧ (k ≠ 0 ∨ D.C 0 ≠ none → Still D (sift s D k)) := by
  unfold sift; dsimp only; split
  · next c e =>
    refine ⟨rfl, rfl, fun z => ⟨?_, rfl, rfl⟩⟩
    by_cases k0 : 0 = k
    · subst k0
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (z.resolve_left fun x => x rfl)
      rw [hy, Option.some_or] at e
      exact (hy.trans e).symm
    · exact if_neg k0
  · exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem tw_level : Still D (level o s D j) := by
  have a := (tw_sift (s := s) (D := D) (k := 2 + j)).2.2 (.inl (by omega))
  unfold Out.level; dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact a
  split
  · exact a
  split
  · exact a
  refine a.trans (Still.trans ?_ (tw_fold tw_row _ _).still)
  split <;> exact ⟨rfl, rfl, rfl⟩
theorem tw_levels : ∀ (l : List Nat) (D : PhaseCoord), Still D (l.foldl (level o s) D)
  | [], _ => ⟨rfl, rfl, rfl⟩
  | _ :: l, _ => tw_level.trans (tw_levels l _)
theorem tw_pick : (pick o s D).C = D.C ∧ (pick o s D).partySlot = D.partySlot ∧ (pick o s D).sig = D.sig := by
  unfold Out.pick; split <;> exact ⟨rfl, rfl, rfl⟩
theorem tw_gather : (gather o s D).C = D.C ∧ (gather o s D).picks = D.picks := by
  unfold gather; dsimp only; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩
theorem Picks.of {E : PhaseCoord} (P : Picks D pc) (e : E.picks = D.picks) : Picks E pc := by unfold Picks at *; rw [e]; exact P
theorem Sg.of {E : PhaseCoord} (P : Sg D sig) (e : E.sig = D.sig) : Sg E sig := by unfold Sg at *; rw [e]; exact P
theorem Offs.of {E : PhaseCoord} (P : Offs o s D ks) (e : E.C 0 = D.C 0) : Offs o s E ks := by unfold Offs wtOf val at *; rw [e]; exact P
theorem Cached.of {E : PhaseCoord} (P : Cached o s D ks) (e : E.C 0 = D.C 0) (e' : E.picks = D.picks) : Cached o s E ks :=
  ⟨P.1, P.2.1, fun z => ⟨e ▸ (P.2.2 (e' ▸ z)).1, (P.2.2 (e' ▸ z)).2.of e⟩⟩
theorem Offs.cached (P : Offs o s D ks) (c : (D.C 0).isSome) : Cached o s D ks := ⟨P.1, P.2.1, fun _ => ⟨c, P⟩⟩
theorem tw_step (H : Hd o s hd) (F : PhaseCoord → Place → PhaseCoord) : (u < s.S.length → (s.S.take (u + 1)).foldl F D = F ((s.S.take u).foldl F D) (s.at u)) ∧
    (¬ u < s.S.length → (s.S.take (u + 1)).foldl F D = (s.S.take u).foldl F D) :=
  ⟨fun c => by rw [H.take c, List.foldl_append]; rfl, fun c => by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]⟩
theorem St.chalIxs (G : St s D st) {g : Nat} {d v : Bool} (sz : b.size = 16) (bb : Bnd b 256) (e0 : rd b 0 = g) (e1 : rd b 1 = d.toNat) (e2 : rd b 2 = v.toNat)
    (hg : g ≤ 8 ∧ (g < 6 → g < 2 * s.n)) (e : ∀ t, 2 < t → rd b t = rd st t) : St s { D with chalIx := g, done := d, void := v } b := by
  refine ⟨sz, bb, ⟨e0, e1, e2, ?_⟩, hg, fun k hk => ?_, G.known.2⟩
  · simp only [e, Nat.reduceLT]; exact G.nums.2.2.2
  · rw [e _ (by omega)]; exact G.known.1 k hk
theorem tw_val (v : FP) : (v.val = 0 ↔ v = 0) ∧ (v.val = 1 ↔ v = 1) ∧ (v.val = 16291530648 ↔ v = -1) := by
  have a : ∀ (c : FP) n, c.val = n → (v.val = n ↔ v = c) := fun c n h => ⟨fun e => val_inj (e.trans h.symm), fun e => e ▸ h⟩
  exact ⟨a _ _ Zp.val_zero, a _ _ (by decide +kernel), a _ _ (by decide +kernel)⟩
theorem tw_bool {v : Bool} {r : Nat} (e : r = v.toNat) : (r = 0 ↔ ¬ v = true) ∧ (r = 1 ↔ v = true) := by subst e; cases v <;> simp
/-- The first value of list 1 + j at 0. -/
theorem tw_zero (H : Hd o s hd) (L : Lists s D cb) (hj : j < 3) (c : (D.C (1 + j)).isSome) :
    j = 0 ∨ Num.le (slice cb (10320 * (1 + j)) 8).toList 0 8 = 0 ↔ j = 0 ∨ val D (1 + j) 0 = [0] := by
  refine Decidable.or_congr_right' fun z => ?_
  have e := L.head H (j := j - 1) (u := 0) (by omega) (Nat.zero_le _)
  rw [show 2 + (j - 1) = 1 + j by omega] at e
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 c
  have l := (L.2.2 (1 + j) (by omega)).1 g hg 0
  rw [Sheet.len, if_neg (by omega), if_neg (by omega)] at l
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 l
  have v : val D (1 + j) 0 = [y] := by rw [val, hg]; exact hy
  rw [show ptAt s 0 = 0 from rfl, v] at e
  rw [v, show Num.le (slice cb (10320 * (1 + j)) 8).toList 0 8 = y.val from e, (tw_val y).1]
  simp
end Threshold.RPf

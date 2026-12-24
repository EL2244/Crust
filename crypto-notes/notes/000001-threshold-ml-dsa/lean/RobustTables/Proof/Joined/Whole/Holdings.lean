import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Both.RowsHand

/-! # The points that descriptions give to a holder -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Holding'
variable (X : Rules F C C') (src : Sources Y)
/-- The points from the listed batches. -/
def learned (W : World J.toJoint C) (l : p.Party) : Mine F :=
  src.batches.zipIdx.foldl (fun (m : Mine F) d => learn Y m d.1.rid d.1.order.crew (d.1.result X (W.streams d.2) l)) fun _ => {}
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem fold_learn {ι κ : Type} (rid : ι → F.Dg) (S : ι → Finset p.Party) (out : κ → ι → (F.setting C C').Result) (y : Item) (l : List ι) (m : κ → Mine F) :
    ((∀ x ∈ l, ∀ i, ¬ Y.At (rid x) (S x) i y) ∧ ∀ k, l.foldl (fun (m : Mine F) x => learn Y m (rid x) (S x) (out k x)) (m k) (some y) = m k (some y)) ∨
    ∃ x ∈ l, ∃ h : ∃ i, Y.At (rid x) (S x) i y, ∀ k, l.foldl (fun (m : Mine F) x => learn Y m (rid x) (S x) (out k x)) (m k) (some y) = owned (out k x) h.choose y := by
  induction l generalizing m with
  | nil => exact .inl ⟨nofun, fun _ => rfl⟩
  | cons x l ih =>
    rcases ih fun k => learn Y (m k) (rid x) (S x) (out k x) with ⟨a, b⟩ | ⟨z, a, b⟩
    · by_cases h : ∃ i, Y.At (rid x) (S x) i y
      · exact .inr ⟨x, List.mem_cons_self, h, fun k => (b k).trans (dif_pos h)⟩
      · exact .inl ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e i c => h ⟨i, e ▸ c⟩) (a z), fun k => (b k).trans (dif_neg h)⟩
    · exact .inr ⟨z, List.mem_cons_of_mem _ a, b⟩
/-- An item lies in no listed batch, or its points are those of one listed batch, at all holders and on all streams. -/
theorem learned_cases (y : Item) : ((∀ d ∈ src.batches, ∀ i, ¬ Y.At d.rid d.order.crew i y) ∧ ∀ (W : World J.toJoint C) l, learned X src W l (some y) = {}) ∨
    ∃ (d : Told F) (n : ℕ), src.batches[n]? = some d ∧ ∃ h : ∃ i, Y.At d.rid d.order.crew i y, ∀ (W : World J.toJoint C) l, learned X src W l (some y) = owned (d.result X (W.streams n) l) h.choose y := by
  rcases fold_learn (Y := Y) (κ := World J.toJoint C × p.Party) (fun d : Told F × ℕ => d.1.rid) (·.1.order.crew) (fun k d => d.1.result X (k.1.streams d.2) k.2) y
    src.batches.zipIdx fun _ _ => {} with ⟨a, b⟩ | ⟨x, a, h, b⟩
  · refine .inl ⟨fun d hd => ?_, fun W l => b (W, l)⟩
    obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 hd
    exact a (d, n) (List.mem_zipIdx_iff_getElem?.2 e)
  · exact .inr ⟨x.1, x.2, List.mem_zipIdx_iff_getElem?.1 a, h, fun W l => b (W, l)⟩
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem fold_second {κ β : Type} (g : κ → Name × β → Fin 256 → p.Party → F.R.L) (y : Item) (l : List (Name × β)) (m : κ → Mine F) :
    ((∀ x ∈ l, y ≠ .attempt x.1) ∧ ∀ k, l.foldl (fun (m : Mine F) x => update m (some (.attempt x.1)) { m (some (.attempt x.1)) with second := g k x }) (m k) (some y) =
      m k (some y)) ∨
    ∃ x ∈ l, y = .attempt x.1 ∧ ∀ k, l.foldl (fun (m : Mine F) x => update m (some (.attempt x.1)) { m (some (.attempt x.1)) with second := g k x }) (m k) (some y) =
      { m k (some y) with second := g k x } := by
  induction l generalizing m with
  | nil => exact .inl ⟨nofun, fun _ => rfl⟩
  | cons x l ih =>
    rcases ih fun k => update (m k) (some (.attempt x.1)) { m k (some (.attempt x.1)) with second := g k x } with ⟨a, b⟩ | ⟨z, a, c, b⟩
    · by_cases h : y = .attempt x.1
      · exact .inr ⟨x, List.mem_cons_self, h, fun k => (b k).trans (by rw [h, update_self])⟩
      · exact .inl ⟨fun z hz => (List.mem_cons.1 hz).elim (· ▸ h) (a z), fun k => (b k).trans (update_of_ne (fun e => h (Option.some.inj e)) ..)⟩
    · refine .inr ⟨z, List.mem_cons_of_mem _ a, c, fun k => (b k).trans ?_⟩
      by_cases h : y = .attempt x.1
      · rw [h, update_self]
      · rw [update_of_ne fun e => h (Option.some.inj e)]
/-- An item is no listed attempt, or it takes the points of the second form from a listed reply. -/
theorem holdings_cases (y : Item) : ((∀ x ∈ src.attempts, y ≠ .attempt x.1) ∧ ∀ (W : World J.toJoint C) l, holdings X src W l (some y) = learned X src W l (some y)) ∨
    ∃ x ∈ src.attempts, y = .attempt x.1 ∧ ∀ (W : World J.toJoint C) l,
      holdings X src W l (some y) = { learned X src W l (some y) with second := fun c _ => lifted (W.pieces x.1) x.2 c l } := by
  rcases fold_second (κ := World J.toJoint C × p.Party) (fun k x c _ => lifted (k.1.pieces x.1) x.2 c k.2) y src.attempts fun k => learned X src k.1 k.2 with ⟨a, b⟩ | ⟨x, a, c, b⟩
  exacts [.inl ⟨a, fun W l => b (W, l)⟩, .inr ⟨x, a, c, fun W l => b (W, l)⟩]
theorem bare_holdings (W : World J.toJoint C) (l y) : bare (holdings X src W l (some y)) = bare (learned X src W l (some y)) := by
  rcases holdings_cases (J := J) X src y with ⟨-, h⟩ | ⟨x, -, -, h⟩ <;> rw [h] <;> rfl
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem bare_owned (o : (F.setting C C').Result) (i y) : bare (owned o i y) = owned o i y := by cases y <;> rfl

variable {X src} {Z : Setup E J} {ε : ℝ} {a : Under E J} {s : Inside E J.toJoint} {L : Book' C C' J} {j : p.Party}
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem fits_of {y o} (h : X.request y = some o) : o.Fits := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
/-- The items of a kept batch are those under its name. -/
theorem at_iff (G : Good Z ε) (k : Own Z a s L) {b d} (h : L.kept j b = some d) (y : Item) : (∃ i, Y.At d.rid d.order.crew i y) ↔ Y.batch y = b := by
  obtain ⟨e, ⟨_, r⟩, -⟩ := k.kept j b d h
  rw [← (G.tied.joined.names.lots d.rid d.order.crew (fits_of r).2.1).2 y, ← e]
  exact (G.tied.joined.fine.ok.items b).2 y
theorem bare_held (e : Eng E) (d : Told F) (l y) : bare (heldOf Z e d l (some y)) = heldOf Z e d l (some y) := by
  simp only [heldOf, learn]
  split_ifs
  exacts [bare_owned .., rfl]
/-- On the sources of a statement, the listed batches give the points of the kept description. -/
theorem learned_held (G : Good Z ε) (k : Own Z a s L) (c : J.Matter) {y d} (hy : y ∈ (Joint.sourcesOf c).1.items) (h : L.kept j (Y.batch y) = some d) (t side l) :
    learned Z.X (L.sources j c) (worldOf Z a t s L (L.sources j c) side) l (some y) = heldOf Z s.2 d l (some y) := by
  have at' := (at_iff G k h y).2 rfl
  rcases learned_cases (J := J) Z.X (L.sources j c) y with ⟨no, -⟩ | ⟨d', n, e, h', b⟩
  · obtain ⟨i, hi⟩ := at'
    exact (no d (List.mem_filterMap.2 ⟨_, List.mem_dedup.2 (List.mem_map_of_mem hy), h⟩) i hi).elim
  obtain ⟨b', -, kept⟩ := List.mem_filterMap.1 (List.mem_of_getElem? e)
  obtain rfl : Y.batch y = b' := (at_iff G k kept y).1 h'
  obtain rfl : d = d' := Option.some.inj (h.symm.trans kept)
  rw [b, heldOf, learn, dif_pos h']
  simp only [worldOf, e, Option.elim_some]
/-- The points of an item of the sources are those of the kept description, but for the second form. -/
theorem bare_held_eq (G : Good Z ε) (k : Own Z a s L) (c : J.Matter) {y d} (hy : y ∈ (Joint.sourcesOf c).1.items) (h : L.kept j (Y.batch y) = some d) (t side l) :
    bare (holdings Z.X (L.sources j c) (worldOf Z a t s L (L.sources j c) side) l (some y)) = heldOf Z s.2 d l (some y) := by
  rw [bare_holdings, learned_held G k c hy h, bare_held]
theorem mem_attempts (c : J.Matter) (n : Name) : n ∈ (L.sources j c).attempts.map (·.1) ↔ .attempt n ∈ (Joint.sourcesOf c).1.items ∧ L.Reads j c n := by
  simp only [Log.sources, List.mem_map, List.mem_filterMap]
  refine ⟨?_, fun h => ⟨_, ⟨_, h.1, if_pos h.2⟩, rfl⟩⟩
  rintro ⟨x, ⟨y, hy, e⟩, rfl⟩
  cases y with
  | attempt m =>
    dsimp only at e
    split_ifs at e with q
    cases e
    exact ⟨hy, q⟩
  | _ => cases e
/-- The second form of an attempt of the sources comes from the reply in the record. -/
theorem second_eq (c : J.Matter) {n} (hn : .attempt n ∈ (Joint.sourcesOf c).1.items) (hc : c.isLeft) (t side l) :
    (holdings Z.X (L.sources j c) (worldOf Z a t s L (L.sources j c) side) l (some (.attempt n))).second =
      fun i _ => lifted (pieceOf a L n) (((L.records j (Y.batch (.attempt n))).map (·.now.first.1 n)).getD 0) i l := by
  have m := (mem_attempts (L := L) (j := j) c n).2 ⟨hn, .inl hc⟩
  rcases holdings_cases (J := J) Z.X (L.sources j c) (.attempt n) with ⟨no, -⟩ | ⟨x, hx, e, h⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 m
    exact (no x hx (by rw [← e])).elim
  obtain ⟨y, -, e'⟩ := List.mem_filterMap.1 hx
  rcases y with y | _ | _ <;> simp only [Log.Reads, hc, true_or, if_true] at e' <;> cases e'
  cases e
  rw [h]
  simp only [worldOf, if_pos m]
/-- A party holds the points of the sources at each marked item, but for the unused second form of kits and coins. -/
theorem marked_eq (G : Good Z ε) (k : Own Z a s L) (c : J.Matter) {y} (hy : y ∈ (Joint.sourcesOf c).1.items) (hc : c.isLeft)
    (m : s.1.1.home.held.desk.book.mark j y ≠ none) (t side) : let h := holdings Z.X (L.sources j c) (worldOf Z a t s L (L.sources j c) side) j (some y)
    bare h = bare (s.1.1.home.mine j (some y)) ∧ ∀ n, y = .attempt n → h = s.1.1.home.mine j (some y) := by
  obtain ⟨kept, lift⟩ := k.marks j y m
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 kept
  have e := (bare_held_eq G k c hy hd t side j).trans ((k.kept j _ d hd).2.2.2.2.2 y rfl).symm
  refine ⟨e, ?_⟩
  rintro n rfl
  obtain ⟨-, r, hr, z⟩ := lift n rfl
  have mem : n ∈ Y.firm.attempts (Y.batch (.attempt n)) := List.mem_filterMap.2 ⟨_, ((G.tied.joined.fine.ok.items _).2 _).2 rfl, rfl⟩
  have s₂ := second_eq (Z := Z) (a := a) (s := s) (L := L) (j := j) c hy hc t side j
  rw [hr, Option.map_some, Option.getD_some, ← z n mem] at s₂
  have fix (u : Named F.R) : u = { bare u with second := u.second } := rfl
  rw [fix (holdings ..), e, s₂]
  rfl
end Holding'

end RobustTables.Whole.Knit.Hop

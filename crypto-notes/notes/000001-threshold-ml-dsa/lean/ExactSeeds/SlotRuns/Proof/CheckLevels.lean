import ExactSeeds.SlotRuns.Proof.CheckBatch
/-! What the claims of a check read, and how the error moves at a level. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Checks
open Classical Finset Function Common Engine Setup
open SeedEngine (Triple)
open scoped ENNReal

section Same
variable {Γ : Profile} {G : Engine Γ}
/-- Two records of an attempt agree on the rows and weights of a ring, on the coins of the levels below n, and on the replies of
the levels below m. -/
structure Same (c : Rg) (n m : ℕ) (s s' : G.Seen) : Prop where
  name : s.name = s'.name
  kept : s.kept = s'.kept
  fresh : s.fresh = s'.fresh
  tag : s.tag = s'.tag
  lay : s.lay = s'.lay
  chal : s.c = s'.c
  plain : ∀ x, s.got (.plain c x) = s'.got (.plain c x)
  shift : ∀ x, s.got (.plain .short (.shift x)) = s'.got (.plain .short (.shift x))
  wt : s.wt c = s'.wt c
  z : ∀ i < n, s.z c i = s'.z c i
  level : ∀ (i : Fin G.deep) j, i.val < m → s.got (.level c i j) = s'.got (.level c i j)
variable {c : Rg} {n m : ℕ} {s s' : G.Seen} (h : Same c n m s s') (A : Mat) (v : G.Hand) (u : G.Hands)
include h
theorem Same.symm : Same c n m s' s :=
  ⟨h.name.symm, h.kept.symm, h.fresh.symm, h.tag.symm, h.lay.symm, h.chal.symm, fun x => (h.plain x).symm, fun x => (h.shift x).symm,
    h.wt.symm, fun i l => (h.z i l).symm, fun i j l => (h.level i j l).symm⟩
theorem Same.owner : s.owner = s'.owner := by funext P; cases P <;> simp only [Seen.owner, h.name, h.kept, h.fresh]
theorem Same.shifts : s.shifts v = s'.shifts v := by funext P; cases P <;> simp only [Seen.shifts, h.chal]
theorem Same.markPair : s.markPair v = s'.markPair v := by funext x i; simp only [Seen.markPair, h.shift, h.owner]
theorem Same.home (l : c ≠ .long) (x) : s.home c x = s'.home c x := by
  cases c
  · cases x <;> simp only [Seen.home, h.lay]
  · cases x <;> simp only [Seen.home, h.lay]
  · exact absurd rfl l
theorem Same.slot (l : c ≠ .long) (x w) : s.slot c x c w = s'.slot c x c w := by
  have : s.apart c w = s'.apart c w := by
    cases c
    · cases w <;> first | rfl | simp only [Seen.apart, h.lay]
    · cases w <;> first | rfl | simp only [Seen.apart, h.lay]
    · exact absurd rfl l
  rw [Seen.slot, Seen.slot, this, h.home l]
theorem Same.rest (l : c ≠ .long) (x t) : s.rest A u c x t = s'.rest A u c x t := by
  have w := h.slot l x
  rw [Seen.rest, Seen.rest, Seen.less, Seen.less, h.plain, h.home l]
  cases c
  · cases x <;> simp only [Seen.line, Seen.only, Seen.known, w, h.name, h.shift, h.owner]
  · cases x <;> simp only [Seen.line, Seen.only, Seen.known, w, h.owner]
  · exact absurd rfl l
theorem Same.row (l : c ≠ .long) (x t) : s.row A u c x t = s'.row A u c x t := by
  rw [Seen.row, Seen.row, h.rest A u l, Seen.crossAt, Seen.crossAt, h.home l]
  cases c
  · cases x <;> simp only [Seen.cross, h.markPair]
  · cases x <;> simp only [Seen.cross, Seen.inner, Seen.fetched, h.owner, h.shifts, h.plain]
  · exact absurd rfl l
theorem Same.factors (t p) : s.factors u t c p = s'.factors u t c p := by
  cases c
  · simp only [Seen.factors, h.wt, h.markPair]
  · rcases p with ⟨P, i⟩ | ⟨x, i⟩ <;> simp only [Seen.factors, Seen.fetched, h.wt, h.lay, h.owner, h.shifts, h.plain]
  · exact p.elim
theorem Same.levelWire {t : ℕ} (l : t < m) : s.levelWire u c t = s'.levelWire u c t := by
  funext j
  unfold Seen.levelWire
  split_ifs with k
  · rw [h.level ⟨t, k.1⟩ _ l]
  · rfl
theorem Same.folded (one : Bool) (l : c ≠ .long) {t : ℕ} (a : t ≤ n) (b : t ≤ m) : s.folded A u one c t = s'.folded A u one c t := by
  induction t with
  | zero => simp only [Seen.folded, Seen.batch, h.factors, h.rest A u l, h.wt, h.lay]
  | succ t ih => rw [Seen.folded, Seen.folded, ih (by omega) (by omega), h.levelWire u b, h.z t a]
end Same

section Values
variable {X : Setup} {V : X.Vals} {s s' : X.G.Seen} {one short : Bool} {c : Rg} {n m t : ℕ} {k : Check}
theorem hand_same (h : Same c n m s s') : V.hand s = V.hand s' := by rw [Vals.hand, Vals.hand, h.tag]
theorem rows_same (h : Same c n m s s') (l : c ≠ .long) (r : V.Rows s short k c) : V.Rows s' short k c := fun x p => by
  simp only [← h.row _ _ l, ← hand_same h]; exact r x p
theorem error_same (h : Same c n m s s') (l : c ≠ .long) (a : t ≤ n) (b : t ≤ m) : V.error s one c t = V.error s' one c t := by
  rw [Vals.error, Vals.error, h.folded _ _ one l a b, hand_same h]
theorem kept_same (h : Same c n m s s') (l : c ≠ .long) (a : t ≤ n + 1) (b : t ≤ m) (r : V.Kept s one c t) : V.Kept s' one c t :=
  fun i j p q => by
    rw [← h.level i j (by omega), r i j p q]
    simp only [Vals.truth, Seen.term]
    rw [h.folded _ _ one l (t := i) (by omega) (by omega), hand_same h]

/-- The block count of a level. -/
theorem block_bounds (f : X.Γ.fast = false) (l : c ≠ .long) (p : n < (X.G.blocks one c).length) :
    1 ≤ (X.G.blocks one c).getD n 0 ∧ (X.G.blocks one c).getD n 0 ≤ 8 ∧ n < X.G.deep ∧
      ((X.G.blocks one c).drop n).prod = (X.G.blocks one c).getD n 0 * ((X.G.blocks one c).drop (n + 1)).prod := by
  obtain ⟨-, b, d, -⟩ := X.fits.engine.folds f one c l
  rw [List.getD_eq_getElem _ _ p]
  exact ⟨(b _ (List.getElem_mem p)).1, (b _ (List.getElem_mem p)).2, by omega, by rw [List.drop_eq_getElem_cons p, List.prod_cons]⟩
variable (V s one c n) in
/-- The kept values of level n are true. -/
def KeptAt : Prop := ∀ j ∈ Ico 1 (2 * (X.G.blocks one c).getD n 0 - 1), s.levelWire (V.hand s) c n j =
  ∑ i, (s.folded X.A (V.hand s) one c n).part (X.G.node c) ((X.G.blocks one c).getD n 0) ((X.G.blocks one c).drop (n + 1)).prod
    (X.G.node c j) i
theorem level_true (i : Fin X.G.deep) (j : Fin 14) : s.got (.level c i j) = V.truth s one (.level c i j) ↔
    s.levelWire (V.hand s) c i (j + 1) = ∑ a, (s.folded X.A (V.hand s) one c i).part (X.G.node c) ((X.G.blocks one c).getD i 0)
      ((X.G.blocks one c).drop (i + 1)).prod (X.G.node c (j + 1)) a := by
  have t : V.truth s one (.level c i j) = ∑ a, (s.folded X.A (V.hand s) one c i).part (X.G.node c) ((X.G.blocks one c).getD i 0)
      ((X.G.blocks one c).drop (i + 1)).prod (X.G.node c (j + 1)) a - (V.hand s X.G.base).mask (.level c i j) := by
    simp only [Vals.truth, Seen.term, Spot.pr, AddMonoidHom.id_apply, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [Seen.levelWire, dif_pos ⟨i.2, j.2⟩, t]
  exact eq_sub_iff_add_eq'
theorem kept_succ (f : X.Γ.fast = false) (l : c ≠ .long) (p : n < (X.G.blocks one c).length) :
    V.Kept s one c (n + 1) ↔ V.Kept s one c n ∧ KeptAt V s one c n := by
  obtain ⟨b1, b8, d, -⟩ := block_bounds f l p
  refine ⟨fun h => ⟨fun i j a b => h i j (by omega) b, fun j hj => ?_⟩, fun h i j a b => ?_⟩
  · obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (level_true ⟨n, d⟩ ⟨j, by omega⟩).1 (h ⟨n, d⟩ ⟨j, by omega⟩ (Nat.lt_succ_self n) (by simp only; omega))
  · by_cases e : i.val < n
    · exact h.1 i j e b
    · obtain rfl : n = i.val := by omega
      exact (level_true i j).2 (h.2 (j + 1) (mem_Ico.2 (by omega)))
/-- True kept values keep an error of zero. -/
theorem error_succ (f : X.Γ.fast = false) (l : c ≠ .long) (p : n < (X.G.blocks one c).length) (e : V.error s one c n = 0)
    (a : KeptAt V s one c n) : V.error s one c (n + 1) = 0 := by
  obtain ⟨b1, b8, d, pr⟩ := block_bounds f l p
  rw [Vals.error, pr] at e
  rw [Vals.error, Seen.folded, SeedEngine.Proof.levelError X.G.Sl _ _ (X.fits.engine.nodes c) _ _ b1 b8, e,
    sum_eq_zero fun j hj => sub_eq_zero.2 (a j (by rw [mem_Ico] at *; omega)).symm,
    sum_eq_zero fun j hj => mul_eq_zero_of_right _ (sub_eq_zero.2 (a j hj).symm)]
  simp
theorem error_kept (f : X.Γ.fast = false) (l : c ≠ .long) (r : V.Rows s false .first c) (p : n ≤ (X.G.blocks one c).length)
    (a : V.Kept s one c n) : V.error s one c n = 0 := by
  induction n with
  | zero => rw [error_zero V s f one l]; exact sum_eq_zero fun x hx => by rw [r x (mem_filter.1 hx).2, map_zero, mul_zero]
  | succ n ih => obtain ⟨a, b⟩ := (kept_succ f l p).1 a; exact error_succ f l p (ih (by omega) a) b
/-- A uniform coin rarely hides an error or a false kept value. -/
theorem level_rare (f : X.Γ.fast = false) (l : c ≠ .long) (p : n < (X.G.blocks one c).length)
    (a : ¬ (V.error s one c n = 0 ∧ (V.Kept s one c n → V.Kept s one c (n + 1)))) :
    mean (unif (X.G.K c)) (fun z => ind (((s.folded X.A (V.hand s) one c n).next (X.G.node c) ((X.G.blocks one c).getD n 0)
      ((X.G.blocks one c).drop (n + 1)).prod X.G.base (s.levelWire (V.hand s) c n) z).error
        ((X.G.blocks one c).drop (n + 1)).prod = 0)) ≤ 14 / Fintype.card (X.G.K c) := by
  obtain ⟨b1, b8, d, pr⟩ := block_bounds f l p
  rw [← residues_field]
  refine SeedEngine.Proof.levelSound X.G.Sl _ _ (X.fits.engine.nodes c) _ _ b1 b8 _ _ _ ?_
  by_contra b
  push Not at b
  exact a ⟨by rw [Vals.error, pr]; exact b.1, fun e => (kept_succ f l p).2 ⟨e, b.2⟩⟩
/-- The true reply to Open in a slot is the last entry on the left there. -/
theorem truth_opened (t : X.G.Sl) : V.truth s one (.opened c t) = (s.folded X.A (V.hand s) one c (X.G.blocks one c).length).X t 0 := by
  simp only [Vals.truth, Seen.term, Spot.pr, AddMonoidHom.id_apply, sum_ite_eq', mem_univ, if_true]
/-- After the folds the tested wires are zero exactly if the error is zero and the replies to Open are true. -/
theorem tested_iff (f : Folds X.Γ k c) (w) : (∀ i, ∑ n, s.tested X.A (V.hand s) one k w c i n = 0) ↔
    V.error s one c (X.G.blocks one c).length = 0 ∧ ∀ n, s.got (.opened c n) = V.truth s one (.opened c n) := by
  simp only [Seen.tested, if_pos f, Vals.error, List.drop_length, List.prod_nil, truth_opened]
  exact SeedEngine.Proof.Check.tested_eq_zero_iff _ _
end Values
end ExactSeeds.SlotRuns.Proof.Checks

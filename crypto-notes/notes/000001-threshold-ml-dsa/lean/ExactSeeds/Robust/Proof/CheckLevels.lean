import ExactSeeds.Robust.Proof.CheckBatch
/-! What the claims of a test read, and how the error moves at a level. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Checks
open Classical Finset Function Common Engine Setup
open Shares (Rg Seat Place Product Wire)
open Shares.Proof.Checks (residues_field)
open SeedEngine (Triple)
open scoped ENNReal

section Near
variable {Γ : Profile} {G : Engine Γ}
/-- Two records of an attempt agree on what the rows of a ring read, for bits and for the short prime. -/
structure Near (c : Rg) (s s' : G.Seen) : Prop where
  name : s.name = s'.name
  kept : s.kept = s'.kept
  fresh : s.fresh = s'.fresh
  tag : s.tag = s'.tag
  lay : s.lay = s'.lay
  chal : s.c = s'.c
  plain : ∀ y, s.got (.plain c y) = s'.got (.plain c y)
  shift : ∀ y, s.got (.plain .short (.shift y)) = s'.got (.plain .short (.shift y))
variable {c : Rg} {s s' : G.Seen} (h : Near c s s') (A : Mat) (v : G.Hand) (u : G.Store)
include h
theorem Near.owner : s.owner = s'.owner := by funext P; cases P <;> simp only [Seen.owner, h.name, h.kept, h.fresh]
theorem Near.shifts : s.shifts v = s'.shifts v := by funext P; cases P <;> simp only [Seen.shifts, h.chal]
theorem Near.markPair : s.markPair v = s'.markPair v := by funext x i; simp only [Seen.markPair, h.shift, h.owner]
theorem Near.hand (t) : u.hand s t = u.hand s' t := by rw [Store.hand, Store.hand, h.tag]
theorem Near.home (l : c ≠ .long) (y) : s.home c y = s'.home c y := by
  cases c
  · cases y <;> simp only [Seen.home, h.lay]
  · cases y <;> simp only [Seen.home, h.lay]
  · exact absurd rfl l
theorem Near.apart : s.apart = s'.apart := by
  funext c' w
  cases c' <;> cases w <;> first | rfl | simp only [Seen.apart, h.lay]
theorem Near.rest (l : c ≠ .long) (y t) : s.rest A u c y t = s'.rest A u c y t := by
  rw [Seen.rest, Seen.rest, Seen.less, Seen.less, Seen.only, Seen.only, h.plain, h.home l, h.apart, h.hand]
  cases c
  · cases y <;> simp only [Seen.line, Seen.known, h.name, h.shift, h.owner]
  · cases y <;> simp only [Seen.line, Seen.known, h.owner]
  · exact absurd rfl l
theorem Near.row (l : c ≠ .long) (y t) : s.row A u c y t = s'.row A u c y t := by
  rw [Seen.row, Seen.row, h.rest A u l, h.home l, h.hand]
  cases c
  · cases y <;> simp only [Seen.cross, Seen.pair, h.markPair]
  · cases y <;> simp only [Seen.cross, Seen.pair, Seen.fetched, h.owner, h.shifts, h.plain]
  · exact absurd rfl l
end Near

section Same
variable {Γ : Profile} {G : Engine Γ}
/-- Two tests agree on the rows and weights of a ring, on the coins of the levels below n, and on the replies of the levels below m. -/
structure Same (c : Rg) (n m : ℕ) (x x' : G.Test) : Prop where
  size : x.T = x'.T
  mode : x.mode = x'.mode
  covers : x.covers = x'.covers
  near : ∀ i, Near c (x.seen i) (x'.seen i)
  wt : (x.seen 0).wt c = (x'.seen 0).wt c
  z : ∀ i < n, (x.seen 0).z c i = (x'.seen 0).z c i
  level : ∀ (i : Fin G.deep) j, i.val < m → (x.seen 0).got (.level x.au c i j) = (x'.seen 0).got (.level x.au c i j)
variable {c : Rg} {n m : ℕ} {x x' : G.Test} (h : Same c n m x x') (A : Mat) (u : G.Store)
include h
theorem Same.au : x.au = x'.au := by rw [Test.au, Test.au, h.mode]
theorem Same.blocks : x.blocks c = x'.blocks c := by rw [Test.blocks, Test.blocks, h.size, h.mode]
theorem Same.has (i) : x.Has i c = x'.Has i c := by
  funext p t
  cases c
  · simp only [Test.Has, h.covers, (h.near i).lay]
  · rcases p with ⟨P, n⟩ | ⟨y, n⟩ <;> simp only [Test.Has, h.covers, (h.near i).lay]
  · exact p.elim
theorem Same.stands : x.Stands c = x'.Stands c := by
  funext t p
  cases p <;> simp only [Test.Stands, Test.Busy, h.has]
theorem Same.factors (t i p) : x.factors u t i c p = x'.factors u t i c p := by
  have e := h.near i
  cases c
  · simp only [Test.factors, h.wt, e.markPair, e.hand]
  · rcases p with ⟨P, n⟩ | ⟨y, n⟩ <;> simp only [Test.factors, Seen.fetched, h.wt, e.lay, e.owner, e.shifts, e.plain, e.hand]
  · exact p.elim
theorem Same.levelWire {t : ℕ} (l : t < m) : x.levelWire u c t = x'.levelWire u c t := by
  funext j
  unfold Test.levelWire
  split_ifs with k
  · rw [h.level ⟨t, k.1⟩ _ l, (h.near 0).tag, h.au]
  · rfl
theorem Same.folded (l : c ≠ .long) {t : ℕ} (a : t ≤ n) (b : t ≤ m) : x.folded A u c t = x'.folded A u c t := by
  induction t with
  | zero =>
    have e (i) := (h.near i).lay
    have r (i) := (h.near i).rest A u l
    simp only [Test.folded, Test.batch, h.stands, e, h.factors, h.size, h.mode, h.covers, h.wt, (h.near 0).tag, r]
    rw [h.au]
  | succ t ih => rw [Test.folded, Test.folded, ih (by omega) (by omega), h.levelWire u b, h.z t a, h.blocks]
end Same

section Values
variable {X : Setup} {V : X.Vals} {x x' : X.G.Test} {c : Rg} {n m t : ℕ}
theorem rows_same (h : Same c n m x x') (l : c ≠ .long) (r : V.Rows x c) : V.Rows x' c := fun i y p => by
  simp only [← (h.near i).row _ _ l]; exact r i y (h.covers ▸ p)
theorem error_same (h : Same c n m x x') (l : c ≠ .long) (a : t ≤ n) (b : t ≤ m) : V.error x c t = V.error x' c t := by
  rw [Vals.error, Vals.error, h.folded _ _ l a b, h.blocks]
theorem kept_same (h : Same c n m x x') (l : c ≠ .long) (a : t ≤ n + 1) (b : t ≤ m) (r : V.Kept x c t) : V.Kept x' c t :=
  fun i j p q => by
    rw [← h.au, ← h.level i j (by omega), r i j p (h.blocks ▸ q)]
    simp only [Vals.level, Test.atNode]
    rw [h.folded _ _ l (t := i) (by omega) (by omega), h.blocks, h.au, (h.near 0).tag]

/-- The block count of a level. -/
theorem block_bounds (l : c ≠ .long) (p : n < (x.blocks c).length) :
    1 ≤ (x.blocks c).getD n 0 ∧ (x.blocks c).getD n 0 ≤ 8 ∧ n < X.G.deep ∧
      ((x.blocks c).drop n).prod = (x.blocks c).getD n 0 * ((x.blocks c).drop (n + 1)).prod := by
  obtain ⟨-, b, d, -⟩ := X.fits.engine.folds x.T x.mode c l
  rw [List.getD_eq_getElem _ _ p]
  exact ⟨(b _ (List.getElem_mem p)).1, (b _ (List.getElem_mem p)).2, p.trans_le d, by rw [List.drop_eq_getElem_cons p, List.prod_cons]⟩
variable (V x c n) in
/-- The kept values of level n are true. -/
def KeptAt : Prop := ∀ j ∈ Ico 1 (2 * (x.blocks c).getD n 0 - 1), x.levelWire V.store c n j =
  ∑ s, (x.folded X.A V.store c n).part (X.G.node c) ((x.blocks c).getD n 0) ((x.blocks c).drop (n + 1)).prod (X.G.node c j) s
theorem level_true (i : Fin X.G.deep) (j : Fin 14) : (x.seen 0).got (.level x.au c i j) = V.level x c i j ↔
    x.levelWire V.store c i (j + 1) = ∑ s, (x.folded X.A V.store c i).part (X.G.node c) ((x.blocks c).getD i 0)
      ((x.blocks c).drop (i + 1)).prod (X.G.node c (j + 1)) s := by
  rw [Test.levelWire, dif_pos ⟨i.2, j.2⟩]
  exact eq_sub_iff_add_eq'
theorem kept_succ (l : c ≠ .long) (p : n < (x.blocks c).length) : V.Kept x c (n + 1) ↔ V.Kept x c n ∧ KeptAt V x c n := by
  obtain ⟨b1, b8, d, -⟩ := block_bounds l p
  refine ⟨fun h => ⟨fun i j a b => h i j (by omega) b, fun j hj => ?_⟩, fun h i j a b => ?_⟩
  · obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (level_true ⟨n, d⟩ ⟨j, by omega⟩).1 (h ⟨n, d⟩ ⟨j, by omega⟩ (Nat.lt_succ_self n) (by simp only; omega))
  · by_cases e : i.val < n
    · exact h.1 i j e b
    · obtain rfl : n = i.val := by omega
      exact (level_true i j).2 (h.2 (j + 1) (mem_Ico.2 (by omega)))
/-- True kept values keep an error of zero. -/
theorem error_succ (l : c ≠ .long) (p : n < (x.blocks c).length) (e : V.error x c n = 0) (a : KeptAt V x c n) :
    V.error x c (n + 1) = 0 := by
  obtain ⟨b1, b8, d, pr⟩ := block_bounds l p
  rw [Vals.error, pr] at e
  rw [Vals.error, Test.folded, SeedEngine.Proof.levelError X.G.Sl _ _ (X.fits.engine.nodes c) _ _ b1 b8, e,
    sum_eq_zero fun j hj => sub_eq_zero.2 (a j (by rw [mem_Ico] at *; omega)).symm,
    sum_eq_zero fun j hj => mul_eq_zero_of_right _ (sub_eq_zero.2 (a j hj).symm)]
  simp
theorem error_kept (S : Shaped x) (l : c ≠ .long) (r : V.Rows x c) (p : n ≤ (x.blocks c).length) (a : V.Kept x c n) :
    V.error x c n = 0 := by
  induction n with
  | zero =>
    rw [error_zero V S l]
    exact sum_eq_zero fun i _ => sum_eq_zero fun y hy => by rw [r i y (mem_filter.1 hy).2, map_zero, mul_zero]
  | succ n ih => obtain ⟨a, b⟩ := (kept_succ l p).1 a; exact error_succ l p (ih (by omega) a) b
/-- A uniform coin rarely hides an error or a false kept value. -/
theorem level_rare (l : c ≠ .long) (p : n < (x.blocks c).length) (a : ¬ (V.error x c n = 0 ∧ (V.Kept x c n → V.Kept x c (n + 1)))) :
    mean (unif (X.G.K c)) (fun z => ind (((x.folded X.A V.store c n).next (X.G.node c) ((x.blocks c).getD n 0)
      ((x.blocks c).drop (n + 1)).prod 0 (x.levelWire V.store c n) z).error ((x.blocks c).drop (n + 1)).prod = 0)) ≤
      14 / Fintype.card (X.G.K c) := by
  obtain ⟨b1, b8, d, pr⟩ := block_bounds l p
  rw [← residues_field]
  refine SeedEngine.Proof.levelSound X.G.Sl _ _ (X.fits.engine.nodes c) _ _ b1 b8 _ _ _ ?_
  by_contra b
  push Not at b
  exact a ⟨by rw [Vals.error, pr]; exact b.1, fun e => (kept_succ l p).2 ⟨e, b.2⟩⟩
/-- After the folds the tested wires are zero exactly if the error is zero and the replies to Open are true. -/
theorem tested_iff (f : x.Folds c) (w) : (∀ i, V.tested x w c i = 0) ↔
    V.error x c (x.blocks c).length = 0 ∧ ∀ s, (x.seen 0).got (.opened x.au c s) = V.opened x c s := by
  simp only [Vals.tested, Test.tested, if_pos f, Vals.error, List.drop_length, List.prod_nil, Vals.opened]
  exact SeedEngine.Proof.Check.tested_eq_zero_iff _ _
end Values
end ExactSeeds.Robust.Proof.Checks

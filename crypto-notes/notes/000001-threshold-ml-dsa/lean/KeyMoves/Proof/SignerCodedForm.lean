import KeyMoves.Proof.SignerPlan

/-! # One form for all numbers of seeds, and names that hold the number of their book -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Function Classical MoulinTables
open MoulinCores (Chal bits)
open Nat (pair unpair)
open scoped ENNReal

abbrev Size := {m : ℕ // m + 1 ≤ mostSeeds}
/-- A cover as one with `m` known pieces. -/
def fit (m : Size) (r : Σ m : Size, Cover m.1) : Cover m.1 := if h : r.1 = m then h ▸ r.2 else ⟨0, 0⟩
theorem fit_same (m : Size) (r : Cover m.1) : fit m ⟨m, r⟩ = r := dif_pos rfl
def least : Size := ⟨0, by norm_num⟩
theorem fit_least (m : Size) : fit m ⟨least, ⟨0, 0⟩⟩ = ⟨0, 0⟩ := by
  by_cases h : least = m
  · subst h; exact fit_same ..
  · exact dif_neg h
/-- The form in three rounds, where each item names its number of known pieces. -/
abbrev mixed : Form where
  row := .three
  Named₁ := Σ m : Size, (three m.1).Named₁
  Cover := Σ m : Size, Cover m.1
  Named₂ := Σ m : Size, (three m.1).Named₂
  Face := Σ m : Size, Face m.1
  M := Fp
  cover := ⟨⟨least, ⟨0, 0⟩⟩⟩
  face := ⟨⟨least, ⟨0, 0⟩⟩⟩
  coverLaw v := (⟨v.1, ·⟩) <$> (three v.1.1).coverLaw v.2
  faceLaw v := (⟨v.1, ·⟩) <$> (three v.1.1).faceLaw v.2
  rate r φ := passRate (fit φ.1 r) φ.2
  chance s x r φ := (three φ.1.1).chance s x (fit φ.1 r) φ.2
  Small₁ _ _ := True
  Small₂ φ := φ.2.Small
  widest := Row.three.mostWide
theorem mixed_ok (h : ThreeOk) : mixed.Ok where
  wide := le_rfl
  small₁ _ _ _ := by simp
  small₂ v := (PMF.toOuterMeasure_map_apply ..).trans_le ((h _ v.1.2).small₂ v.2)
  verdict s x r φ c D hc hs _ h₂ := by
    obtain ⟨a, ⟨b, b'⟩, d⟩ := (h _ φ.1.2).verdict s x (fit φ.1 r) φ.2 c D hc hs trivial h₂
    have w : widest φ.1.1 ≤ Row.three.mostWide := (h _ φ.1.2).wide
    refine ⟨a, ⟨le_trans (Real.exp_le_exp.2 ?_) b, b'⟩, fun e => d (le_trans ?_ e)⟩
    · linarith
    · simp only [Row.farEnd]; linarith
theorem keyed_mixed (k : Pair) (r) (m : Size) (φ : Face m.1) (c D v) : keyed mixed k r ⟨m, φ⟩ c D v = keyed (three m.1) k (fit m r) φ c D v := by
  simp only [keyed, trueTest, map_bind, apply_ite (Prod.snd <$> ·), Functor.map_map, map_pure]

/-- The profile of the common game. Only the ranking of offsets is read. -/
abbrev common (rank : Mat → Moulin.Digits → Fin 16 → Fin 8192) : Profile := ⟨256, 0, 0, 0, 0, 0, ∅, fun _ _ => ∅, fun _ _ => ∅, 0, rank⟩
/-- A book with its number. -/
structure Slot (p : Profile) (rank : Mat → Moulin.Digits → Fin 16 → Fin 8192) where
  c : ℕ
  parties : p.N ≤ 256
  seeds : p.seeds + 1 ≤ mostSeeds
  ranks : p.rank = rank
theorem pair_inj (c : ℕ) : Injective (pair c) := fun _ _ e => (Nat.pair_eq_pair.1 e).2
/-- The name lies in the book number `c`. -/
def Mine (c n : ℕ) : Prop := (unpair n).1 = c
theorem mine_pair (c n : ℕ) : Mine c (pair c n) := by simp [Mine]
theorem Mine.ne {c n : ℕ} (h : ¬ Mine c n) (a : ℕ) : n ≠ pair c a := fun e => h (e ▸ mine_pair c a)
theorem other_pair {c c' : ℕ} (h : c' ≠ c) (n : ℕ) : ¬ Mine c (pair c' n) := by simpa [Mine] using h
theorem Mine.eq {c n : ℕ} (h : Mine c n) : n = pair c (unpair n).2 := by rw [← h, Nat.pair_unpair]
def place (c : ℕ) (x : Position) : Position := ⟨pair c x.attempt, x.commit, pair c x.kit⟩
theorem place_inj (c : ℕ) : Injective (place c) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa [place] using e
def item (c : ℕ) : Item → Item | .attempt a => .attempt (pair c a) | .kit κ => .kit (pair c κ) | .coin n => .coin (pair c n)
theorem item_inj (c : ℕ) : Injective (item c) := fun x y e => by cases x <;> cases y <;> simp_all [item]

variable {p : Profile} {rank : Mat → Moulin.Digits → Fin 16 → Fin 8192} (b : Slot p rank)
namespace Slot
abbrev size : Size := ⟨p.seeds, b.seeds⟩
def list (l : Listing p) : Listing (common rank) := ⟨l.signers.map (Fin.castLEEmb b.parties), l.msg, pair b.c l.coin, l.positions.map (place b.c)⟩
theorem list_inj : Injective b.list := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
  simpa [list, (List.map_injective_iff.2 (place_inj b.c)).eq_iff] using e
theorem items (l : Listing p) : (b.list l).items = l.items.map (item b.c) := by
  simp only [Listing.items, list, List.flatMap_map, List.map_flatMap]; rfl
def entry (e : Entry p) : Entry (common rank) := ⟨b.list e.list, e.picks, e.asked, e.passed⟩
def point (z : Toss × Listing p × ℕ) : Toss × Listing (common rank) × ℕ := (z.1, b.list z.2.1, z.2.2)
theorem point_inj : Injective b.point := fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa [point, b.list_inj.eq_iff] using e
/-- A call of the book as a call of the common game. -/
def send : Use₃ p → Use mixed (common rank)
  | .key => .key | .nonce a v => .nonce (pair b.c a) ⟨b.size, v⟩ | .kit κ v => .kit (pair b.c κ) ⟨b.size, v⟩ | .coin n => .coin (pair b.c n)
  | .commit a v => .commit (pair b.c a) v | .plus κ l i => .plus κ (b.list l) i | .complete l => .complete (b.list l)
  | .mask a κ c => .mask (pair b.c a) (pair b.c κ) c | .verdict a κ c D => .verdict (pair b.c a) (pair b.c κ) c D
/-- The replies, in both directions. -/
def forth : (x : Use₃ p) → x.Reply → (b.send x).Reply
  | .nonce .., r => ⟨b.size, r⟩ | .kit .., r => ⟨b.size, r⟩
  | .key, r | .coin _, r | .commit .., r | .plus .., r | .complete _, r | .mask .., r | .verdict .., r => r
def back : (x : Use₃ p) → (b.send x).Reply → x.Reply
  | .nonce .., r => fit b.size r | .kit .., r => if h : r.1 = b.size then (h ▸ r.2 : Face b.size.1) else ⟨0, 0⟩
  | .key, r | .coin _, r | .commit .., r | .plus .., r | .complete _, r | .mask .., r | .verdict .., r => r
theorem back_forth (x : Use₃ p) (r : x.Reply) : b.back x (b.forth x r) = r := by
  cases x <;> first | rfl | exact dif_pos rfl
theorem opened_eq (A : Mat) (l : Listing p) (x y o) : opened A (b.list l) (place b.c x) y o = opened A l x y o := by
  simp only [opened, Profile.candidate, b.ranks]; rfl
theorem openAll_eq (ball) (A : Mat) (l : Listing p) (xs : List Position) : openAll ball A (b.list l) (xs.map (place b.c)) = openAll ball A l xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, openAll, ih, opened_eq]
end Slot

/-- The kits of a complete list were made. -/
def Ready (K : Set Name) : Use mixed (common rank) → Prop | .complete l => ∀ x ∈ l.positions, x.kit ∈ K | _ => True
def grown (K : Set Name) : Use mixed (common rank) → Set Name | .kit κ _ => insert κ K | _ => K
variable {ι : Type} {s : ι → KeyMoves.Crew} (b : (i : ι) → Slot (s i).p rank)
/-- The caller of the common game. -/
def coded : Viewer s → Set Name → Prog (Use mixed (common rank)) Use.Shown Prop
  | .ret a, _ => .ret a
  | .draw q k, K => .draw q fun y => coded (k y) K
  | .ask x k, K => if Ready K ((b x.1).send x.2.use) then
      .ask ((b x.1).send x.2.use) fun r => coded (k (x.2.down ((b x.1).back _ r.1), r.2)) (grown K ((b x.1).send x.2.use))
    else .ret False

theorem only_mono {Q α : Type} {R : Q → Type} {P P' : Q → Prop} (h : ∀ x, P x → P' x) {D : Prog Q R α} (e : Only P D) : Only P' D := by
  induction D with
  | ret a => trivial
  | draw q k ih => exact fun y hy => ih y (e y hy)
  | ask x k ih => exact ⟨h _ e.1, fun r => ih r (e.2 r)⟩
instance (x : Ask p) : Countable x.Shown := by cases x <;> infer_instance
/-- A caller names countably many books. -/
theorem exists_books (D : Viewer s) : ∃ T : Set ι, T.Countable ∧ Only (·.1 ∈ T) D := by
  induction D with
  | ret a => exact ⟨∅, Set.countable_empty, trivial⟩
  | draw q k ih =>
    choose T c o using ih
    exact ⟨⋃ y ∈ q.support, T y, q.support_countable.biUnion fun y _ => c y, fun y hy => only_mono (fun _ e => Set.mem_biUnion hy e) (o y)⟩
  | ask x k ih =>
    choose T c o using ih
    exact ⟨insert x.1 (⋃ r, T r), (Set.countable_iUnion c).insert _, .inl rfl, fun r => only_mono (fun _ e => .inr (Set.mem_iUnion.2 ⟨r, e⟩)) (o r)⟩

end ManyBooks

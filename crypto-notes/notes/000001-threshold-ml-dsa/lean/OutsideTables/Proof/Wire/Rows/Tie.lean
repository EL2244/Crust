import OutsideTables.Proof.Wire.Rows.Couple
import OutsideTables.Proof.Wire.Grid

/-! # Streams against rows: the relation between the two tables -/
noncomputable section
namespace OutsideTables.Wire.RowStep
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps)
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p}

instance (priority := high) cellEq : DecidableEq (Cell R) := fun a b => propDecidable (a = b)
variable (R) in
abbrev Cells := Tab (Cell.Val R)
abbrev streamAt (z : Home p) : Cell R := .inl (.inr (.rows z))
abbrev rowAt (z : Home p) : Cell R := .inr (.rows z)
abbrev lockAt : Cell R := .inl (.inr .locks)
abbrev guardAt (n : Name) : Cell R := .inl (.inr (.guards n))
/-- The cells that both sides read alike. -/
def Common' : Cell R → Prop | .inl (.inr (.rows _)) | .inr (.rows _) => False | _ => True
def lockOf (T : Cells R) : R.L × R.K := Option.getD (T lockAt) 0
def guardOf (T : Cells R) (n : Name) : GuardP R × Guard2 R := Option.getD (T (guardAt n)) 0

/-- Two families of points give the same vectors of a home if they agree on what it reads. -/
theorem vectors_congr {m m' : Mine R} {kits kits' : ℕ} {z : Home p} (k : m.toKeyPart = m'.toKeyPart) (a : ∀ n, z = .attempt n → m.second n = m'.second n)
    (b : ∀ b t, z = .kits b t → kits = kits' ∧ ∀ i < kits, m.wiresP (nameOf b i) = m'.wiresP (nameOf b i) ∧
      m.wires2 (nameOf b i) = m'.wires2 (nameOf b i) ∧ m.bit (nameOf b i) = m'.bit (nameOf b i)) : m.vectors kits z = m'.vectors kits' z := by
  have k₁ : m.s₁ = m'.s₁ := congrArg (·.s₁) k
  have k₂ : m.gram = m'.gram := congrArg (·.gram) k
  have k₃ : m.lock = m'.lock := congrArg (·.lock) k
  funext k s
  cases z with
  | enrol S => cases k <;> simp only [Mine.vectors, k₁, k₂, k₃]
  | attempt n => cases k <;> simp only [Mine.vectors, k₁, k₂, k₃, a n rfl]
  | kits c t =>
    obtain ⟨rfl, h⟩ := b c t rfl
    by_cases lt : R.κ * t + s < kits
    · obtain ⟨h₁, h₂, h₃⟩ := h _ lt
      cases k <;> simp only [Mine.vectors, k₁, k₂, k₃, h₁, h₂, h₃]
    · cases k <;> simp only [Mine.vectors, k₁, k₂, k₃, if_neg lt]

variable (C' : Finset p.Helper) (Cs : Finset p.Holder) (B : Board R)
def kitsOf (z : Home p) : ℕ := ((B.jobs z.batch).map (·.order.kits)).getD 0
/-- The points of a helper on the batch `b`, with these lock keys, screens and factors. -/
def pointsAt (b : Name) (lock : R.L × R.K) (g : Name → GuardP R × Guard2 R) (a : p.Helper) : Mine R :=
  (B.values b lock g).fill C' (B.desk.naming b).slot (B.desk.naming b).points a
/-- The first sums of the rows of a home. -/
def packs (T : Cells R) (z : Home p) (a : p.Helper) : Rows R := (pointsAt C' B z.batch (lockOf T) (guardOf T) a).packed (kitsOf B z) z a
/-- The signers of a home. -/
def signersOf : Home p → Finset p.Holder
  | .enrol S => S
  | z => ((B.jobs z.batch).map (·.order.signers)).getD ∅
/-- The job of a batch stands, and its screens and factors are drawn. -/
def Stands (T : Cells R) (b : Name) : Prop := (∃ J ∈ B.jobs b, J.order.Fits) ∧ ∀ i < p.most, T (guardAt (nameOf b i)) ≠ none
/-- All that the first sums of a home read is fixed. -/
def Settled (T : Cells R) (z : Home p) : Prop := B.key ≠ none ∧ T lockAt ≠ none ∧ #(signersOf B z) = p.T ∧
  match z with | .enrol _ => True | z => Stands B T z.batch
/-- The rows are the first sums less the streams. -/
def Rowed (T : Cells R) (z : Home p) (r : Streams R) (w : p.Helper → Rows R) : Prop :=
  ∀ a k, w a k = packs C' B T z a k - ∑ j ∈ signersOf B z \ Cs, r k a j
def Tie (T T' : Cells R) (z : Home p) : Prop := T (streamAt z) = none ∧ T' (rowAt z) = none ∨
  ∃ r w, T (streamAt z) = some r ∧ T' (rowAt z) = some w ∧ Settled B T z ∧ Rowed C' Cs B T z r w
/-- The relation between the tables. -/
def Tied (T T' : Cells R) : Prop := (∀ c, Common' c → T c = T' c) ∧ ∀ z, Tie C' Cs B T T' z
/-- The key and the jobs stay. -/
def Grows (B B' : Board R) : Prop := (B.key ≠ none → B'.key = B.key) ∧ ∀ b, B.jobs b ≠ none → B'.jobs b = B.jobs b

variable {C' Cs B} {B' : Board R} {T U T' U' : Cells R} {z : Home p}
theorem Grows.refl (B : Board R) : Grows B B := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem Stands.grows {b} (h : Stands B T b) (g : Grows B B') (e : Ext T U) : Stands B' U b ∧ B'.jobs b = B.jobs b := by
  obtain ⟨⟨J, hJ, f⟩, h⟩ := h
  have := g.2 b (by simp [show B.jobs b = some J from hJ])
  exact ⟨⟨⟨J, this ▸ hJ, f⟩, fun i hi => (e.ne (h i hi)).symm ▸ h i hi⟩, this⟩
theorem key_points (h : B'.key = B.key) (b b' lock g g' a) : (pointsAt C' B' b' lock g' a).toKeyPart = (pointsAt C' B b lock g a).toKeyPart := by
  simp only [pointsAt, Mine.fill, Board.values, Desk.naming, Board.desk, h]
theorem Settled.grows (h : Settled B T z) (g : Grows B B') (e : Ext T U) :
    Settled B' U z ∧ signersOf B' z = signersOf B z ∧ packs C' B' U z = packs C' B T z := by
  obtain ⟨k, l, s, h⟩ := h
  have k' := g.1 k
  have l' : lockOf U = lockOf T := by rw [lockOf, e.ne l]; rfl
  have pk (h : ∀ a, (pointsAt C' B' z.batch (lockOf U) (guardOf U) a).vectors (kitsOf B' z) z =
      (pointsAt C' B z.batch (lockOf T) (guardOf T) a).vectors (kitsOf B z) z) : packs C' B' U z = packs C' B T z :=
    funext fun a => funext fun k => by simp only [packs, Mine.packed, h]
  cases z with
  | enrol S => exact ⟨⟨k' ▸ k, (e.ne l).symm ▸ l, s, trivial⟩, rfl, pk fun a => vectors_congr (l' ▸ key_points k' ..) nofun nofun⟩
  | attempt n =>
    obtain ⟨st, j⟩ := Stands.grows h g e
    have sg : signersOf B' (.attempt n) = signersOf B (.attempt n) := by simp only [signersOf, j]
    refine ⟨⟨k' ▸ k, (e.ne l).symm ▸ l, sg ▸ s, st⟩, sg, pk fun a => vectors_congr (l' ▸ key_points k' ..) ?_ nofun⟩
    rintro _ ⟨⟩
    simp only [pointsAt, Mine.fill, Board.values, Desk.naming, Board.desk, j]
  | kits b t =>
    obtain ⟨st, j⟩ := Stands.grows h g e
    have sg : signersOf B' (.kits b t) = signersOf B (.kits b t) := by simp only [signersOf, j]
    refine ⟨⟨k' ▸ k, (e.ne l).symm ▸ l, sg ▸ s, st⟩, sg, pk fun a => vectors_congr (l' ▸ key_points k' ..) nofun ?_⟩
    rintro _ _ ⟨⟩
    obtain ⟨⟨J, hJ, f⟩, gd⟩ := h
    have kk : kitsOf B' (.kits b t) = J.order.kits := by simp only [kitsOf, j, show B.jobs (Home.kits b t : Home p).batch = some J from hJ]; rfl
    refine ⟨by simp only [kitsOf, j], fun i hi => ?_⟩
    have : guardOf U (nameOf b i) = guardOf T (nameOf b i) := congrArg (Option.getD · 0) (e.ne (gd i ((kk ▸ hi).trans_le f.2.2.1)))
    have j' : B'.jobs b = B.jobs b := j
    simp only [pointsAt, Mine.fill, Board.values, Desk.naming, Board.desk, Home.batch, j', this, and_self]
theorem Rowed.grows {r w} (s : Settled B T z) (h : Rowed C' Cs B T z r w) (g : Grows B B') (e : Ext T U) : Rowed C' Cs B' U z r w := fun a k => by
  rw [(s.grows (C' := C') g e).2.1, (s.grows g e).2.2]; exact h a k
theorem Tie.grows (h : Tie C' Cs B T T' z) (g : Grows B B') (e : Ext T U) (e' : Ext T' U') (a : T (streamAt z) = none → U (streamAt z) = none)
    (a' : T' (rowAt z) = none → U' (rowAt z) = none) : Tie C' Cs B' U U' z := by
  rcases h with h | ⟨r, w, h₁, h₂, s, h⟩
  exacts [.inl ⟨a h.1, a' h.2⟩, .inr ⟨r, w, e _ _ h₁, e' _ _ h₂, (s.grows (C' := C') g e).1, h.grows s g e⟩]
theorem Tied.grows (h : Tied C' Cs B T T') (g : Grows B B') : Tied C' Cs B' T T' :=
  ⟨h.1, fun z => (h.2 z).grows g (.refl _) (.refl _) id id⟩
theorem shared {c : Cell R} (hc : Common' c) : Shared (Tied C' Cs B) c := fun T T' h => by
  refine ⟨h.1 c hc, fun v e => ⟨fun c' hc' => ?_, fun z => (h.2 z).grows (.refl _) (.update e v) (.update (h.1 c hc ▸ e) v) ?_ ?_⟩⟩
  · by_cases q : c' = c
    · subst q; simp
    · simp only [update_of_ne q, h.1 c' hc']
  all_goals intro n; rw [update_of_ne (by rintro rfl; exact hc)]; exact n
/-- The right side may draw streams, which nothing reads there. -/
theorem free (h : Tied C' Cs B T T') (z : Home p) (v) (e : T' (streamAt z) = none) : Tied C' Cs B T (update T' (streamAt z) (some v)) :=
  ⟨fun c hc => by rw [update_of_ne (by rintro rfl; exact hc)]; exact h.1 c hc,
    fun y => (h.2 y).grows (.refl _) (.refl _) (.update e v) id fun n => by rw [update_of_ne (show rowAt y ≠ streamAt z from nofun)]; exact n⟩

/-- For a set with a member, rows are uniform. -/
theorem unif_rows (P : p.Helper → Rows R) {S : Finset p.Holder} (hS : S.Nonempty) :
    (unif (Streams R)).map (fun r a k => P a k - ∑ j ∈ S, r k a j) = unif (p.Helper → Rows R) := by
  obtain ⟨i, hi⟩ := hS
  let φ : Streams R →+ (p.Helper → Rows R) :=
    { toFun r a k := ∑ j ∈ S, r k a j, map_zero' := by ext; simp, map_add' _ _ := by ext; simp [sum_add_distrib] }
  have onto : Surjective φ := fun w => ⟨fun k a j => if j = i then w a k else 0, by ext; simp [φ, hi]⟩
  conv_rhs => rw [← unif_map_sub P, ← MoulinCores.Late.unif_map_onto φ onto, PMF.map_comp]
  rfl
/-- **The streams of a home against its rows.** -/
theorem tie (few : #Cs < p.T) (s : Settled B T z) (h : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' (tab (.rows z)) (mine (.rows z))
    fun r w U U' => U' (rowAt z) = some w ∧ Rowed C' Cs B T z r w := by
  unfold Cp
  rw [show tab (.rows z) = call (R := Cell.Val R) (streamAt z) from rfl, show mine (.rows z) = call (R := Cell.Val R) (rowAt z) from rfl,
    lawWith_call, lawWith_call]
  rcases h.2 z with ⟨e, e'⟩ | ⟨r, w, e, e', -, t⟩
  · have ne : (signersOf B z \ Cs).Nonempty := sdiff_nonempty.2 fun sub => by have := card_le_card sub; rw [s.2.2.1] at this; omega
    have law : Cell.law R (rowAt z) = (Cell.law R (streamAt z)).map fun (r : Streams R) a k => packs C' B T z a k - ∑ j ∈ signersOf B z \ Cs, r k a j := by
      have := unif_rows (packs C' B T z) ne
      convert this.symm using 2 <;> simp only [Cell.law, Own.law, Table.law] <;> congr!
    rw [ro_none _ e, ro_none _ e', law, PMF.map_comp]
    refine coupled_maps _ fun r _ => ⟨⟨update_self (rowAt z) _ T', fun _ _ => rfl⟩, ⟨fun c hc => ?_, fun y => ?_⟩, .update e _, .update e' _⟩
    · simp only [comp_apply]
      rw [update_of_ne (by rintro rfl; exact hc), update_of_ne (by rintro rfl; exact hc), h.1 c hc]
    · by_cases q : y = z
      · subst q
        exact .inr ⟨r, _, update_self (streamAt y) _ T, update_self (rowAt y) _ T', (s.grows (C' := C') (.refl _) (.update e _)).1,
          Rowed.grows s (fun _ _ => rfl) (.refl _) (.update e _)⟩
      · refine (h.2 y).grows (.refl _) (.update e _) (.update e' _) (fun n => ?_) fun n => ?_ <;> simp only [comp_apply] <;>
          rw [update_of_ne (by simpa using q)] <;> exact n
  · rw [ro_some _ e, ro_some _ e']
    exact Coupled.pure ⟨⟨e', t⟩, h, .refl _, .refl _⟩

end OutsideTables.Wire.RowStep

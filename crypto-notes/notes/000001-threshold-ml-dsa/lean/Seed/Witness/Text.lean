import Seed.Statement.Game
import Seed.Proof.Hankel
/-! # The parameters of the specification meet the premises

One session of 25 parties at the points 1 to 25 of F_3329, with f = 8 and T = 17, heads and masks of 21 values, a coin
of 246 values, and tails of 205 values on keyed rows. -/
noncomputable section
namespace Seed.Witness
open Classical Finset Setup

abbrev Zp := ZMod 3329
instance prime3329 : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
/-- Keys and seeds of 32 bytes. -/
abbrev Key := Fin (2 ^ 256)
/-- The points 1 to n. -/
def pts (n : ℕ) : Finset Zp := (range n).image fun i => ((i + 1 : ℕ) : Zp)
/-- A head and a tail as one vector, head first. -/
def join (a t : ℕ) : ((Fin a → Zp) × (Fin t → Zp)) →ₗ[Zp] (Fin (a + t) → Zp) where
  toFun y := Fin.append y.1 y.2
  map_add' y z := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c y := by ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
/-- The setup of the specification. With checked = false the MAC is dropped, for a control. -/
def text {U V : Type} (row : U → V) (keyed : V → Prop) (checked : Bool := true) : Setup Zp Unit U V Zp where
  row := row
  committee _ := pts 25
  party _ j := j
  f _ := 8
  T _ := 17
  a := 21
  w := 21
  c := 246
  t v := if keyed v then 205 else 0
  mac _ g := if checked then hankel 21 g ∘ₗ join _ _ else 0

theorem card_pts {n : ℕ} (h : n ≤ 25) : #(pts n) = n := by
  rw [pts, card_image_of_injOn, card_range]
  intro i hi j hj e
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  simp only [coe_range, Set.mem_Iio] at hi hj
  omega
theorem pts_mono {m n : ℕ} (h : m ≤ n) : pts m ⊆ pts n := image_subset_image (range_subset_range.2 h)
theorem zero_notMem_pts : (0 : Zp) ∉ pts 25 := fun h => by
  obtain ⟨i, hi, e⟩ := mem_image.1 h
  have := (ZMod.natCast_eq_zero_iff _ _).1 e
  have := Nat.le_of_dvd (by omega) this
  have := mem_range.1 hi
  omega

theorem join_ne {a t : ℕ} {d : (Fin a → Zp) × (Fin t → Zp)} (h : d ≠ 0) : join a t d ≠ 0 := fun e => h <| by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [join] using congrFun e (Fin.castAdd t i)
  · simpa [join] using congrFun e (Fin.natAdd a i)

variable {U V : Type} (row : U → V) (keyed : V → Prop)
/-- All of Ok but the bound on the MAC holds with or without the MAC. -/
theorem text_counts (checked : Bool) : ∀ s, 0 ∉ (text row keyed checked).committee s ∧
    #((text row keyed checked).committee s) ≤ 25 ∧ (text row keyed checked).f s < (text row keyed checked).T s :=
  fun _ => ⟨zero_notMem_pts, (card_pts le_rfl).le, (by norm_num : 8 < 17)⟩
theorem text_ok : (text row keyed).Ok 25 (1 / 3329 ^ 21) := by
  refine ⟨by positivity, text_counts row keyed true, fun v d y hd => ?_⟩
  have := hankelUniversal Zp 21 246 (21 + if keyed v then 205 else 0) (by split_ifs <;> omega) _ y (join_ne hd)
  rw [ZMod.card] at this
  exact le_of_eq (by exact_mod_cast this)
end Seed.Witness

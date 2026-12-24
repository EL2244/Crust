import SeedEngine.Specified.Witness.RichHash
import SeedEngine.Specified.Witness.SizeSeeds

/-! # The second instance: what a seed gives

Sources, masks and blinds stand in three long streams. Each residue has 32 spare strings. The entries of a stream stand by kind in a fixed order,
which is not that of section 2 of `specs/seed-engine.md`. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open Size (Coded Laned Lane resLane laneEq bitLanes wideLanes coords Cell rest length_rest Where Bits position_injective readAt refusedIn cutAt
  refusedIn_varies readAt_near readAt_timed allBits)

variable (Z : Terms)

/-- An element of a check ring. -/
@[reducible] def ringLanes : (c : (G Z).Rg) → Laned ((G Z).ring c).Λ
  | .two => wideLanes
  | .odd m => .many (resLane m) (pair.degree m) ((Equiv.piCongrRight fun _ => laneEq m).trans (coords _ _))
  | .more r => r.elim

/-- A residue. -/
@[reducible] def resLanes (m : Bool) : Laned (Res m) := .one (resLane m) (laneEq m)

/-- A whole value. -/
@[reducible] def overLanes (m : Bool) : Laned (Over m) := ringLanes Z (.odd m)

/-- The entries of the part for the program: its sources and its masks. -/
@[reducible] def streamCode : Laned (G Z).Stream :=
  ((Coded.pi fun _ => bitLanes 10).prod <| (Coded.pi fun _ => resLanes true).prod <| (resLanes false).prod (overLanes Z true)).prod <|
    (Coded.pi fun _ => resLanes true).prod <| (Coded.pi fun _ => .one .bit (.refl _)).prod (overLanes Z true)

/-- The entries of the part for link and check. -/
@[reducible] def sideCode : Laned (G Z).Side := .via
  ((Coded.pi fun _ => .pi fun t : (G Z).Sums => resLanes t.1).prod <| (Coded.pi fun _ => wideLanes).prod <|
    (Coded.pi fun _ => .pi fun _ => bitLanes _).prod <| (Coded.pi fun _ => .pi fun _ => bitLanes _).prod <|
    (Coded.pi fun _ => .pi fun _ => wideLanes.prod wideLanes).prod <|
    (Coded.pi fun c => .pi fun _ => .pi fun _ => ringLanes Z c).prod (.pi fun c => .pi fun _ => ringLanes Z c))
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩,
    fun s => (s.nu, s.coin, s.nbit, s.kbit, s.part, s.level, s.last), fun _ => rfl, fun _ => rfl⟩

/-- What a seed gives under a name. -/
abbrev Seeded := (G Z).Stream × (G Z).Side × ((G Z).H → (c : (G Z).Rg) → (G Z).Tested → ((G Z).ring c).Λ)

/-- Its entries. -/
@[reducible] def seedCode : Laned (Seeded Z) :=
  (streamCode Z).prod ((sideCode Z).prod (.pi fun _ => .pi fun c => .pi fun _ => ringLanes Z c))

/-- The stream of an entry: sources, masks or blinds. -/
def home : (seedCode Z).ι → Fin 3
  | .inl (.inl _) | .inr (.inl (.inl _)) | .inr (.inl (.inr (.inl _))) => 0
  | .inl (.inr _) | .inr (.inl (.inr (.inr _))) => 1
  | .inr (.inr _) => 2

theorem tally_ring (c : (G Z).Rg) (a : Lane) : (ringLanes Z c).tally a = match c, a with
    | .two, .bit => 256
    | .odd true, .big => 11
    | .odd false, .small => 26
    | _, _ => 0 := by
  rcases c with _ | (_ | _) | r
  iterate 3 cases a <;> exact (Coded.tally_many ..).trans (by simp [show pair.degree true = 11 from rfl, show pair.degree false = 26 from rfl])
  exact r.elim

theorem tallies : (seedCode Z).tally .bit ≤ 2 ^ 20 + 2 ^ 18 ∧ (seedCode Z).tally .big ≤ 2 ^ 13 ∧ (seedCode Z).tally .small ≤ 2 ^ 14 := by
  have := Z.few
  have := Z.slots_le
  have k (x : ℕ) : Z.N * ((Z.κ + 1 + 1) * x) ≤ 31 * (13 * x) := Nat.mul_le_mul Z.few (Nat.mul_le_mul_right _ (by omega))
  have k₁ := k 256
  have k₂ := k 11
  have k₃ := k 26
  have a := sum_sums Z fun m => (pair.modulus m).nbits
  have b := sum_sums Z fun m => (pair.modulus m).kbits
  have c (x : Lane) := sum_sums Z fun m => if resLane m = x then 1 else 0
  have n : (pair.modulus true).nbits = 23 ∧ (pair.modulus false).nbits = 10 ∧ (pair.modulus true).kbits = 43 ∧
    (pair.modulus false).kbits = 31 := ⟨rfl, rfl, rfl, rfl⟩
  rw [n.1, n.2.1] at a
  rw [n.2.2.1, n.2.2.2] at b
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Coded.tally_prod, Coded.tally_pi, Coded.tally_via, Coded.tally_one, Coded.tally_many, tally_ring, sum_rings, c, if_true,
      reduceCtorEq, if_false, a, b, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
      smul_eq_mul, show parts 11 = 66 from rfl, show pair.degree true = 11 from rfl, mul_zero, add_zero, zero_add, mul_one]
    omega

/-- Each of the three streams fits `2¹⁷` cells. -/
theorem fit (k : Fin 3) : ((fun _ => [] : Fin 3 → List (Cell (seedCode Z).ι)) k ++ rest (seedCode Z).kind).length ≤ 2 ^ 17 := by
  have b := length_rest (seedCode Z).kind
  have c := tallies Z
  rw [← Coded.tally_eq, ← Coded.tally_eq, ← Coded.tally_eq] at b
  rw [List.nil_append]
  omega

set_option exponentiation.threshold 400 in
theorem tallies_cost : ((seedCode Z).tally .big : ℝ) / 2 ^ 320 + (seedCode Z).tally .small / 2 ^ 277 ≤ 1 / 2 ^ 262 := by
  have a : ((seedCode Z).tally .big : ℝ) ≤ 2 ^ 13 := by exact_mod_cast (tallies Z).2.1
  have b : ((seedCode Z).tally .small : ℝ) ≤ 2 ^ 14 := by exact_mod_cast (tallies Z).2.2
  refine le_trans (add_le_add (div_le_div_of_nonneg_right a (by positivity)) (div_le_div_of_nonneg_right b (by positivity))) ?_
  norm_num

variable {M n w : ℕ} (h : 2 ^ 17 ≤ M) (place : Where M ↪ Fin n × Fin w) {Raw : Type} (e : Raw ≃ (Fin 3 → Fin n → Fin (w * 4) → Fin 256))

/-- The places of all bits of strings, where `place` puts cells and spare strings into units of `w` cells. -/
def seedPlaces : Bits (seedCode Z).kind ↪ Fin 3 × (Fin n × Fin w) × Fin 32 := Embedding.trans
  ⟨_, position_injective _ (home Z) (fun _ => []) fun k => (fit Z k).trans h⟩ ((Embedding.refl _).prodMap (place.prodMap (.refl _)))

/-- The values of a seed. -/
def seedRead : Raw → Seeded Z := readAt (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z h place)
/-- Its refused strings. -/
def seedRefused : Raw → (seedCode Z).Marks := refusedIn (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z h place)

/-- Both come from the strings into which the stream is cut, and the refused strings differ between streams. -/
theorem seedRefused_shows : (∃ (Rest : Type) (x : Raw ≃ (seedCode Z).Strings × Rest), ∀ t,
    seedRead Z h place e t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
    seedRefused Z h place e t = fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
    ∃ t t', seedRefused Z h place e t ≠ seedRefused Z h place e t' :=
  ⟨⟨_, cutAt (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z h place), fun _ => ⟨rfl, rfl⟩⟩, refusedIn_varies (seedCode Z) _ _
    (i := .inl (.inr (.inl ⟨(none, 0), ()⟩))) rfl⟩

variable [Fintype Raw] [Nonempty Raw]

theorem seedRead_near : statDist ((unif Raw).map (seedRead Z h place e)) (unif (Seeded Z)) ≤ 1 / 2 ^ 262 :=
  (readAt_near ..).trans (tallies_cost Z)

theorem seedRead_timed : leak (seedRead Z h place e) (seedRefused Z h place e) ≤ 1 / 2 ^ 262 :=
  (readAt_timed ..).trans (tallies_cost Z)

end SeedEngine.Specified.Witness.Rich

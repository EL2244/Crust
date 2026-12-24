import ExactSeeds.Robust.Witness.EngineRings
import ExactSeeds.Robust.Statement.Standard
/-! # The robust form on points: engines at the sizes of the design

One engine is written out for all choices of points of bits, caps, block counts and rounds of levels. It admits all layouts. It meets the
rules of the statement if these choices meet theirs, and only its two sets of holders depend on the corrupt set. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
open SeedEngine (Sets)
open SeedEngine.Witness
open RobustTools (Checks)
open Shares (Rg Seat Place Product)
open Shares.Witness (K node exists_node card_K height_le)
open SlotRuns.Witness (rank rank_lt rank_inj fill fill_inj fill_lt room le_room coord coord_pow intoBits spotsE fit_le card_bits)

/-- The choices that a profile leaves open: points of bits in the field with `2 ^ m` elements, the caps on runs, on levels, on rows and on products
of accounts, and block counts and rounds of levels for each mode. -/
structure Recipe (Γ : Profile) where
  (m : ℕ) (deg : m ∣ 8) (fit : Γ.N + (Γ.f + 1) ≤ 2 ^ m) (most deep cap span : ℕ) (blocks : Mode → Rg → List ℕ) (levels : Mode → ℕ)

variable {Γ : Profile} (X : Recipe Γ) (C : Finset (Fin Γ.N)) (plus : Sets (Fin Γ.N) Γ.f)
theorem le_wide (most : ℕ) (c : Rg) : Fintype.card (Fin most × Place Γ.σ c) ≤ room most Γ.σ * (Γ.f + 1) :=
  (le_room most Γ.σ c).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
/-- The engine with these choices. Modulo a prime, holder `j` stands at `j + 1` and slot `s` at `-s`, counted from 0. Each slot fills its vectors
of a check and its bundles from the first position. An account may have as many inputs as rows. -/
def Recipe.engine : Engine Γ where
  corrupt := C
  plus := plus
  E := GaloisField 2 X.m
  bit := algebraMap _ _
  ptsE := (spotsE X.deg (Nat.succ_pos _) X.fit).points
  ptsP := (primeSpots (Shares.Rg.size .short) _ _ ((fit_le X.deg X.fit).trans (by decide))).points
  ptsQ := (primeSpots (Shares.Rg.size .long) _ _ ((fit_le X.deg X.fit).trans (by decide))).points
  slotsE := Spots.slots _
  slotsP := Spots.slots _
  slotsQ := Spots.slots _
  K := K
  embE := intoBits X.deg
  embP := algebraMap (Shares.Rg.V .short) _
  embQ := algebraMap (Shares.Rg.V .long) _
  node := node
  Dg := Fin 512 → ZMod 2
  Salt := Fin 256 → ZMod 2
  most := X.most
  deep := X.deep
  room := room X.most Γ.σ * (Γ.f + 1)
  Wt := Wt Γ.σ
  weight := weight Γ.σ
  left w i s := w.1 (i, s)
  right w _ _ h := w.2 (h.castLE (height_le _)).succ
  admits _ := True
  laid := ⟨⟨⟨0, 0, 0, 0, 0⟩, trivial⟩⟩
  blocks _ := X.blocks
  levels _ := X.levels
  lay _ mode L c t := rank (entries Γ.σ mode L c t)
  wide := X.m
  θ b := (powers X.m).gen ^ b
  coordE := coord X.m
  pos c k := pos (if c = .two then X.m else 1) k (le_room X.most Γ.σ c)
  zone _ k _ _ := zone k
  line c D := fill (if c = .two then X.m else 1) (le_wide X.most c) D fun _ => ()
  Al _ := Fin (side X.cap)
  Ar _ := Fin (side X.cap)
  pair _ := cell X.cap
  cap := X.cap
  inputs := X.cap
  span := X.span
  depth := (cuts X.span).length
  cuts := cuts

/-- The rules on block counts. They hold all products of one attempt, or of five in an audit, and `x₀`. -/
def Recipe.Good : Prop := ∀ mode c, c ≠ .long → X.blocks mode c ≠ [] ∧ (∀ b ∈ X.blocks mode c, 1 ≤ b ∧ b ≤ 8) ∧
  (X.blocks mode c).length ≤ X.deep ∧ (X.blocks mode c).length ≤ X.levels mode + (if mode = .one ∧ c = .short then 1 else 0) ∧
  covered mode * Fintype.card (Product Γ.σ c) < (X.blocks mode c).prod

namespace Recipe
theorem width_eq (c : Rg) : (X.engine C plus).width c = if c = .two then X.m else 1 := by cases c <;> rfl
theorem m_pos : 0 < X.m := Nat.pos_of_dvd_of_pos X.deg (by decide)
theorem width_pos (c : Rg) : 0 < if c = .two then X.m else 1 := by have := X.m_pos; split_ifs <;> omega
theorem mem_entries {mode L c t p} (h : (X.engine C plus).Entry mode L c t p) : p ∈ entries Γ.σ mode L c t :=
  mem_filter.2 ⟨mem_univ _, by cases p <;> exact h⟩
/-- The engine meets the rules of the statement. -/
theorem valid (h : X.Good) : (X.engine C plus).Valid where
  nodes c := (exists_node c).choose_spec
  weights c d ne := by
    have e (v : c.V) : (X.engine C plus).emb c ((X.engine C plus).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((X.engine C plus).emb c).comp _) _) v
    simp only [e]
    exact weight_sound Γ.σ c d ne
  joined _ _ _ _ := rfl
  folds _ mode c hc :=
    let ⟨a, b, d, e, f⟩ := h mode c hc
    ⟨a, b, d, e, fun _ _ => ⟨fun _ x _ y => rank_inj (X.mem_entries C plus x) (X.mem_entries C plus y),
      fun _ x => (rank_lt (X.mem_entries C plus x)).trans_le ((card_entries ..).trans f)⟩⟩
  coords _ hb _ hb' := coord_pow X.deg hb hb'
  pos c k D g one := ⟨card_zone k one, fun y hy => ⟨(mem_zone _ k (le_room X.most Γ.σ c) D g y _).2 rfl,
    (Nat.mod_lt _ (X.width_pos c)).trans_eq (X.width_eq C plus c).symm,
    fun _ hy' => pos_inj _ k (le_room X.most Γ.σ c) D g hy hy'⟩⟩
  line c D := ⟨fun _ hy _ hy' => fill_inj _ (le_wide X.most c) D _ hy hy' rfl,
    fun _ _ => (Nat.mod_lt _ (X.width_pos c)).trans_eq (X.width_eq C plus c).symm⟩
  pairs _ := cell_inj X.cap
  cuts n h := ⟨cuts_mem n, lt_cuts n, length_cuts h⟩
  embeds := (intoBits X.deg).injective
/-- It has the sizes of the design. -/
theorem sized (h : X.most ≤ 2 ^ 16) : (X.engine C plus).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  dg := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  salt := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := h
/-- It fits each set of at most `f` corrupt holders, for a suitable `C⁺`. -/
theorem fits (V : Γ.Valid) (h : X.Good) (few : #C ≤ Γ.f) : ∃ U, (X.engine C U).Fits := by
  have := V.holders
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq few (by rw [Fintype.card_fin]; omega)
  exact ⟨⟨U, card⟩, V, X.valid _ _ h, sub⟩
/-- Each slot fills the bundles of its group from the first. -/
theorem pos_lt (c k D g) : ∀ y ∈ D, ((X.engine C plus).pos c k D g y).1.val / (Γ.f + 1) * (X.engine C plus).width c +
    ((X.engine C plus).pos c k D g y).2 < #{y' ∈ D | g y' = g y} := fun y hy => by
  rw [width_eq]
  refine ((pos_turn _ k (le_room X.most Γ.σ c) D g y).trans_lt (turn_lt D g hy)).trans_eq (congrArg card ?_)
  exact filter_congr_decidable ..
/-- Unpacked places fill their bundles from the first. -/
theorem line_lt (c D) : ∀ y ∈ D, ((X.engine C plus).line c D y).1.val * (X.engine C plus).width c + ((X.engine C plus).line c D y).2 < #D :=
  fun y hy => by
  rw [width_eq]
  exact (fill_lt _ (le_wide X.most c) D (fun _ => ()) hy).trans_le (@card_filter_le _ _ _ (_))
/-- The statement of a party lies within the caps if each ring has at most `cap` rows and at most `span` products. -/
theorem capped {ρ : Rule} (A : Mat) (t : Vec 6 Fq) (m : (X.engine C plus).Mem ρ) (j) (l : (X.engine C plus).Items ℕ)
    (h : ∀ c, (m.claim A t j l c).all.length ≤ X.cap ∧ (m.claim A t j l c).products.length ≤ X.span) : Capped (m.claim A t j l) := by
  have e (c) : (m.claim A t j l c).blocks = if (m.claim A t j l c).Plain then [] else cuts (m.claim A t j l c).products.length := rfl
  refine ⟨fun c => ⟨(h c).1, ?_⟩, Finset.sup_le fun c _ => ?_, fun c => le_trans ?_ (h c).1⟩
  · rw [e]
    split_ifs
    exacts [rfl, ⟨cuts_mem _, lt_cuts _⟩]
  · rw [e]
    split_ifs
    exacts [Nat.zero_le _, length_cuts (h c).2]
  · simp [RobustTools.Claim.all]
end Recipe
end ExactSeeds.Robust.Witness

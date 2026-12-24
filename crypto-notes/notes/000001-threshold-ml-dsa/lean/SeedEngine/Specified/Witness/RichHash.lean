import SeedEngine.Specified.Witness.RichSetting
import SeedEngine.Specified.Witness.SizeHash

/-! # The second instance: the hash, and coins from its streams

The first coin has two keys with pages of 1,088 bytes under each, and a salt hashes 64 fresh bytes. Coins, weights and exponents are read in turn
by the rules of the specification. Their order in a stream is fixed, but it is not the order of the specification. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open Size (Page Coded Turned rule rule_ok resItem resEq resCode coords digits course decode fits seldom flat)

variable (Z : Terms)

/-- An element of `K` is one entry of 32 bytes, and an element of the field of a modulus is 11 or 26 residues. -/
@[reducible] def ringCode : (c : (G Z).Rg) → Turned ((G Z).ring c).Λ
  | .two => .one .element (digits.trans (coords 2 256))
  | .odd m => .many (resItem m) (pair.degree m) ((Equiv.piCongrRight fun _ => resEq m).trans (coords _ _))
  | .more r => r.elim

/-- The coins of a round. -/
@[reducible] def coinCode : Turned (G Z).Coins :=
  .pi fun c => ((Coded.pi fun _ => ringCode Z c).prod (.pi fun _ => ringCode Z c)).prod (ringCode Z c)
/-- The weights and exponents of the link. -/
@[reducible] def linkCode : Turned (G Z).Expansion :=
  (Coded.pi fun t : (G Z).Sums => .pi fun _ => resCode t.1).prod (.pi fun _ => .one .exponent (.refl _))

/-- The weights modulo 1021 stand under the second key. -/
def linkHome : (linkCode Z).ι → Fin 2
  | .inl ⟨⟨false, _⟩, _⟩ => 1
  | _ => 0

/-- The bytes under each of the two keys. -/
def twoParts : (G Z).Tail ≃ (Fin 2 → Fin (2 ^ 13 * 1088) → Fin 256) := Equiv.piCongrRight fun _ => flat
/-- All bytes as one list. -/
def onePart : (G Z).Tail ≃ (Fin 1 → Fin (2 * (2 ^ 13 * 1088)) → Fin 256) := (twoParts Z).trans (flat.trans (Equiv.funUnique _ _).symm)

/-- The three courses: for the coins of a round, and for the two opened coins. -/
def courses : Option Bool → Course (G Z).Tail
  | none => course rule (coinCode Z) 0 [] (onePart Z)
  | some false => course rule (linkCode Z) (linkHome Z) [] (twoParts Z)
  | some true => course rule (linkCode Z) 0 [] (onePart Z)

/-- The coins of a round. -/
def coins (_ : ℕ) : (G Z).Coins × (G Z).Tail → (G Z).Coins := (courses Z none).read (decode rule (coinCode Z) (n := 1) 0 [])
/-- The expansions. -/
def expand : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion
  | false => (courses Z (some false)).read (decode rule (linkCode Z) (linkHome Z) [])
  | true => (courses Z (some true)).read (decode rule (linkCode Z) (n := 1) 0 [])

/-- The program. -/
abbrev program : (G Z).Program := packed Z (coins Z) (expand Z)
/-- The profile. -/
abbrev profile : (G Z).Profile := rules Z (coins Z) (expand Z)

/-- The hash. A salt hashes the name of the key, the name of the set-up and the party beside its fresh bytes. -/
@[reducible] def hashing : Hashing (G Z) where
  Page := Page
  No := Fin (2 ^ 128)
  first := ⟨2, fun _ => 2 ^ 13, fun _ => Fin.castLEEmb (by norm_num)⟩
  join := .refl _
  Fresh := Fin 64 → Fin 256
  Beside := Digest × Digest × Fin Z.N

theorem follows : Follows (courses Z) (program Z) :=
  ⟨fun _ => ⟨none, _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩, fun
    | false => ⟨some false, _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩
    | true => ⟨some true, _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩⟩

theorem sum_rings (f : (G Z).Rg → ℕ) : ∑ c, f c = f .two + f (.odd true) + f (.odd false) := by
  have : (univ : Finset (G Z).Rg) = {.two, .odd true, .odd false} := by
    ext c
    rcases c with _ | (_ | _) | r
    exacts [by simp, by simp, by simp, r.elim]
  rw [this, sum_insert (by simp), add_assoc]
  exact congrArg _ (sum_pair fun h => Bool.noConfusion (Ring3.odd.inj h))

theorem sum_sums (f : Bool → ℕ) : ∑ t : (G Z).Sums, f t.1 = 9 * f true + 20 * f false := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Fintype.sum_bool _

theorem card_coins : Fintype.card (coinCode Z).ι ≤ 2 ^ 17 := by
  have := Z.few
  have := Z.slots_le
  have a : Fintype.card (G Z).A = 15 + 4 * Z.κ + (1 + (2 + (Z.N * 66 + Z.N))) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_place]; rfl
  simp only [Fintype.card_sigma, Fintype.card_sum, sum_const, card_univ, a, sum_rings, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_empty, smul_eq_mul, show pair.degree true = 11 from rfl, show pair.degree false = 26 from rfl]
  omega

theorem card_link : Fintype.card (linkCode Z).ι ≤ 2 ^ 17 := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_unit, Fintype.sum_unique]
  rw [sum_sums Z fun _ => 1]
  norm_num

theorem courses_short (i) : (#{t | (courses Z i).Short t} : ℝ) ≤ 2 * (1 / 2 ^ 450) * Fintype.card (G Z).Tail := by
  rcases i with _ | _ | _
  · refine (seldom rule _ _ _ _ rule_ok _ (card_coins Z) fun _ => by norm_num).trans ?_
    gcongr; norm_num
  · exact_mod_cast seldom rule _ _ _ _ rule_ok _ (card_link Z) fun _ => by norm_num
  · refine (seldom rule _ _ _ _ rule_ok _ (card_link Z) fun _ => by norm_num).trans ?_
    gcongr; norm_num

set_option exponentiation.threshold 500 in
/-- **The program reads fair coins, and all streams of the hash but a share `2⁻²⁶⁰` hold enough strings for it.** -/
theorem read_well : (program Z).Fair ∧ Suffices (profile Z) (1 / 2 ^ 260) := by
  obtain ⟨a, s, b, c⟩ := Proof.followed (G Z) (profile Z) _ (courses Z) _ (courses_short Z) fun x y h => by
    cases h; exact follows Z
  refine ⟨a 0 _ rfl, s, b.trans ?_, c⟩
  gcongr
  rw [Fintype.card_option, Fintype.card_bool]
  norm_num

end SeedEngine.Specified.Witness.Rich

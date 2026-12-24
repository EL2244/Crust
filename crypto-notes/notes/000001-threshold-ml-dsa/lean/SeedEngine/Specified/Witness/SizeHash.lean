import SeedEngine.Specified.Witness.SizeSetting
import SeedEngine.Specified.Witness.SizeCode

/-! # The engine as specified at its sizes: the hash, and coins from its streams

The first coin has two keys with pages of 1,088 bytes under each, and a salt hashes 64 fresh bytes. The program reads the entries that it
uses from the front of a stream, in the order of sections 4, 5 and 10 of `specs/seed-engine.md`. All other entries follow. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)

/-- The kinds of entries in a stream that is read in turn. -/
inductive Item
  | bit
  | big
  | small
  | element
  | exponent

instance : Fintype Item := Fintype.ofEquiv _ (proxy_equiv% Item)

/-- One bit takes a byte. The other rules are BelowQ, BelowP, and those for elements of `K` and for exponents. -/
@[reducible] def rule : Item → Rule
  | .bit => ⟨1, 1, 2⟩
  | .big => .belowQ
  | .small => .belowP
  | .element => .element
  | .exponent => .exponent

theorem rule_ok (a : Item) : (rule a).Ok ∧ (rule a).bytes ≤ 32 ∧ (rule a).refusal ≤ 1 / 2 ^ 8 := by
  have k (d) (h) := (Proof.stringFigures.1 d h).imp_right le_of_lt
  cases a
  · exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by norm_num [Rule.refusal]⟩
  all_goals exact ⟨(k _ (by simp)).1, by decide, (k _ (by simp)).2⟩

/-- Values as entries of these kinds. -/
abbrev Turned := Coded fun a => (rule a).m

/-- The kind of a residue. -/
@[reducible] def resItem : Bool → Item
  | true => .big
  | false => .small
/-- Its values. -/
def resEq : (m : Bool) → ZMod (rule (resItem m)).m ≃ ZMod (pair.modulus m).p
  | true => .refl _
  | false => .refl _

/-- An element of a check field by its coordinates. -/
def coords (p k : ℕ) [Fact p.Prime] [NeZero k] : (Fin k → ZMod p) ≃ GaloisField p k := (basisP p k).equivFun.symm.toEquiv
/-- A number of 256 bits as its bits, lowest first. -/
def digits : ZMod (2 ^ 256) ≃ (Fin 256 → ZMod 2) := (ZMod.finEquiv _).symm.toEquiv.trans (finFunctionFinEquiv (m := 2) (n := 256)).symm

variable (Z : SeedEngine.Witness.Sizes)

/-- A residue is one entry. -/
@[reducible] def resCode (m : Bool) : Turned (ZMod (pair.modulus m).p) := .one (resItem m) (resEq m)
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

/-- The rows of the check in order: the two coins, and for each dealer the parts that end a layer and then its leaves. -/
def rows : List (G Z).A := [.inr (.inl false), .inr (.inl true)] ++ (List.finRange Z.N).flatMap fun j =>
  ((List.finRange (parts 11)).filter fun i => ∃ k, i.val + 1 = parts (k + 1)).map (fun i => .inr (.inr (.inl (j, i)))) ++
    [.inr (.inr (.inr j))]
/-- The sums of a modulus in order. -/
def sumsOf (m : Bool) : List (G Z).Sums := (List.finRange _).map fun t => ⟨m, t⟩
/-- The nine sums modulo `q`, and then the twenty modulo 1021. -/
def sums : List (G Z).Sums := sumsOf Z true ++ sumsOf Z false

/-- What a round uses: the weights of the rows, or the coin of a level. -/
def coinOrder : Bool → List (coinCode Z).ι
  | false => (rows Z).map fun a => ⟨.two, .inl (.inl ⟨a, ()⟩)⟩
  | true => [⟨.two, .inr ()⟩]
/-- What an opened coin gives: the first the weights, and the second the exponents. -/
def linkOrder : Bool → List (linkCode Z).ι
  | false => (sums Z).map fun t => .inl ⟨t, (), ()⟩
  | true => (sums Z).map fun t => .inr ⟨t, ()⟩
/-- The weights modulo 1021 stand under the second key. -/
def linkHome : (linkCode Z).ι → Fin 2
  | .inl ⟨⟨false, _⟩, _⟩ => 1
  | _ => 0

/-- The bytes under each of the two keys. -/
def twoParts : (G Z).Tail ≃ (Fin 2 → Fin (2 ^ 13 * 1088) → Fin 256) := Equiv.piCongrRight fun _ => flat
/-- All bytes as one list. -/
def onePart : (G Z).Tail ≃ (Fin 1 → Fin (2 * (2 ^ 13 * 1088)) → Fin 256) := (twoParts Z).trans (flat.trans (Equiv.funUnique _ _).symm)

/-- The four courses: for weights, for levels, and for the two opened coins. -/
def courses : Bool × Bool → Course (G Z).Tail
  | (false, b) => course rule (coinCode Z) 0 (coinOrder Z b) (onePart Z)
  | (true, false) => course rule (linkCode Z) (linkHome Z) (linkOrder Z false) (twoParts Z)
  | (true, true) => course rule (linkCode Z) 0 (linkOrder Z true) (onePart Z)

/-- The coins of round `r`. Round 5 gives the weights, and each later one the coin of a level. -/
def coins (r : ℕ) : (G Z).Coins × (G Z).Tail → (G Z).Coins :=
  (courses Z (false, decide (5 < r))).read (decode rule (coinCode Z) (n := 1) 0 (coinOrder Z (decide (5 < r))))
/-- The expansions. -/
def expand : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion
  | false => (courses Z (true, false)).read (decode rule (linkCode Z) (linkHome Z) (linkOrder Z false))
  | true => (courses Z (true, true)).read (decode rule (linkCode Z) (n := 1) 0 (linkOrder Z true))

variable (pick : Fin Z.N → Bool)

/-- The program. -/
abbrev program : (G Z).Program := core Z pick (coins Z) (expand Z)
/-- The profile. -/
abbrev profile : (G Z).Profile := rules Z pick (coins Z) (expand Z)
/-- An honest plan. -/
abbrev plan : (G Z).Table → Fin Z.N → (G Z).Plan := planOf Z pick (coins Z) (expand Z)

/-- The hash. A salt hashes the name of the key, the name of the set-up and the party beside its fresh bytes. -/
@[reducible] def hashing : Hashing (G Z) where
  Page := Page
  No := Fin (2 ^ 128)
  first := ⟨2, fun _ => 2 ^ 13, fun _ => Fin.castLEEmb (by norm_num)⟩
  join := .refl _
  Fresh := Fin 64 → Fin 256
  Beside := Digest × Digest × Fin Z.N

theorem follows : Follows (courses Z) (program Z pick) :=
  ⟨fun r => ⟨(false, decide (5 < r)), _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩, fun
    | false => ⟨(true, false), _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩
    | true => ⟨(true, true), _, fits rule _ _ _ _ fun a => (rule_ok a).1, rfl⟩⟩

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

variable [few : Fact (Z.N ≤ 31)]

theorem card_coins : Fintype.card (coinCode Z).ι ≤ 2 ^ 17 := by
  have := few.out
  have a : Fintype.card (G Z).A = 2 + (2 + (Z.N * 66 + Z.N)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; rfl
  simp only [Fintype.card_sigma, Fintype.card_sum, sum_const, card_univ, a, sum_rings, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_empty, smul_eq_mul, show pair.degree true = 11 from rfl, show pair.degree false = 26 from rfl]
  omega

omit few in
theorem card_link : Fintype.card (linkCode Z).ι ≤ 2 ^ 17 := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_unit, Fintype.sum_unique]
  rw [sum_sums Z fun _ => 1]
  norm_num

theorem courses_short (i) : (#{t | (courses Z i).Short t} : ℝ) ≤ 2 * (1 / 2 ^ 450) * Fintype.card (G Z).Tail := by
  rcases i with ⟨_ | _, b⟩
  · refine (seldom rule _ _ _ _ rule_ok _ (card_coins Z) fun _ => by norm_num).trans ?_
    gcongr; norm_num
  · cases b
    · exact_mod_cast seldom rule _ _ _ _ rule_ok _ (card_link Z) fun _ => by norm_num
    · refine (seldom rule _ _ _ _ rule_ok _ (card_link Z) fun _ => by norm_num).trans ?_
      gcongr; norm_num

theorem read_well : (program Z pick).Fair ∧ Suffices (profile Z pick) (1 / 2 ^ 260) := by
  obtain ⟨a, s, b, c⟩ := Proof.followed (G Z) (profile Z pick) _ (courses Z) _ (courses_short Z) fun x y h => by
    cases h; exact follows Z pick
  refine ⟨a 0 _ rfl, s, b.trans ?_, c⟩
  gcongr
  rw [Fintype.card_prod, Fintype.card_bool]
  exact le_trans (by gcongr; norm_num) Proof.stringFigures.2.2.1.le

/-- **The program meets all rules.** -/
theorem profile_ok : (profile Z pick).Ok (matching Z pick) := rules_ok Z pick _ _ (read_well Z pick).1

/-- **All streams of the hash but a share `2⁻²⁶⁰` hold enough strings.** -/
theorem suffices' : Suffices (profile Z pick) (1 / 2 ^ 260) := (read_well Z pick).2

end SeedEngine.Specified.Witness.Size

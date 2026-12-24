import MoulinCores.Statement.Vault
import MoulinCores.Statement.Test
import SeedEngine.Statement.Sharing

/-! # Serac: the programs for nonces and kits, on values

Section 2 of proofs/serac.md makes nonces and kits by gates on shared bits. This file writes these gates on values, with no
shares and no parties. A *wire* is a function of the source bits. A *gate* keeps a sum of products of two earlier wires, and sums of wires
cost nothing. The claims say that the written wires are such gates, in the written order and number, and that uniform sources with true
replies give what `Vault.answer` draws, apart from all that opens. The replies of kept places under masks of their own, the check and the
shares are the engine's, and are no part of these claims. -/
noncomputable section
namespace MoulinCores.Circuits
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
open scoped Pointwise

abbrev Bit := ZMod 2
/-- The number with these bits, low end first. -/
def number {n : ℕ} (b : Fin n → Bit) : ℕ := ∑ i, 2 ^ i.val * (b i).val
/-- Bit `i` of a number. -/
def bitAt (x i : ℕ) : Bit := (x / 2 ^ i : ℕ)
/-- Bits, filled with zeros. -/
def pad {n : ℕ} (b : Fin n → Bit) (i : ℕ) : Bit := if h : i < n then b ⟨i, h⟩ else 0

/-! ## Gates -/
section Gates
variable {Ω : Type}
/-- A sum of wires and a constant. -/
def Linear (W : Set (Ω → Bit)) (g : Ω → Bit) : Prop := g ∈ Submodule.span Bit (insert 1 W)
/-- Each wire of the list is a sum of products of two among the wires `W`, the earlier wires of the list and the constant 1. -/
def Kept (W : Set (Ω → Bit)) : List (Ω → Bit) → Prop
  | [] => True
  | g :: l => g ∈ Submodule.span Bit (insert 1 W * insert 1 W) ∧ Kept (insert g W) l
/-- The products of two or more of `a` bits, the shorter ones first. -/
def products {a : ℕ} (b : Ω → Fin a → Bit) : List (Ω → Bit) :=
  (List.range (a - 1)).flatMap fun c => (powersetCard (c + 2) univ).toList.map fun S ω => ∏ i ∈ S, b ω i
end Gates
/-- The carries of a comparison: the low `i` bits of `u` are a smaller number than those of `K`. -/
def below (u K : ℕ → Bit) : ℕ → Bit | 0 => 0 | i + 1 => below u K i + (u i + K i) * (K i + below u K i)
/-- The carries of an addition. -/
def carry (x y : ℕ → Bit) : ℕ → Bit | 0 => 0 | i + 1 => x i * y i + (x i + y i) * carry x y i
/-- The bits of a sum. -/
def plus (x y : ℕ → Bit) (i : ℕ) : Bit := x i + y i + carry x y i

/-! ## An alias table on bits -/
/-- Thresholds of `t` bits and aliases. A cell that is always kept is its own alias. -/
structure Table (n t : ℕ) where (keep : Fin (n + 1) → Fin (2 ^ t)) (other : Fin (n + 1) → Fin (n + 1))
/-- The index bits and the bits that are compared. -/
abbrev Pick (a t : ℕ) := (Fin a → Bit) × (Fin t → Bit)
namespace Table
variable {n t a : ℕ} (T : Table n t)
def Draws (w : Fin (n + 1) → ℕ) : Prop := aliasDraw t (T.keep ·) T.other = byMass w
/-- The carries of the comparison with the threshold of the cell. -/
def carries (ω : Pick a t) : ℕ → Bit := below (pad ω.2) (bitAt (T.keep (.ofNat _ (number ω.1))))
/-- The bits of the cell if the last carry is 1, and else those of its alias. -/
def chosen (ω : Pick a t) (i : Fin a) : Bit :=
  let other := bitAt (T.other (.ofNat _ (number ω.1))) i
  other + T.carries ω t * (ω.1 i + other)
/-- The gates: products of the index bits, carries, and the chosen bits plus a bit `s`. -/
def gates {Ω : Type} (π : Ω → Pick a t) (s : Ω → Bit) : List (Ω → Bit) := products (fun ω => (π ω).1) ++
  (List.range t).map (fun i ω => T.carries (π ω) (i + 1)) ++ (List.finRange a).map fun i ω => T.chosen (π ω) i + s ω
end Table

/-! ## Lifted bits -/
/-- The square that opens. -/
def square {R : Type} [Ring R] (ϱ : R) : R := ϱ ^ 2 + ϱ
/-- The even root of a reply, or 0. -/
def root {n : ℕ} (θ : ZMod (2 ^ (n + 1))) : ZMod (2 ^ (n + 1)) := if h : ∃ r, parity r = 0 ∧ square r = θ then h.choose else 0
/-- The lifted bit of a drawn `ϱ`, on the reply `θ` to its square. -/
def lifted {n : ℕ} (ϱ θ : ZMod (2 ^ (n + 1))) : ZMod (2 ^ (n + 1)) := (ϱ - root θ) * Ring.inverse (-1 - 2 * root θ)
/-- One drawn value modulo `2^(n + 1 - i)` for each bit `i` of a number modulo `2^(n + 1)`. -/
abbrev Roots (n m : ℕ) := (i : Fin m) → ZMod (2 ^ (n - i.val + 1))
/-- `∑ 2^i v_i` modulo `2^(n + 1)`. A value modulo `2^(n + 1 - i)` is read only times `2^i`. -/
def weighed {n m : ℕ} (v : Roots n m) : ZMod (2 ^ (n + 1)) := ∑ i, 2 ^ i.val * ((v i).val : ZMod (2 ^ (n + 1)))

/-! ## A nonce -/
/-- The sources of one place: 65 bits, five values whose parities mask the bits `m_i ⊕ s`, and one whose parity is the sign `s`. -/
abbrev PlaceSources := Pick 5 60 × Roots 16 5 × Short
/-- What opens at one place: six squares, and the replies at the five bits. -/
abbrev PlaceShown := Roots 16 5 × Short × (Fin 5 → Bit)
variable (T : Table 31 60)
/-- The true replies. -/
def placeShown (ω : PlaceSources) : PlaceShown :=
  (fun i => square (ω.2.1 i), square ω.2.2, fun i => T.chosen ω.1 i + parity (n := 16) ω.2.2 - parity (ω.2.1 i))
/-- The wire `x = ∑ 2^i (m_i ⊕ s) - 31 s` modulo `2^17`, on the replies `y`. -/
def placeValue (ω : PlaceSources) (y : PlaceShown) : Short :=
  weighed (n := 16) (fun i => (y.2.2 i).val + (1 - 2 * (y.2.2 i).val) * lifted (ω.2.1 i) (y.1 i)) - 31 * lifted (n := 16) ω.2.2 y.2.1
/-- Squares of uniform values and uniform bits. -/
def placeNoise : PMF PlaceShown := do
  let ϱ ← unif (Roots 16 5); let s ← unif Short
  pure (fun i => square (ϱ i), square s, ← unif (Fin 5 → Bit))
/-- `e_u = u - r`, from the wires `x` and the pieces of `r`. -/
def opening (s₁ : Vec 5 ℤ) (x : Vec 5 Short) (known : Pieces (Fin 256 → Short)) (hidden : Fin 256 → Short) : Fin 256 → Short :=
  ∑ l, mul (elt x l) (conj (elt (fun i => (s₁ i : Short)) l)) - ∑ U, known U - hidden
/-- The run of the program on true replies: the nonce as the vault holds it, and what opens at the places. -/
def nonceRun (s₁ : Vec 5 ℤ) (known : Pieces (Fin 256 → Short)) : PMF (Nonce × Vec 5 PlaceShown) := do
  let ω ← unif (Vec 5 PlaceSources); let r ← unif (Fin 256 → Short)
  let x i := placeValue (ω i) (placeShown T (ω i))
  pure (⟨⟨known, opening s₁ x known r⟩, fun i => (x i).valMinAbs, r⟩, fun i => placeShown T (ω i))

/-! ## A coin and a kit -/
/-- The sources of a coin: 51 bits for each digit, and 47 for the top bit. -/
abbrev CoinSources := (Fin 10 → Pick 4 47) × (Fin 47 → Bit)
variable (k : ℕ) (D : Fin 10 → Table 15 47)
/-- The carries of the comparison that gives the top bit. -/
def topCarries (ω : CoinSources) : ℕ → Bit := below (pad ω.2) (bitAt (topMasses k 1))
/-- Bit `j` of the ten digits. -/
def digitBit (ω : CoinSources) (j : ℕ) : Bit :=
  if h : j < 40 then (D ⟨j / 4, by omega⟩).chosen (ω.1 ⟨j / 4, by omega⟩) ⟨j % 4, by omega⟩ else 0
/-- The bits of `E`. -/
def coinBit (ω : CoinSources) (j : ℕ) : Bit :=
  if j < 29 then digitBit D ω j else if j < 40 then digitBit D ω j * (1 + topCarries k ω 47) else if j = 40 then topCarries k ω 47 else 0
/-- The source bits of the gates of a kit: the `β_i` and those of the coin. -/
abbrev KitBits := (Fin 41 → Bit) × CoinSources
/-- The bits of `ϱ`, from the public reply `e` and the `β_i`. -/
def maskBit (e : ℕ) (ω : KitBits) : ℕ → Bit := plus (bitAt e) (pad ω.1)
/-- The top six bits of `o = ϱ + E` modulo `2^41`. -/
def topSix (e : ℕ) (ω : KitBits) (i : Fin 6) : Bit := plus (maskBit e ω) (coinBit k D ω.2) (35 + i)
/-- The cell bits. -/
def cellBit (e : ℕ) (ω : KitBits) (c : Fin 64) : Bit := ∏ i, (topSix k D e ω i + bitAt c i + 1)
/-- The gates: ten digits, the top bit, the clearing, two adders and the products of the top six bits. -/
def kitGates (e : ℕ) : List (KitBits → Bit) :=
  (List.finRange 10).flatMap (fun d => (D d).gates (fun ω => ω.2.1 d) 0) ++ (List.range 47).map (fun i ω => topCarries k ω.2 (i + 1)) ++
  (List.range 11).map (fun j ω => coinBit k D ω.2 (29 + j)) ++ (List.range 40).map (fun i ω => carry (bitAt e) (pad ω.1) (i + 1)) ++
  (List.range 40).map (fun i ω => carry (maskBit e ω) (coinBit k D ω.2) (i + 1)) ++ products (topSix k D e)
/-- `ϱ - ∑ 2^i β_i`, on the replies `θ` to the squares. -/
def difference (ϱ : ZMod (2 ^ 41)) (β θ : Roots 40 41) : ZMod (2 ^ 41) := ϱ - weighed (n := 40) fun i => lifted (β i) (θ i)
/-- The run of the program on true replies: the kit as the vault holds it, the cell bits, and what opens. -/
def kitRun (known : Pieces Fp) : PMF (Kit × (Fin 64 → Bit) × Roots 40 41 × ZMod (2 ^ 41)) := do
  let hidden ← unif Fp; let β ← unif (Roots 40 41); let ω ← unif CoinSources
  let e := difference (∑ U, down (known U) + down hidden : ℕ) β fun i => square (β i)
  pure (⟨known, hidden, number fun j : Fin 41 => coinBit k D ω j⟩, cellBit k D e.val (fun i => parity (β i), ω), fun i => square (β i), e)

/-! ## The claims -/
/-- **Tables with thresholds of 60 and 47 bits exist.** -/
def Tables : Prop := (∃ T : Table 31 60, T.Draws magnitudes) ∧ ∀ k, Scale k → ∃ D : Fin 10 → Table 15 47, ∀ i, (D i).Draws (digitMasses k i)

/-- **The gates of a nonce.** On 65 bits and the sign, 91 gates give the five bits `m_i ⊕ s`, which are the last five. -/
def NonceGates : Prop := ∀ T : Table 31 60, let gates := T.gates (Ω := Pick 5 60 × Bit) (·.1) (·.2)
  Kept (Set.range (fun i ω => ω.1.1 i) ∪ Set.range (fun i ω => ω.1.2 i) ∪ {(·.2)}) gates ∧ gates.length = 91
/-- **The gates of a kit.** For each reply, 815 gates make the 64 cell bits sums of wires. -/
def KitGates : Prop := ∀ (k : ℕ) (D : Fin 10 → Table 15 47) (e : ℕ),
  let S : Set (KitBits → Bit) := Set.range (fun i ω => ω.1 i) ∪ Set.range (fun x : Fin 10 × Fin 4 => fun ω => (ω.2.1 x.1).1 x.2) ∪
    Set.range (fun x : Fin 10 × Fin 47 => fun ω => (ω.2.1 x.1).2 x.2) ∪ Set.range fun i ω => ω.2.2 i
  Kept S (kitGates k D e) ∧ (kitGates k D e).length = 815 ∧ ∀ c, Linear (S ∪ {g | g ∈ kitGates k D e}) (cellBit k D e · c)

/-- **A nonce is drawn as in the vault,** apart from squares and replies, which read no secret. -/
def NonceLaw : Prop := ∀ (T : Table 31 60) (p : Profile) (key : Key) (V : Vault p) (n : Name) (known : Pieces (Fin 256 → Short)),
  T.Draws magnitudes → (nonceRun T key.2.1 known).map (fun r => ((r.1.reply, { V with nonces := update V.nonces n r.1 }), r.2)) =
    (do pure (← Vault.answer key (.nonce n known) V, ← each _ fun _ => placeNoise) : PMF _)
/-- **A kit is drawn as in the vault,** apart from squares and a uniform difference, and the cell bit at `Kit.cell` alone is 1. -/
def KitLaw : Prop := ∀ (D : Fin 10 → Table 15 47) (p : Profile) (key : Key) (V : Vault p) (κ : Name) (known : Pieces Fp), Scale p.k →
  (∀ i, (D i).Draws (digitMasses p.k i)) →
  (kitRun p.k D known).map (fun r => (((), { V with kits := update V.kits κ r.1 }), r.2.2)) =
    (do pure (← Vault.answer key (.kit κ known) V, ← (fun β i => square (β i)) <$> unif (Roots 40 41), ← unif (ZMod (2 ^ 41))) : PMF _) ∧
  ∀ r ∈ (kitRun p.k D known).support, ∀ c, r.2.1 c = if c.val = r.1.cell then 1 else 0

/-- **The covered places, on any replies.** The value `e_u` is uniform for all wires `x`. The difference is uniform beside the squares, under
any replies that read the squares. With the squares fixed, its bit `i` flips with the parity of `β_i`, given the lower parities. -/
def Covered : Prop :=
  (∀ s₁ x known, opening s₁ x known <$> unif (Fin 256 → Short) = unif (Fin 256 → Short)) ∧
  (∀ (ϱ : ZMod (2 ^ 41)) (θ : Roots 40 41 → Roots 40 41), let sq (β : Roots 40 41) : Roots 40 41 := fun i => square (β i)
    (fun β => (sq β, difference ϱ β (θ (sq β)))) <$> unif (Roots 40 41) =
      (do pure (← sq <$> unif (Roots 40 41), ← unif (ZMod (2 ^ 41))) : PMF _)) ∧
  ∀ ϱ (β β' θ : Roots 40 41) (i : Fin 41), (∀ j, square (β j) = square (β' j)) → (∀ j < i, parity (β j) = parity (β' j)) →
    (bitAt (difference ϱ β θ).val i = bitAt (difference ϱ β' θ).val i ↔ parity (β i) = parity (β' i))

end MoulinCores.Circuits

import SeedEngine.Specified.Witness.SizeHash
import SeedEngine.Witness.Figures
/-! # Coins from the streams of the hash, for any engine with two moduli

Each answer of the hash holds two lists of 2^35 pages. A program reads all its coins and weights from them, entry by entry, with the
samplers of the specification. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Finset Function Classical Common
open SeedEngine SeedEngine.Specified SeedEngine.Specified.Witness.Size
open SeedEngine.Witness (both Digest)

/-- The pages under the two keys of a first coin. -/
abbrev Tail := Fin 2 → Fin (2 ^ 35) → Page

/-- The hash, with 64 fresh bytes for a salt. A salt hashes two names and the party beside them. -/
@[reducible] def hashing (E : Setting) (join : Tail ≃ E.Tail) : Hashing E where
  Page := Page
  No := Fin (2 ^ 128)
  first := ⟨2, fun _ => 2 ^ 35, fun _ => Fin.castLEEmb (by norm_num)⟩
  join := join
  Fresh := Fin 64 → Fin 256
  Beside := Digest × Digest × E.H
set_option exponentiation.threshold 600 in
theorem card_fresh : Fintype.card (Fin 64 → Fin 256) = 2 ^ 512 :=
  Fintype.card_fun.trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)

/-- Elements of the check rings, residues and exponents as lists of entries, and bounds on the number of coins. -/
structure Codes (E : Setting) where
  ring : (c : E.Rg) → Turned (E.ring c).Λ
  res : (m : E.Mod) → Turned (E.Res m)
  star : Turned (ZMod E.star)
  home : E.Mod → Fin 2
  join : Tail ≃ E.Tail
  entries : (∀ c, Fintype.card (ring c).ι ≤ 26) ∧ (∀ m, Fintype.card (res m).ι ≤ 1) ∧ Fintype.card star.ι ≤ 1
  sizes : Fintype.card E.Rg ≤ 3 ∧ Fintype.card E.A ≤ 2 ^ 32 ∧ Fintype.card E.B ≤ 1 ∧ Fintype.card E.Sums ≤ 29 ∧
    ∀ m, Fintype.card (E.Tie m) ≤ 2 ^ 32

/-- A residue modulo q or 1021 is one entry. -/
def residueEq : (m : Bool) → ZMod (rule (resItem m)).m ≃ ZMod (both.modulus m).p
  | true => .refl _
  | false => .refl _
@[reducible, inherit_doc residueEq] def residueCode (m : Bool) : Turned (ZMod (both.modulus m).p) := .one (resItem m) (residueEq m)
/-- An element of the field for bits is one entry of 32 bytes. -/
@[reducible] def twoCode : Turned (GaloisField 2 256) := .one .element (digits.trans (coords 2 256))
/-- An element of the field of a modulus is 11 or 26 residues. -/
@[reducible] def oddCode (m : both.Mod) : Turned (GaloisField (both.modulus m).p (both.degree m)) :=
  .many (resItem m) (both.degree m) ((Equiv.piCongrRight fun _ => residueEq m).trans (coords _ _))
theorem odd_le (m : both.Mod) : Fintype.card (oddCode m).ι ≤ 26 := (Fintype.card_fin _).trans_le (by cases m <;> decide)

namespace Codes
variable {E : Setting} (K : Codes E)
/-- The coins of a round. -/
@[reducible] def coinCode : Turned E.Coins := .pi fun c => ((Coded.pi fun _ => K.ring c).prod (.pi fun _ => K.ring c)).prod (K.ring c)
/-- The weights and exponents of the link. -/
@[reducible] def linkCode : Turned E.Expansion := (Coded.pi fun t : E.Sums => .pi fun _ => K.res t.1).prod (.pi fun _ => K.star)
/-- The weights of each modulus stand under a key of their own. -/
def linkHome : K.linkCode.ι → Fin 2
  | .inl x => K.home x.1.1
  | .inr _ => 0
/-- The bytes under each of the two keys, and all bytes as one list. -/
def twoParts : E.Tail ≃ (Fin 2 → Fin (2 ^ 35 * 1088) → Fin 256) := K.join.symm.trans (Equiv.piCongrRight fun _ => flat)
@[inherit_doc twoParts] def onePart : E.Tail ≃ (Fin 1 → Fin (2 * (2 ^ 35 * 1088)) → Fin 256) :=
  K.twoParts.trans (flat.trans (Equiv.funUnique _ _).symm)
/-- The exponents stand first in the stream of the second coin. -/
def exponents : List K.linkCode.ι := (univ : Finset ((_ : E.Sums) × K.star.ι)).toList.map .inr
/-- The three courses: for rounds, and for the two opened coins. -/
def courses : Option Bool → Course E.Tail
  | none => course rule K.coinCode 0 [] K.onePart
  | some false => course rule K.linkCode K.linkHome [] K.twoParts
  | some true => course rule K.linkCode 0 K.exponents K.onePart
/-- The coins of a round, and the expansions. -/
def coins (_ : ℕ) : E.Coins × E.Tail → E.Coins := (K.courses none).read (decode rule K.coinCode (n := 1) 0 [])
@[inherit_doc coins] def expand : Bool → E.Expansion × E.Tail → E.Expansion
  | false => (K.courses (some false)).read (decode rule K.linkCode K.linkHome [])
  | true => (K.courses (some true)).read (decode rule K.linkCode (n := 1) 0 K.exponents)
/-- The program that names all rings for Verdict and reads its coins in this way. -/
@[reducible] def reread (P : E.Program) : E.Program := { P with rings := some univ, coins := K.coins, expand := K.expand }

theorem follows {P : E.Program} (c : P.coins = K.coins) (e : P.expand = K.expand) : Follows K.courses P :=
  ⟨fun _ => ⟨none, _, fits rule _ _ _ _ fun a => (rule_ok a).1, congrFun c _⟩, fun
    | false => ⟨some false, _, fits rule _ _ _ _ fun a => (rule_ok a).1, congrFun e _⟩
    | true => ⟨some true, _, fits rule _ _ _ _ fun a => (rule_ok a).1, congrFun e _⟩⟩
theorem follows_reread (P : E.Program) : Follows K.courses (K.reread P) ∧ (K.reread P).rings ≠ none := ⟨K.follows rfl rfl, nofun⟩
/-- No entry is a single bit. -/
def Wide : Prop := (∀ i, K.star.kind i ≠ .bit) ∧ (∀ m i, (K.res m).kind i ≠ .bit) ∧ ∀ c i, (K.ring c).kind i ≠ .bit
theorem rules (h : K.Wide) (i k) : ∀ d ∈ (K.courses i).rules k, d ∈ [Rule.belowQ, .belowP, .element, .exponent] := by
  obtain ⟨star, res, ring⟩ := h
  have one {a : Item} (h : a ≠ .bit) : rule a ∈ [Rule.belowQ, .belowP, .element, .exponent] := by
    cases a <;> first | exact absurd rfl h | simp
  have link (x : K.linkCode.ι) : K.linkCode.kind x ≠ .bit := by
    rcases x with x | x
    exacts [res _ _, star _]
  rcases i with _ | _ | _ <;> intro d hd <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
  · rcases x with ⟨c, (x | x) | x⟩ <;> exact one (ring _ _)
  all_goals exact one (link x)
theorem last_reread (P : E.Program) : (K.reread P).last = P.last := rfl
theorem card_pi {A X : Type} {m : A → ℕ} [Fintype X] {V : X → Type} (C : (x : X) → Coded m (V x)) {a b : ℕ}
    (h : ∀ x, Fintype.card (C x).ι ≤ a) (n : Fintype.card X ≤ b) : Fintype.card (Coded.pi C).ι ≤ b * a := by
  refine Fintype.card_sigma.trans_le ((sum_le_card_nsmul _ _ a fun x _ => h x).trans ?_)
  rw [card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ n
theorem card_prod {A V W : Type} {m : A → ℕ} (C : Coded m V) (D : Coded m W) {a b : ℕ} (h : Fintype.card C.ι ≤ a)
    (h' : Fintype.card D.ι ≤ b) : Fintype.card (C.prod D).ι ≤ a + b := Fintype.card_sum.trans_le (Nat.add_le_add h h')
theorem card_coins : Fintype.card K.coinCode.ι ≤ 2 ^ 39 :=
  (card_pi _ (fun c => card_prod _ _ (card_prod _ _ (card_pi _ (fun _ => K.entries.1 c) K.sizes.2.1)
    (card_pi _ (fun _ => K.entries.1 c) K.sizes.2.2.1)) (K.entries.1 c)) K.sizes.1).trans (by norm_num)
theorem card_link : Fintype.card K.linkCode.ι ≤ 2 ^ 39 :=
  (card_prod _ _ (card_pi _ (fun t => card_pi _ (fun _ => K.entries.2.1 t.1) (K.sizes.2.2.2.2 t.1)) K.sizes.2.2.2.1)
    (card_pi _ (fun _ => K.entries.2.2) K.sizes.2.2.2.1)).trans (by norm_num)
theorem courses_short (i) : (#{t | (K.courses i).Short t} : ℝ) ≤ 2 * (1 / 2 ^ 450) * Fintype.card E.Tail := by
  rcases i with _ | _ | _
  · refine (seldom rule _ _ _ _ rule_ok _ K.card_coins fun _ => by norm_num).trans ?_
    gcongr; norm_num
  · exact_mod_cast seldom rule _ _ _ _ rule_ok _ K.card_link fun _ => by norm_num
  · refine (seldom rule _ _ _ _ rule_ok _ K.card_link fun _ => by norm_num).trans ?_
    gcongr; norm_num
/-- Programs that follow the courses read uniform coins, and all streams but a share of 2^-260 hold enough strings. -/
theorem read_well (X : E.Profile) (h : ∀ x y, X.parse x = some y → Follows K.courses y.prog) :
    (∀ x y, X.parse x = some y → y.prog.Fair) ∧ Suffices X (1 / 2 ^ 260) := by
  obtain ⟨a, s, b, c⟩ := Proof.followed E X _ K.courses _ K.courses_short h
  refine ⟨a, s, b.trans ?_, c⟩
  gcongr
  rw [Fintype.card_option, Fintype.card_bool]
  exact le_trans (by gcongr; norm_num) Proof.stringFigures.2.2.1.le
theorem fair (P : E.Program) : (K.reread P).Fair := by
  have k {V : Type} [Fintype V] [Nonempty V] {c : Course E.Tail} {e} (f : c.Fits e) : (unif (V × E.Tail)).map (c.read e) = unif V :=
    Proof.even _ V c e f
  obtain ⟨a, b⟩ := K.follows (P := K.reread P) rfl rfl
  exact ⟨fun r => let ⟨_, _, f, e⟩ := a r; e ▸ k f, fun r => let ⟨_, _, f, e⟩ := b r; e ▸ k f⟩

variable [E.Chosen] {P : E.Program} {X : E.Profile}
/-- The rules on sizes and layouts stay. -/
theorem shape (h : P.Shape X) (used : X.used = univ) : (K.reread P).Shape X where
  preparers := h.preparers
  places := h.places
  depth := h.depth
  claims := h.claims
  outputs := h.outputs
  link := h.link
  dealers := h.dealers
  sides := h.sides
  wide := h.wide
  narrow := h.narrow
  rowed := h.rowed
  lines := h.lines
  blocks := h.blocks
  folds := h.folds
  packs := h.packs
  late := h.late
  rings R e := by
    cases e
    exact ⟨⟨.two, mem_univ _⟩, used.ge, fun _ _ => mem_univ _⟩
  fair := K.fair P
  short := h.short
  factors := h.factors
  unused := h.unused
  joins := h.joins
/-- The same for a program that keeps its own rings. -/
theorem shape_named (h : P.Shape X) : Setting.Program.Shape { P with coins := K.coins, expand := K.expand } X :=
  ⟨h.preparers, h.places, h.depth, h.claims, h.outputs, h.link, h.dealers, h.sides, h.wide, h.narrow, h.rowed, h.lines, h.blocks, h.folds,
    h.packs, h.late, h.rings, K.fair P, h.short, h.factors, h.unused, h.joins⟩
theorem separates_named (h : P.Separates) : Setting.Program.Separates { P with coins := K.coins, expand := K.expand } := h
theorem separates (h : P.Separates) : (K.reread P).Separates := h
end Codes

/-- The rule that writes the own entries of the round into a string that a party can read, unless they stand there. -/
def ownFill {E : Setting} (X : E.Profile) (write : E.Msg → E.Str) : E.Fill := fun P j r sent e =>
  (X.read P r e).elim e fun m =>
    let m' : E.Msg := fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x
    if m' = m then e else write m'
theorem ownFill_same {E : Setting} (X : E.Profile) (write : E.Msg → E.Str) {P j r sent e m} (k : X.read P r e = some m)
    (s : (fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x) = m) : ownFill X write P j r sent e = e := by
  rw [ownFill, k]
  exact if_pos s
theorem ownFill_reads {E : Setting} (X : E.Profile) (write : E.Msg → E.Str) (h : ∀ P r m, X.read P r (write m) = some m) (P j r sent e m)
    (k : X.read P r e = some m) : let m' : E.Msg := fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x
    X.read P r (ownFill X write P j r sent e) = some m' ∧ (m' = m → ownFill X write P j r sent e = e) := by
  refine ⟨?_, ownFill_same X write k⟩
  by_cases s : (fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x) = m
  · rw [ownFill_same X write k s, k, s]
  · rw [ownFill, k]
    exact (congrArg _ (if_neg s)).trans (h ..)
/-- On a string that was written, the rule gives the written string of the new message. -/
theorem ownFill_write {E : Setting} (X : E.Profile) (write : E.Msg → E.Str) (h : ∀ P r m, X.read P r (write m) = some m) (P j r sent m) :
    ownFill X write P j r sent (write m) = write fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x := by
  by_cases s : (fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x) = m
  · rw [ownFill_same X write (h ..) s, s]
  · rw [ownFill, h]
    exact if_neg s
/-- Numbers under the count of values stand for the values. -/
theorem number_read {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
    some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
end ExactSeeds.Joined.Specified.Witness

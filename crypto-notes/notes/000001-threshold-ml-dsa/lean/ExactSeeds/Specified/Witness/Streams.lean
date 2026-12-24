import ExactSeeds.Specified.Witness.Coins
import ExactSeeds.Joined.Witness.LongBlocks
import SeedEngine.Specified.Witness.SizeForms
/-! # Streams under keys in both forms, for any engine

The stream of a seed is a list of pages under some keys, or some lists of blocks. All other streams are strings of bytes. Each stream has 300
bits more than its values take, and it is read as one number modulo the count of values. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Finset Function Classical Common
open SeedEngine SeedEngine.Specified
open SeedEngine.Specified.Witness.Size (Page Block half half_even unif_any near_any)
open SeedEngine.Keyed (expanded)
open Joined.Witness.Blocks (Under read near_of_card seeded)
open GyreHelped.Links (Key Digest)

/-- The number of long streams under a label of a seed, and the pages or blocks in each. -/
structure Cut where
  (uses pages blocks : ℕ)
  le : uses ≤ 3 ∧ pages ≤ 2 ^ 128 ∧ blocks ≤ 2 ^ 22

namespace Cut
variable (z : Cut)
/-- The keys of pages, in the form with AES or with Keccak, under a label of a seed or another one. -/
@[reducible] def reach : (aes seed : Bool) → Reach (Fin (2 ^ 128))
  | false, true => ⟨z.uses, fun _ => z.pages, fun _ => Fin.castLEEmb z.le.2.1⟩
  | _, _ => ⟨0, Fin.elim0, nofun⟩
/-- The plain part. -/
@[reducible] def Plain (α : Type) [Fintype α] : (aes seed : Bool) → Type
  | false, true => Unit
  | true, true => Fin z.uses → Fin z.blocks → Block
  | _, false => Fin ((Nat.clog 2 (Fintype.card α) + 300) / 8 + 1) → Fin 256
variable {α : Type} [Fintype α]
instance : (aes seed : Bool) → Fintype (z.Plain α aes seed)
  | false, true | true, true | false, false | true, false => inferInstance
instance : (aes seed : Bool) → Nonempty (z.Plain α aes seed)
  | false, true | true, true | false, false | true, false => inferInstance
theorem keys_le (aes seed) : (z.reach aes seed).keys ≤ 3 := by
  cases aes <;> cases seed <;> first | exact z.le.1 | exact Nat.zero_le _
theorem seed_of_keys {aes seed} (h : (z.reach aes seed).keys ≠ 0) : seed = true := by
  cases aes <;> cases seed <;> first | rfl | exact absurd rfl h
theorem pages_le (aes seed) : ∑ k, (z.reach aes seed).count k ≤ z.uses * z.pages := by
  cases aes <;> cases seed <;> simp
/-- The streams have room for values of a bits. -/
def Holds (a : ℕ) : Prop := a + 300 ≤ 8704 * (z.pages * z.uses) ∧ a + 300 ≤ 128 * (z.blocks * z.uses)
theorem card_bytes (n : ℕ) : Fintype.card (Fin n → Fin 256) = 2 ^ (8 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; norm_num
variable (α) in
/-- The value in a stream. -/
def value [Nonempty α] (aes seed : Bool) : (z.reach aes seed).Pages Page × z.Plain α aes seed → α := read
theorem near [Nonempty α] (aes seed : Bool) (h : seed → ∃ a, Under α a ∧ z.Holds a) :
    statDist ((unif ((z.reach aes seed).Pages Page × z.Plain α aes seed)).map (z.value α aes seed)) (unif α) ≤ 1 / 2 ^ 300 := by
  refine near_of_card ?_
  have up {a n : ℕ} (k : Fintype.card α ≤ 2 ^ a) (le : a + 300 ≤ n) : Fintype.card α * 2 ^ 300 ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ k).trans ((pow_add ..).symm.trans_le (Nat.pow_le_pow_right two_pos le))
  have none : Fintype.card ((⟨0, Fin.elim0, nofun⟩ : Reach (Fin (2 ^ 128))).Pages Page) = 1 := Fintype.card_unique
  rw [Fintype.card_prod]
  cases seed
  · have : Fintype.card α * 2 ^ 300 ≤ 1 * Fintype.card (Fin ((Nat.clog 2 (Fintype.card α) + 300) / 8 + 1) → Fin 256) := by
      rw [card_bytes, one_mul]
      exact up (Nat.le_pow_clog one_lt_two _) (by omega)
    cases aes <;> exact this.trans_eq (congrArg₂ (· * ·) none.symm (Fintype.card_congr (.refl _)))
  · obtain ⟨a, k, le⟩ := h rfl
    have k' := Nat.card_eq_fintype_card (α := α) ▸ k.le
    have many (n w : ℕ) : Fintype.card (Fin z.uses → Fin n → Fin w → Fin 256) = 2 ^ (8 * w * (n * z.uses)) := by
      rw [Fintype.card_fun, Fintype.card_fun, card_bytes, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    cases aes
    · exact (up k' le.1).trans_eq ((many z.pages 1088).symm.trans ((mul_one _).symm.trans
        (congrArg₂ (· * ·) (Fintype.card_congr (.refl _)) Fintype.card_unit.symm)))
    · exact (up k' le.2).trans_eq ((many z.blocks 16).symm.trans ((one_mul _).symm.trans
        (congrArg₂ (· * ·) none.symm (Fintype.card_congr (.refl _)))))
end Cut

section Streams
variable (E : Setting) [E.Chosen] (join : Tail ≃ E.Tail) (aes : Bool) (z z' : Cut) {O : Type} [Fintype O] (V : O → Type)
  [∀ o, Fintype (V o)] (long : O → Bool)
/-- The streams under keys of 32 bytes, with labels of other steps for the values V. -/
@[reducible] def streams : Streaming (hashing E join) where
  Key := Key
  Other := O
  reach | .inl u => z.reach aes (seeded u) | .inr o => z'.reach aes (long o)
  Plain | .inl u => z.Plain u.Ans aes (seeded u) | .inr o => z'.Plain (V o) aes (long o)
  plain | .inl _ | .inr _ => inferInstance
  plain' | .inl _ | .inr _ => inferInstance
  read _ u := z.value u.Ans aes (seeded u)
  seeds u h := by
    have := z.seed_of_keys h
    cases u <;> first | exact ⟨_, _, rfl⟩ | cases this
theorem streams_most (l) : ((streams E join aes z z' V long).reach l).keys ≤ 3 := by
  cases l <;> exact Cut.keys_le ..
theorem streams_near {a : ℕ} (h : ∀ n U, Under (Setting.Use.Ans E (.seed n U)) a) (room : z.Holds a) (P : E.Program) (u : E.Use) :
    statDist ((unif ((streams E join aes z z' V long).long.Raw u)).map ((streams E join aes z z' V long).read P u)) (unif u.Ans) ≤
      1 / 2 ^ 300 :=
  near_any (z.near aes (seeded u) fun k => by cases u <;> first | exact ⟨a, h .., room⟩ | cases k)
end Streams

/-! ## Labels by use -/

/-- How an answer splits by use: not at all, into keys of pages, or into lists of blocks. -/
inductive Parting (A : Type) : Type 1
  | whole (fin : Fintype A) (some : Nonempty A)
  | keys (z : Cut) (D : Type) (fin : Fintype D) (some : Nonempty D) (e : (Fin z.uses → D) ≃ A)
  | blocks (z : Cut) (e : (Fin z.uses → Fin z.blocks → Block) ≃ A)

namespace Parting
variable {A A' : Type}
@[reducible] def count : Parting A → ℕ
  | whole .. => 1
  | keys z .. | blocks z _ => z.uses
@[reducible] def Part : Parting A → Type
  | whole .. => A
  | keys _ D .. => D
  | blocks z _ => Fin z.blocks → Block
/-- At a list of blocks the keyed function gives 64 bytes. -/
@[reducible] def Given : Parting A → Type
  | blocks .. => Digest
  | s => s.Part
def Long : Parting A → Prop
  | blocks .. => True
  | _ => False
instance partFin : (s : Parting A) → Fintype s.Part
  | whole f _ | keys _ _ f .. => f
  | blocks .. => inferInstance
instance partSome : (s : Parting A) → Nonempty s.Part
  | whole _ f | keys _ _ _ f _ => f
  | blocks .. => inferInstance
instance givenFin : (s : Parting A) → Fintype s.Given
  | whole f _ | keys _ _ f .. => f
  | blocks .. => (inferInstance : Fintype Digest)
instance givenSome : (s : Parting A) → Nonempty s.Given
  | whole _ f | keys _ _ _ f _ => f
  | blocks .. => (inferInstance : Nonempty Digest)
def join : (s : Parting A) → (Fin s.count → s.Part) ≃ A
  | whole .. => Equiv.funUnique _ _
  | keys _ _ _ _ e | blocks _ e => e
theorem count_le : (s : Parting A) → s.count ≤ 3
  | whole .. => (by decide : 1 ≤ 3)
  | keys z .. | blocks z _ => z.le.1
def len : Parting A → ℕ
  | blocks z _ => z.blocks
  | _ => 0
theorem len_le : (s : Parting A) → s.len ≤ 2 ^ 22
  | blocks z _ => z.le.2.2
  | whole .. | keys .. => Nat.zero_le _
/-- The counters are the numbers of the blocks. -/
def counter (n : ℕ) (h : n ≤ 2 ^ 22) : Fin n ↪ Block := (Fin.castLEEmb (h.trans (by norm_num : 2 ^ 22 ≤ 256 ^ 16))).trans
  (finFunctionFinEquiv (m := 256) (n := 16)).symm.toEmbedding
def rows : (s : Parting A) → s.Long → (Fin s.len → Block) ≃ s.Part
  | blocks .., _ => .refl _
  | whole .., h | keys .., h => h.elim
variable (enc : Key → Equiv.Perm Block)
/-- Counter mode under the first 32 bytes, or the identity. -/
def gen : (s : Parting A) → s.Given → s.Part
  | blocks z _ => fun d i => enc (half d) (counter _ z.le.2.2 i)
  | whole .. | keys .. => id
theorem gen_plain : (s : Parting A) → ¬ s.Long → (unif s.Given).map (s.gen enc) = unif s.Part
  | blocks .., h => absurd trivial h
  | whole .., _ | keys .., _ => (PMF.map_id _).trans unif_any
theorem gen_long : (s : Parting A) → (h : s.Long) →
    (unif s.Given).map (s.gen enc) = (unif Key).map fun k => s.rows h fun i => enc k (counter _ s.len_le i)
  | blocks .., _ => by rw [← half_even, PMF.map_comp]; rfl
  | whole .., h | keys .., h => h.elim
/-- Between two generators a part is still as given, if the second one makes it long, or else it is whole. -/
@[reducible] def Half (s : Parting A) : Bool → Type
  | true => s.Given
  | false => s.Part
instance halfFin (s : Parting A) : (b : Bool) → Fintype (s.Half b)
  | true => s.givenFin
  | false => s.partFin
instance halfSome (s : Parting A) : (b : Bool) → Nonempty (s.Half b)
  | true => s.givenSome
  | false => s.partSome
/-- The two generators. -/
def early (s : Parting A) : (b : Bool) → s.Given → s.Half b
  | true => id
  | false => s.gen enc
@[inherit_doc early] def late (s : Parting A) : (b : Bool) → s.Half b → s.Part
  | true => s.gen enc
  | false => id
theorem early_plain (s : Parting A) : (b : Bool) → ¬ (s.Long ∧ b = false) → (unif s.Given).map (s.early enc b) = unif (s.Half b)
  | true, _ => (PMF.map_id _).trans unif_any
  | false, h => (s.gen_plain enc fun k => h ⟨k, rfl⟩).trans unif_any
theorem late_plain (s : Parting A) : (b : Bool) → ¬ (s.Long ∧ b = true) → (unif (s.Half b)).map (s.late enc b) = unif s.Part
  | true, h => (congrArg (PMF.map _) unif_any).trans (s.gen_plain enc fun k => h ⟨k, rfl⟩)
  | false, _ => (PMF.map_id _).trans unif_any
/-- The blocks of a part that the first generator makes long. -/
def earlyRows (s : Parting A) : (b : Bool) → s.Long ∧ b = false → (Fin s.len → Block) ≃ s.Half b
  | false, h => s.rows h.1
  | true, h => nomatch h.2
theorem early_long (s : Parting A) : (b : Bool) → (h : s.Long ∧ b = false) →
    (unif s.Given).map (s.early enc b) = (unif Key).map fun k => s.earlyRows b h fun i => enc k (counter _ s.len_le i)
  | false, h => s.gen_long enc h.1
  | true, h => nomatch h.2
theorem late_long (s : Parting A) : (b : Bool) → (h : s.Long ∧ b = true) →
    (unif (s.Half b)).map (s.late enc b) = (unif Key).map fun k => s.rows h.1 fun i => enc k (counter _ s.len_le i)
  | true, h => (congrArg (PMF.map _) unif_any).trans (s.gen_long enc h.1)
  | false, h => nomatch h.2
/-- The same split for another type. -/
def map (e : A ≃ A') : Parting A → Parting A'
  | whole f s => whole (@Fintype.ofEquiv _ _ f e) (s.map e)
  | keys z D f s j => keys z D f s (j.trans e)
  | blocks z j => blocks z (j.trans e)
theorem long_map (e : A ≃ A') : (s : Parting A) → ((s.map e).Long ↔ s.Long)
  | whole .. | keys .. | blocks .. => .rfl
theorem len_map (e : A ≃ A') : (s : Parting A) → (s.map e).len = s.len
  | whole .. | keys .. | blocks .. => rfl
theorem count_map (e : A ≃ A') : (s : Parting A) → (s.map e).count = s.count
  | whole .. | keys .. | blocks .. => rfl
end Parting

/-- The split of the answer under a label. -/
def Cut.split (z : Cut) (D α : Type) [Fintype D] [Nonempty D] [Fintype α] :
    (aes seed : Bool) → Parting ((Fin (z.reach aes seed).keys → D) × z.Plain α aes seed)
  | false, true => .keys z D inferInstance inferInstance (Equiv.prodUnique _ _).symm
  | true, true => .blocks z (Equiv.uniqueProd _ _).symm
  | false, false | true, false => .whole inferInstance inferInstance
theorem Cut.split_long (z : Cut) (D α : Type) [Fintype D] [Nonempty D] [Fintype α] (aes seed : Bool) :
    (z.split D α aes seed).Long ↔ aes ∧ seed := by
  cases aes <;> cases seed <;> simp [Cut.split, Parting.Long]
theorem Cut.split_count (z : Cut) (D α : Type) [Fintype D] [Nonempty D] [Fintype α] (aes : Bool) :
    (z.split D α aes true).count = z.uses := by
  cases aes <;> rfl

/-- The form for a split of each label, for any cipher and any function on parts. -/
def form {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} (P : Setup.Setting) (split : (l : S.short.Label) → Parting (S.short.Ans l))
    (seeds : ∀ l, (split l).Long → S.OfSeed l) (blocks : ℕ) (len : ∀ l, (split l).Long → (split l).len ≤ blocks)
    (enc : Key → Equiv.Perm Block) (F₀ : S.short.Key → (b : (P.Dg × S.short.Label) × Fin 3) → (split b.1.2).Given) : Form S P where
  π := {
    B := (P.Dg × S.short.Label) × Fin 3
    Z b := (split b.1.2).Part
    count z := (split z.2).count
    part z i := (z, i.castLE (split z.2).count_le)
    apart := by
      rintro ⟨z, i⟩ ⟨z', i'⟩ h
      obtain ⟨rfl, k⟩ := Prod.mk.inj h
      exact congrArg _ (Fin.castLE_injective _ k)
    join z := (split z.2).join }
  Y₀ b := (split b.1.2).Given
  F₀ := F₀
  gen b := (split b.1.2).gen enc
  long b := (split b.1.2).Long
  Blk := Block
  κ := Key
  enc := enc
  counter := ⟨fun l => (split l.1.1.2).len, fun l => Parting.counter _ (split l.1.1.2).len_le, fun l => (split l.1.1.2).rows l.2⟩
  parts := 3
  blocks := blocks
  seeds z _ := seeds z.2
  count z := (split z.2).count_le
  len l := len _ l.2
  plain b := (split b.1.2).gen_plain enc
  cipher l := (split l.1.1.2).gen_long enc l.2
end ExactSeeds.Joined.Specified.Witness

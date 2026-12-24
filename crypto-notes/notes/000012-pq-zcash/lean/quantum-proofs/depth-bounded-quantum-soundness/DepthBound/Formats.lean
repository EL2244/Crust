import DepthBound.Game
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List
/-! Formats and oracle proofs that meet the hypotheses. -/
open Finset Classical
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ}

/-- The inputs of Section A.2: a position, one slot for each of its children, and a symbol. -/
def Format.Input (F : Format Pos X Sym Dg Y h R) : Type :=
  Σ a : Pos, ({b // b ≠ F.root ∧ F.par b = a} → Dg) × Sym
instance [Fintype Pos] [Fintype Dg] [Fintype Sym] (F : Format Pos X Sym Dg Y h R) : Fintype F.Input := by
  unfold Format.Input; infer_instance
/-- The tree of F with these inputs. -/
def Format.tagged (F : Format Pos X Sym Dg Y h R) (d0 : Dg) : Format Pos F.Input Sym Dg Y h R :=
  { F with
    pos := fun x => x.1
    slot := fun x b => if k : b ≠ F.root ∧ F.par b = x.1 then x.2.1 ⟨b, k⟩ else d0
    dat := fun x => x.2.2 }

abbrev Bits (w : ℕ) := Fin w → ZMod 2
/-- The first σ bits. -/
def first {σ w : ℕ} (k : σ ≤ w) (y : Bits w) : Bits σ := fun i => y (Fin.castLE k i)
theorem first_card {σ w : ℕ} (k : σ ≤ w) (v : Bits σ) :
    ((univ.filter fun y => first k y = v).card : ℝ) = 1 / 2 ^ σ * Fintype.card (Bits w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le k
  have : (univ.filter fun y : Bits (σ + d) => first k y = v) = univ.image (Fin.append v : Bits d → _) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl
      exact ⟨fun i => y (Fin.natAdd σ i), Fin.append_castAdd_natAdd⟩
    · rintro ⟨z, rfl⟩
      exact funext fun i => Fin.append_left v z i
  rw [this, card_image_of_injective _ fun a b e => funext fun i => by simpa using congrFun e (Fin.natAdd σ i)]
  simp [pow_add]

/-- The first k bits, followed by zeros. -/
def keepBits {w : ℕ} (k : ℕ) (y : Bits w) : Bits w := fun i => if (i : ℕ) < k then y i else 0
theorem first_keepBits {σ w k : ℕ} (a : σ ≤ w) (b : σ ≤ k) (y : Bits w) : first a (keepBits k y) = first a y :=
  funext fun i => if_pos (i.2.trans_le b)
theorem keepBits_card {k w : ℕ} (a : k ≤ w) (y : Bits w) :
    ((univ.filter fun y' => keepBits k y' = keepBits k y).card : ℝ) = 1 / 2 ^ k * Fintype.card (Bits w) := by
  rw [← first_card a (first a y)]
  congr 2
  ext y'
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun e => by rw [← first_keepBits a le_rfl, e, first_keepBits a le_rfl], fun e => funext fun i => ?_⟩
  unfold keepBits
  split_ifs with c
  exacts [congrFun e ⟨i, c⟩, rfl]

/-- Nodes of a binary tree of height d, as paths from its root, last step first. -/
abbrev Node (d : ℕ) := {l : List Bool // l.length ≤ d}
instance (d : ℕ) : Fintype (Node d) := (List.finite_length_le Bool d).fintype
/-- R + 1 rounds, each with a binary Merkle tree of height d whose root is on the chain, w-bit values and σ-bit
digests. The statement is the leftmost leaf of the first tree. -/
def merkle (R d : ℕ) {σ w : ℕ} (k : σ ≤ w) (s0 : Sym) :
    Format (Fin (R + 1) × Node d) ((Fin (R + 1) × Node d) × (Option Bool → Bits σ) × Sym) Sym (Bits σ) (Bits w)
      (R + d + 1) R where
  root := (Fin.last R, ⟨[], by simp⟩)
  par b := if b.2.1 = [] then (b.1 + 1, b.2) else (b.1, ⟨b.2.1.tail, by have := b.2.2; simp; omega⟩)
  cls b := ⟨b.1 + (d - b.2.1.length), by have := b.1.2; omega⟩
  cls_lt := by
    rintro ⟨r, l, hl⟩ ne
    by_cases c : l = []
    · subst c
      have : r < Fin.last R := Fin.lt_last_iff_ne_last.2 fun e => ne (by rw [e])
      simp [Fin.lt_def, Fin.val_add_one_of_lt this]
    · have := List.length_pos_iff.2 c
      simp only [c, if_false, Fin.lt_def, List.length_tail]
      omega
  chain := univ.image fun r => (r, ⟨[], by simp⟩)
  chain_up c k _ := by
    obtain ⟨r, -, rfl⟩ := mem_image.1 k
    exact mem_image.2 ⟨r + 1, mem_univ _, by simp⟩
  e r := (r, ⟨[], by simp⟩)
  e_chain r := mem_image_of_mem _ (mem_univ r)
  e_lt r r' := by
    induction r' using Fin.induction with
    | zero => simp
    | succ i ih =>
      intro k
      have s : ((i.castSucc, ⟨[], by simp⟩) : Fin (R + 1) × Node d) ≠ (Fin.last R, ⟨[], by simp⟩) := by
        simp [Fin.castSucc_ne_last]
      rcases (Fin.le_castSucc_iff.2 k).lt_or_eq with c | rfl
      exacts [(ih c).tail ⟨s, by simp⟩, .single ⟨s, by simp⟩]
  e_last := rfl
  stmt := {(0, ⟨List.replicate d false, by simp⟩)}
  pos x := x.1
  slot x b := x.2.1 b.2.1.head?
  dat x := x.2.2
  blank := s0
  dig := first k
theorem merkle_flat (R d : ℕ) {σ w : ℕ} (k : σ ≤ w) (s0 : Sym) : (merkle R d k s0).Flat (1 / 2 ^ σ) :=
  fun v => by convert (first_card k v).le using 4; rfl

variable [Fintype Y] {F : Format Pos X Sym Dg Y h R}
/-- The witness is the symbol at position a. The verifier also accepts if in some round r the symbol at g r names
the class t y of the challenge. -/
def guess {C : Type} (rel : (F.stmt → Sym) → Sym → Prop) (a : Pos) (g : Fin (R + 1) → Pos) (t : Y → C) (name : Sym → C) :
    Iop F Unit Sym where
  acc f y _ := rel (fun b => f b) (f a) ∨ ∃ r, t (y r) = name (f (g r))
  rel := rel
  ext f _ _ := f a
theorem guess_errors {C : Type} (rel : (F.stmt → Sym) → Sym → Prop) (a : Pos) {g : Fin (R + 1) → Pos}
    (hg : ∀ r, F.Below (g r) (F.e r)) {t : Y → C} (name : Sym → C) {ε : ℝ}
    (fl : ∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card Y) :
    (guess rel a g t name).RoundErrors ε :=
  ⟨fun r τ => univ.filter fun y => t y = name (τ.1 ⟨g r, hg r⟩), fun _ _ => fl _,
    fun _ _ _ k n => k.resolve_right fun ⟨r, e⟩ => n r (mem_filter.2 ⟨mem_univ _, e⟩)⟩

/-- A spot check: the first challenge names t of the leaves L, and the verifier reads and tests these alone.
The witness is the word on all leaves, of which more than half must pass. -/
def spot {L Z : Type} [Fintype L] {t : ℕ} (leaf : L → Pos) (ok : (F.stmt → Sym) → L → Sym → Prop)
    (ix : Y ≃ (Fin t → L) × Z) : Iop F Unit (L → Sym) where
  acc f y _ := ∀ i, ok (fun b => f b) ((ix (y 0)).1 i) (f (leaf ((ix (y 0)).1 i)))
  rel ξ u := Fintype.card L < 2 * (univ.filter fun l => ok ξ l (u l)).card
  ext f _ _ l := f (leaf l)
theorem spot_errors {L Z : Type} [Fintype L] [Fintype Z] {t : ℕ} {leaf : L → Pos} (hl : ∀ l, F.Below (leaf l) (F.e 0))
    (hs : ∀ b ∈ F.stmt, F.Below b (F.e 0)) (ok : (F.stmt → Sym) → L → Sym → Prop) (ix : Y ≃ (Fin t → L) × Z) :
    (spot leaf ok ix).RoundErrors (1 / 2 ^ t) := by
  let good (τ : F.Pre 0) : Finset L := univ.filter fun l => ok (fun b => τ.1 ⟨b, hs b b.2⟩) l (τ.1 ⟨leaf l, hl l⟩)
  refine ⟨Fin.cases (fun τ => if Fintype.card L < 2 * (good τ).card then ∅ else
    (Fintype.piFinset (fun _ => good τ) ×ˢ univ).map ix.symm.toEmbedding) fun _ _ => ∅, fun r τ => ?_, fun f y _ a n => ?_⟩
  · cases r using Fin.cases with
    | succ r => simp
    | zero =>
      simp only [Fin.cases_zero]
      split_ifs with c
      · simp
      · have c : ((good τ).card : ℝ) ≤ Fintype.card L / 2 := by
          have : ((2 * (good τ).card : ℕ) : ℝ) ≤ Fintype.card L := by exact_mod_cast not_lt.1 c
          push_cast at this; linarith
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) c t
        rw [Fintype.card_congr ix]
        simp only [card_map, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_pi]
        push_cast
        refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans_eq ?_
        rw [div_pow]; ring
  · by_contra c
    refine n 0 ?_
    simp only [Fin.cases_zero]
    rw [if_neg (show ¬ Fintype.card L < 2 * (good (F.pre 0 f y)).card from c), mem_map_equiv]
    exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, a i⟩, mem_univ _⟩

end DepthBound

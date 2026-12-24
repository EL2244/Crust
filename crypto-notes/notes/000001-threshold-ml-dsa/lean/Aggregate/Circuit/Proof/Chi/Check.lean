import Aggregate.Circuit.Proof.Chi.Weights

namespace Aggregate.Circuit.Chi
open Finset Polynomial

section Binprove
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

structure PairBits where
  B : Fin 2 → Fin 5 → Fin 5 → Bool
  O : Fin 2 → Fin 5 → Fin 5 → Bool
  rc : Fin 2 → Fin 5 → Fin 5 → Bool
  a1 : Fin 2 → Fin 16 → Bool
  b1 : Fin 2 → Fin 16 → Bool
  c1 : Fin 2 → Fin 16 → Bool
  a2 : Fin 2 → Fin 16 → Bool
  b2 : Fin 2 → Fin 16 → Bool
  c2 : Fin 2 → Fin 16 → Bool

def PairBits.Ok (d : PairBits) : Prop :=
  (∀ b y x, d.O b y x = chi (d.B b y) (d.rc b y) x) ∧
  (∀ b g, d.c1 b g = (d.a1 b g && d.b1 b g) ∧ d.c2 b g = (d.a2 b g && d.b2 b g))

abbrev RowIdx := Fin 5 ⊕ Fin 16

def rowY : RowIdx → Fin 32
  | .inl y => ⟨y, by omega⟩
  | .inr g => ⟨16 + g, by omega⟩

def rowP (A : E) (d : PairBits) (b : Fin 2) : RowIdx → Fin 5 → E
  | .inl y =>
    let D : Fin 5 → E := fun x => bit (d.B b y x) * emb A (DELTA x)
    let f : Fin 4 → E := fun i => D (PAIRS i).1 + D (PAIRS i).2
    ![f 0, f 1, f 2, f 3,
      ∑ x, ((bit (d.O b y x) + bit (d.rc b y x)) * emb A (GAMMA x) + bit (d.B b y x) * emb A (LIN_B x))]
  | .inr g => ![bit (d.a1 b g), bit (d.b1 b g), bit (d.a2 b g) * emb A ALPHA, bit (d.b2 b g),
      bit (d.c1 b g) + bit (d.c2 b g) * emb A ALPHA]

def rowVal (P : Fin 5 → E) : E := P 0 * P 1 + P 2 * P 3 + P 4

def pairValue (A t1 t2 t3 : K) (Y : E) (d : PairBits) : E :=
  ∑ b : Fin 2, ∑ u : RowIdx, eq0 t3 b * kappa A t1 t2 Y (rowY u) * rowVal (rowP (algebraMap K E A) d b u)

def PairBits.errBit (d : PairBits) : WIdx → Bool
  | (b, .inl (y, x)) => err (d.B b y) (d.O b y) (d.rc b y) x
  | (b, .inr (g, j)) => genErr (d.a1 b g) (d.b1 b g) (d.c1 b g) (d.a2 b g) (d.b2 b g) (d.c2 b g) j

theorem PairBits.ok_iff (d : PairBits) : d.Ok ↔ ∀ w, d.errBit w = false := by
  constructor
  · rintro ⟨h1, h2⟩ ⟨b, ⟨y, x⟩ | ⟨g, j⟩⟩
    · exact (err_eq_false_iff _ _ _ _).mpr (h1 b y x)
    · fin_cases j <;> simp [PairBits.errBit, genErr, h2 b g]
  · intro h
    refine ⟨fun b y x => (err_eq_false_iff _ _ _ _).mp (h (b, .inl (y, x))), fun b g => ⟨?_, ?_⟩⟩
    · simpa [PairBits.errBit, genErr] using h (b, .inr (g, 0))
    · simpa [PairBits.errBit, genErr] using h (b, .inr (g, 1))

theorem IsAesRoot.map {A : K} (hA : IsAesRoot A) : IsAesRoot (algebraMap K E A) := by
  have := congrArg (algebraMap K E) hA
  simpa [IsAesRoot] using this

theorem pairValue_eq [CharP E 2] {A : K} (hA : IsAesRoot A) (t1 t2 t3 : K) (Y : E) (d : PairBits) :
    pairValue A t1 t2 t3 Y d = ∑ w : WIdx, weight A t1 t2 t3 Y w * bit (d.errBit w) := by
  unfold pairValue
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    have : rowVal (rowP (algebraMap K E A) d b (.inl y)) =
        rowCode (algebraMap K E A) (d.B b y) (d.O b y) (d.rc b y) := rfl
    rw [this, rowCode_eq (IsAesRoot.map hA), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [weight, rowY, PairBits.errBit, emb_gamma, map_pow, mul_assoc]
  · refine Finset.sum_congr rfl fun g _ => ?_
    have : rowVal (rowP (algebraMap K E A) d b (.inr g)) =
        genCode (algebraMap K E A) (d.a1 b g) (d.b1 b g) (d.c1 b g) (d.a2 b g) (d.b2 b g) (d.c2 b g) := rfl
    rw [this, genCode_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    fin_cases j <;> simp [weight, rowY, PairBits.errBit, emb_alpha, mul_assoc]

variable [Algebra (ZMod 2) K] [CharP K 2] [Algebra (ZMod 2) E] [IsScalarTower (ZMod 2) K E] [CharP E 2]

structure Consts (A t1 t2 t3 : K) (Y : E) : Prop where
  aes : IsAesRoot A
  tower : LinearIndependent (ZMod 2) (tower A t1 t2 t3)
  plane : LinearIndependent K ![(1 : E), Y]

theorem pairValue_eq_zero_iff {A t1 t2 t3 : K} {Y : E} (h : Consts A t1 t2 t3 Y) (d : PairBits) :
    pairValue A t1 t2 t3 Y d = 0 ↔ d.Ok := by
  rw [pairValue_eq h.aes, sum_bit_eq_zero_iff (weights_independent h.aes h.tower h.plane), PairBits.ok_iff]

end Binprove

section Rec
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem map_bit (b : Bool) : algebraMap K E (bit b) = bit b := by cases b <;> simp

end Rec

end Aggregate.Circuit.Chi

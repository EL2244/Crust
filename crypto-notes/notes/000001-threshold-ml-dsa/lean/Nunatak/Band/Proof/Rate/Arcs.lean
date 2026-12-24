import Nunatak.Band.Proof.Rate.Tail
import Nunatak.Band.Proof.Arc
/-! # Arcs at fixed sent values

Fix the two sent values `a` and `b` of a coefficient and let `x` be the sum of the three parts, so that the base is
`x - a - b`. The arc from the cells of width `2^w` then starts at `x - n` modulo `q`, where `n` is the sum of the places of
`a` and `b` in their cells, and ends `L_a + L_b - 2` later. So the arc moves with `x`. Within the windows every fine arc is
inside, few values of `x` give a coarse arc that is not inside or that may take a hint, and a hint needs `x` near an end.
An accepted test then follows from a fit of `ψ` and `ψ'`. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Finset Function Common
open Nunatak (inner)
open Nunatak.Protocol (Signer pieceOf ModPair)
open scoped BigOperators

/-- The arc of a coefficient whose sum is `x`, from the cells of width `2^w` of the sent values `a` and `b`. -/
def arcOf (w : ℕ) (a b x : Fq) : ℤ × ℤ := arc (x - a - b) (cellAt w (a.val / 2 ^ w)) (cellAt w (b.val / 2 ^ w))
/-- The place of a value in its cell of width `2^w`. -/
def place (w : ℕ) (a : Fq) : ℤ := ((a.val % 2 ^ w : ℕ) : ℤ)
/-- The length of the cell of width `2^w` of a value. -/
def len (w : ℕ) (a : Fq) : ℤ := (cellAt w (a.val / 2 ^ w)).2

theorem place_len (w : ℕ) (a : Fq) : 0 ≤ place w a ∧ place w a < len w a ∧ len w a ≤ 2 ^ w := by
  have hv : a.val < q := ZMod.val_lt a
  have hd := Nat.div_add_mod a.val (2 ^ w)
  have hm := Nat.mod_lt a.val (show 0 < 2 ^ w by positivity)
  unfold place len cellAt
  dsimp only
  have hd' : (2 : ℤ) ^ w * ((a.val / 2 ^ w : ℕ) : ℤ) + ((a.val % 2 ^ w : ℕ) : ℤ) = a.val := by exact_mod_cast hd
  have hm' : ((a.val % 2 ^ w : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast hm
  have hv' : (a.val : ℤ) < q := by exact_mod_cast hv
  have h0 : (0 : ℤ) ≤ ((a.val % 2 ^ w : ℕ) : ℤ) := Int.natCast_nonneg _
  generalize (2 : ℤ) ^ w * ((a.val / 2 ^ w : ℕ) : ℤ) = M at *
  generalize ((a.val % 2 ^ w : ℕ) : ℤ) = b at *
  generalize (2 : ℤ) ^ w = P at *
  refine ⟨h0, ?_, ?_⟩ <;> omega

theorem sub_start (w : ℕ) (a : Fq) : a - (((cellAt w (a.val / 2 ^ w)).1 : ℤ) : Fq) = ((place w a : ℤ) : Fq) := by
  rw [sub_eq_iff_eq_add, ← Int.cast_add]
  have h := Nat.div_add_mod a.val (2 ^ w)
  have e : place w a + (cellAt w (a.val / 2 ^ w)).1 = (a.val : ℤ) := by
    unfold place cellAt
    dsimp only
    have h' : ((2 ^ w * (a.val / 2 ^ w) + a.val % 2 ^ w : ℕ) : ℤ) = (a.val : ℤ) := by rw [h]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
    linarith
  rw [e]
  simp

/-- **The arc moves with the sum.** It starts at `x - n` modulo `q` and ends `L_a + L_b - 2` later. -/
theorem arcOf_spec (w : ℕ) (a b x : Fq) :
    (arcOf w a b x).1 = ((x.val : ℤ) - place w a - place w b) % 8380417 ∧
      (arcOf w a b x).2 = (arcOf w a b x).1 + len w a + len w b - 2 ∧
      0 ≤ place w a ∧ place w a < len w a ∧ len w a ≤ 2 ^ w ∧
      0 ≤ place w b ∧ place w b < len w b ∧ len w b ≤ 2 ^ w ∧ (x.val : ℤ) < 8380417 := by
  have pa := place_len w a
  have pb := place_len w b
  have hx : (x.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt x
  refine ⟨?_, rfl, pa.1, pa.2.1, pa.2.2, pb.1, pb.2.1, pb.2.2, hx⟩
  unfold arcOf arc
  dsimp only
  have e : x - a - b + (((cellAt w (a.val / 2 ^ w)).1 : ℤ) : Fq) + (((cellAt w (b.val / 2 ^ w)).1 : ℤ) : Fq) =
      (((x.val : ℤ) - place w a - place w b : ℤ) : Fq) := by
    have r : x - a - b + (((cellAt w (a.val / 2 ^ w)).1 : ℤ) : Fq) + (((cellAt w (b.val / 2 ^ w)).1 : ℤ) : Fq) =
        x - (a - (((cellAt w (a.val / 2 ^ w)).1 : ℤ) : Fq)) - (b - (((cellAt w (b.val / 2 ^ w)).1 : ℤ) : Fq)) := by ring
    rw [r, sub_start, sub_start]
    push_cast
    simp
  rw [e, ZMod.val_intCast]
  rfl

/-! ## Counting values of the sum -/

theorem card_Ico_le (a b : ℤ) : ((#(Ico a b) : ℕ) : ℤ) ≤ max 0 (b - a) := by
  rcases le_or_gt a b with h | h
  · rw [Int.card_Ico_of_le a b h]; exact le_max_right _ _
  · rw [Finset.Ico_eq_empty_of_le h.le, card_empty]; simp

/-- A set of values whose `val` lies in four intervals has at most their total length of members. -/
theorem card_le_four (S : Finset Fq) (a1 b1 a2 b2 a3 b3 a4 b4 : ℤ)
    (h : ∀ x ∈ S, (a1 ≤ x.val ∧ (x.val : ℤ) < b1) ∨ (a2 ≤ x.val ∧ (x.val : ℤ) < b2) ∨
      (a3 ≤ x.val ∧ (x.val : ℤ) < b3) ∨ (a4 ≤ x.val ∧ (x.val : ℤ) < b4)) :
    (#S : ℤ) ≤ max 0 (b1 - a1) + max 0 (b2 - a2) + max 0 (b3 - a3) + max 0 (b4 - a4) := by
  have inj : Function.Injective (fun x : Fq => (x.val : ℤ)) := fun x y e => ZMod.val_injective q (by simp only at e; exact_mod_cast e)
  have sub : S.map ⟨fun x : Fq => (x.val : ℤ), inj⟩ ⊆ ((Ico a1 b1 ∪ Ico a2 b2) ∪ Ico a3 b3) ∪ Ico a4 b4 := by
    intro y hy
    simp only [mem_map, Function.Embedding.coeFn_mk] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [mem_union, mem_Ico]
    rcases h x hx with c | c | c | c
    · exact Or.inl (Or.inl (Or.inl c))
    · exact Or.inl (Or.inl (Or.inr c))
    · exact Or.inl (Or.inr c)
    · exact Or.inr c
  have c := card_le_card sub
  rw [card_map] at c
  have u1 := card_union_le (Ico a1 b1 ∪ Ico a2 b2 ∪ Ico a3 b3) (Ico a4 b4)
  have u2 := card_union_le (Ico a1 b1 ∪ Ico a2 b2) (Ico a3 b3)
  have u3 := card_union_le (Ico a1 b1) (Ico a2 b2)
  have c'' : #S ≤ #(Ico a1 b1) + #(Ico a2 b2) + #(Ico a3 b3) + #(Ico a4 b4) := by omega
  have c' : (#S : ℤ) ≤ ((#(Ico a1 b1) : ℕ) : ℤ) + ((#(Ico a2 b2) : ℕ) : ℤ) + ((#(Ico a3 b3) : ℕ) : ℤ) +
      ((#(Ico a4 b4) : ℕ) : ℤ) := by exact_mod_cast c''
  have e1 := card_Ico_le a1 b1
  have e2 := card_Ico_le a2 b2
  have e3 := card_Ico_le a3 b3
  have e4 := card_Ico_le a4 b4
  omega

/-- The values of a coefficient of `ψ` whose coarse arc is not inside. -/
def zSet (a b : Fq) : Finset Fq := univ.filter fun x => ¬ InsideZ (arcOf 18 a b x)
/-- The values of a coefficient of `ψ'` whose coarse arc is not inside, or ends within `16 δ` of an end. -/
def rSet (d : ℤ) (a b : Fq) : Finset Fq := univ.filter fun x =>
  ¬ InsideR (arcOf 17 a b x) ∨ (q : ℤ) - 16 * d ≤ (arcOf 17 a b x).2 ∨ (arcOf 17 a b x).1 ≤ 45 - 16 * d
/-- The values of a coefficient of `ψ'` near enough to an end to take a hint. -/
def hSet (d : ℤ) : Finset Fq := univ.filter fun x => (q : ℤ) - 16 * d - 126 ≤ x.val ∨ (x.val : ℤ) ≤ 171 - 16 * d

theorem card_zSet (a b : Fq) : #(inner 1758 ∩ zSet a b) ≤ 2 ^ 19 := by
  obtain ⟨h1, h2, pa, pa', la, pb, pb', lb, -⟩ := arcOf_spec 18 a b 0
  have c := card_le_four (inner 1758 ∩ zSet a b) 1758 (1632 + place 18 a + place 18 b)
    (8380417 - 1632 - (len 18 a + len 18 b - 2) + place 18 a + place 18 b) (8380417 - 1758) 0 0 0 0 (by
      intro x hx
      simp only [zSet, inner, mem_inter, mem_filter, mem_univ, true_and] at hx
      obtain ⟨⟨x0, x1⟩, hin⟩ := hx
      obtain ⟨e1, e2, -, -, -, -, -, -, hx⟩ := arcOf_spec 18 a b x
      unfold InsideZ at hin
      have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
      have hq' : q = 8380417 := rfl
      omega)
  have t : (2 : ℤ) ^ 18 = 262144 := by norm_num
  have : (#(inner 1758 ∩ zSet a b) : ℤ) ≤ 2 ^ 19 := by
    have t' : (2 : ℤ) ^ 19 = 524288 := by norm_num
    omega
  exact_mod_cast this

theorem card_rSet (d : ℤ) (a b : Fq) : (#(inner 3390 ∩ rSet d a b) : ℤ) ≤ 2 ^ 18 + 16 * |d| := by
  obtain ⟨-, -, pa, pa', la, pb, pb', lb, -⟩ := arcOf_spec 17 a b 0
  have c := card_le_four (inner 3390 ∩ rSet d a b) 3390 (3264 + place 17 a + place 17 b)
    (8380417 - 3264 - (len 17 a + len 17 b - 2) + place 17 a + place 17 b) (8380417 - 3390)
    (8380417 - 16 * d - (len 17 a + len 17 b - 2) + place 17 a + place 17 b)
    (8380417 - 3264 - (len 17 a + len 17 b - 2) + place 17 a + place 17 b)
    (3264 + place 17 a + place 17 b) (46 - 16 * d + place 17 a + place 17 b) (by
      intro x hx
      simp only [rSet, inner, mem_inter, mem_filter, mem_univ, true_and] at hx
      obtain ⟨⟨x0, x1⟩, hin⟩ := hx
      obtain ⟨e1, e2, -, -, -, -, -, -, hx⟩ := arcOf_spec 17 a b x
      unfold InsideR at hin
      have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
      have hq' : q = 8380417 := rfl
      omega)
  have t : (2 : ℤ) ^ 17 = 131072 := by norm_num
  have t' : (2 : ℤ) ^ 18 = 262144 := by norm_num
  rw [abs_eq_max_neg]
  omega

theorem card_hSet (d : ℤ) : (#(inner 3390 ∩ hSet d) : ℤ) ≤ 16 * |d| := by
  have c := card_le_four (inner 3390 ∩ hSet d) (8380417 - 16 * d - 126) (8380417 - 3390) 3390 (172 - 16 * d) 0 0 0 0 (by
      intro x hx
      simp only [hSet, inner, mem_inter, mem_filter, mem_univ, true_and] at hx
      have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
      have hq' : q = 8380417 := rfl
      omega)
  rw [abs_eq_max_neg]
  omega

end Nunatak.Band.RateProof

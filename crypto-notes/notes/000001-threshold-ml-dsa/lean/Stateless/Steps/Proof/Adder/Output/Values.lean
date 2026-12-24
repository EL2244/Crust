import Stateless.Steps.Proof.Adder.Output.Spec
import Nunatak.Proof.Adder.Correct
/-! # The values of openings, products and digits

A value *means* a bit from round `n` on if it has that bit on the openings that any round from `n` on reads. An opening *shows* a bit
after round `n` if its opened value plus its mask is that bit. A block of places has a pair of values `G` and `P` that give the carry
out of it from the carry into it. -/
namespace Stateless.Steps.Output
open Nunatak.Adder (Bit bit carryNat two_eq_zero)

/-- The value of a sum of wires on the opened values `e`. -/
def ev (r : ℕ) (v e : ℕ → Bit) (L : Lin) : Bit := L.const r e + (L.terms.map fun t => t.2 r e * v t.1).sum

theorem ev_add (r : ℕ) (v e : ℕ → Bit) (L L' : Lin) : ev r v e (L.add L') = ev r v e L + ev r v e L' := by
  simp only [ev, Lin.add, List.map_append, List.sum_append]; ring

section
variable (C : Circuit) (r : ℕ) (v e : ℕ → Bit)
/-- The value has the bit `x` from round `n` on. -/
def Means (n : ℕ) (L : Lin) (x : Bit) : Prop := ∀ m, n ≤ m → ev r v (C.before m e) L = x
/-- The opening and its mask give the bit `x` after round `n`. -/
def Shown (n : ℕ) (p : ℕ × ℕ) (x : Bit) : Prop := ∀ m, n < m → C.before m e p.1 + v p.2 = x
/-- The values of a block of places from `ρ.1` to `ρ.2` give the carry out of it from the carry into it. -/
def Block (a n : ℕ) (L : Lin × Lin) (ρ : ℕ × ℕ) : Prop := ∃ G P, Means C r v e n L.1 G ∧ Means C r v e n L.2 P ∧
  (carryNat a r ρ.2 : Bit) = G + P * carryNat a r ρ.1
end

variable {C : Circuit} {iA iB r : ℕ} {v e : ℕ → Bit} {P : Prop}

theorem Means.mono {n n' : ℕ} {L : Lin} {x : Bit} (h : Means C r v e n L x) (hn : n ≤ n') : Means C r v e n' L x :=
  fun m hm => h m (hn.trans hm)

theorem Block.mono {a n n' : ℕ} {L : Lin × Lin} {ρ : ℕ × ℕ} (h : Block C r v e a n L ρ) (hn : n ≤ n') :
    Block C r v e a n' L ρ := by
  obtain ⟨G, P, h1, h2, h3⟩ := h
  exact ⟨G, P, h1.mono hn, h2.mono hn, h3⟩

/-- An opening shows the bit that its value means. -/
theorem Spec.shows (h : C.Meets iA iB r v e) (n : ℕ) (L : Lin) :
    Spec C v P (Steps.openUp n L) fun p => ∀ x, Means C r v e n L x → Shown C v e n p x :=
  (Spec.openUp n L).mono id fun p _ hp x hx m hm => by
    have h1 := h.opens hp
    have h2 := hx n le_rfl
    simp only [ev] at h2
    dsimp only at h1
    rw [h2] at h1
    simp only [Circuit.before, hp, if_pos hm, h1]
    linear_combination two_eq_zero (v p.2)

theorem Spec.deal (h : C.Meets iA iB r v e) (n : ℕ) (y z l : List ℕ) :
    Spec C v P (Steps.wire n (.deal y z l)) fun x => v x = (y.map v).sum * (z.map v).sum + (l.map v).sum :=
  (Spec.wire n _).mono id fun _ _ hx => h.deal hx

theorem Spec.times (h : C.Meets iA iB r v e) (n y z : ℕ) :
    Spec C v P (Steps.wire n (.deal [y] [z] [])) fun x => v x = v y * v z :=
  (Spec.deal h n _ _ _).mono id fun _ _ hx => by simpa using hx

theorem mem_of_lookup {key : List ℕ} {x : ℕ} {l : List (List ℕ × ℕ)} (h : l.lookup key = some x) : (key, x) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

/-- A product of masks has its value. -/
theorem Spec.product (h : C.Meets iA iB r v e) (n : ℕ) (ms : List ℕ) :
    Spec C v P (product n ms) fun x => ms ≠ [] → v x = (ms.map v).prod := by
  cases ms with
  | nil => exact Spec.pure fun _ hne => absurd rfl hne
  | cons m ms =>
    refine Spec.map (Spec.foldlM (fun pre p => p.1 = m :: pre ∧ v p.2 = (p.1.map v).prod) ms _ (fun pre z p _ => ?_)
      fun _ => ⟨rfl, by simp⟩) fun p _ hp _ => by rw [hp.2, hp.1]
    refine Ends.bind Spec.get fun s => ?_
    split
    · rename_i x hx
      exact Spec.pure fun q => ⟨by simp [q.1.2.1], q.2 _ (mem_of_lookup hx)⟩
    · refine Ends.bind (Spec.times h n _ _) fun x => ?_
      have key : ((P ∧ p.1 = m :: pre ∧ v p.2 = (p.1.map v).prod) ∧ Good v s) ∧ v x = v p.2 * v z →
          v x = ((p.1 ++ [z]).map v).prod := fun q => by simp [q.2, q.1.1.2.2]
      exact Ends.bind (Spec.note key) fun _ => Spec.pure fun q => ⟨by simp [q.1.1.1.2.1], key q.1⟩

/-- An expanded product over two or three openings has the value `∏ (e_t + m_t)`. -/
theorem Spec.expand (h : C.Meets iA iB r v e) (n : ℕ) (T : List (ℕ × ℕ)) :
    Spec C v P (expand n T) fun L => T.length = 2 ∨ T.length = 3 →
      ∀ e', ev r v e' L = (T.map fun t => e' t.1 + v t.2).prod := by
  refine Ends.bind (Spec.mapM (fun s (t : ℕ × Coef) => ((pick T s true).map (·.2) ≠ [] →
      v t.1 = (((pick T s true).map (·.2)).map v).prod) ∧
      t.2 = fun _ e => ((pick T s false).map fun t => e t.1).prod) _ fun s _ =>
    Ends.bind (Spec.product h n _) fun x => Spec.pure fun q => ⟨q.2, rfl⟩) fun terms => Spec.pure fun q hT e' => ?_
  have q := q.2
  rcases hT with hT | hT
  · obtain ⟨t0, t1, rfl⟩ := List.length_eq_two.1 hT
    change List.Forall₂ _ [1, 2, 3] terms at q
    rcases q with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | _⟩⟩⟩
    simp [pick, List.zipIdx, Nat.testBit, Nat.shiftRight_eq_div_pow] at q1 q2 q3
    simp [ev, q1, q2, q3]
    ring
  · obtain ⟨t0, t1, t2, rfl⟩ := List.length_eq_three.1 hT
    change List.Forall₂ _ [1, 2, 3, 4, 5, 6, 7] terms at q
    rcases q with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | _⟩⟩⟩⟩⟩⟩⟩
    simp [pick, List.zipIdx, Nat.testBit, Nat.shiftRight_eq_div_pow] at q1 q2 q3 q4 q5 q6 q7
    simp [ev, q1, q2, q3, q4, q5, q6, q7]
    ring

/-! ## Digits -/

/-- The monomial of the bits of `A` in the set `s`. -/
def monomial (A s : ℕ) : Bit := if s &&& A = s then 1 else 0
/-- The coefficient of the set `s` in the normal form of `f`. -/
def coef (u : ℕ) (f : ℕ → ℕ → Bool) (ρ s : ℕ) : Bit :=
  (((List.range (2 ^ u)).filter fun t => t &&& s = t).map fun t => if f t ρ then (1 : Bit) else 0).sum

theorem ev_digit (pos u : ℕ) (mono : List ℕ) (f : ℕ → ℕ → Bool) (A : ℕ) (e' : ℕ → Bit)
    (hm : ∀ s, 1 ≤ s → s < 2 ^ u → v (mono.getD s 0) = monomial A s) :
    ev r v e' (digitValue pos u mono f) = coef u f (r / 2 ^ pos % 2 ^ u) 0 +
      (((List.range (2 ^ u)).drop 1).map fun s => coef u f (r / 2 ^ pos % 2 ^ u) s * monomial A s).sum := by
  simp only [ev, digitValue, List.map_map]
  congr 2
  refine List.map_congr_left fun s hs => ?_
  have hs' : 1 ≤ s ∧ s < 2 ^ u := by
    rw [List.range_eq_range', List.drop_range', List.mem_range'_1] at hs
    have := Nat.two_pow_pos u
    omega
  simp only [Function.comp, hm s hs'.1 hs'.2]
  rfl

theorem normal_forms : ∀ u ∈ [2, 3], ∀ A < 2 ^ u, ∀ ρ < 2 ^ u, ∀ c < 2,
    (((A + ρ + c) / 2 ^ u : ℕ) : Bit) =
      (coef u (fun x y => 2 ^ u ≤ x + y) ρ 0 +
        (((List.range (2 ^ u)).drop 1).map fun s => coef u (fun x y => 2 ^ u ≤ x + y) ρ s * monomial A s).sum) +
      (coef u (fun x y => x + y + 1 = 2 ^ u) ρ 0 +
        (((List.range (2 ^ u)).drop 1).map fun s => coef u (fun x y => x + y + 1 = 2 ^ u) ρ s * monomial A s).sum) * c := by
  decide +kernel

theorem carryNat_add (x y i u : ℕ) :
    carryNat x y (i + u) = (x / 2 ^ i % 2 ^ u + y / 2 ^ i % 2 ^ u + carryNat x y i) / 2 ^ u := by
  unfold carryNat
  have hp := Nat.two_pow_pos i
  rw [pow_add, Nat.mod_mul, Nat.mod_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [show x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2 ^ u) + (y % 2 ^ i + 2 ^ i * (y / 2 ^ i % 2 ^ u)) =
      (x % 2 ^ i + y % 2 ^ i) + 2 ^ i * (x / 2 ^ i % 2 ^ u + y / 2 ^ i % 2 ^ u) by ring, Nat.add_mul_div_left _ _ hp]
  ring

/-- The values of a digit give the carry out of it. -/
theorem block_digit (a pos u : ℕ) (hu : u ∈ [2, 3]) (mono : List ℕ)
    (hm : ∀ s, 1 ≤ s → s < 2 ^ u → v (mono.getD s 0) = monomial (a / 2 ^ pos % 2 ^ u) s) :
    Block C r v e a 0 (digitValue pos u mono fun x y => 2 ^ u ≤ x + y, digitValue pos u mono fun x y => x + y + 1 = 2 ^ u)
      (pos, pos + u) := by
  have key (f : ℕ → ℕ → Bool) : Means C r v e 0 (digitValue pos u mono f) (coef u f (r / 2 ^ pos % 2 ^ u) 0 +
      (((List.range (2 ^ u)).drop 1).map fun s => coef u f (r / 2 ^ pos % 2 ^ u) s * monomial (a / 2 ^ pos % 2 ^ u) s).sum) :=
    fun _ _ => ev_digit pos u mono f _ _ hm
  have hc := Nunatak.Adder.carryNat_le a r pos
  have hn := normal_forms u hu (a / 2 ^ pos % 2 ^ u) (Nat.mod_lt _ (Nat.two_pow_pos u)) (r / 2 ^ pos % 2 ^ u)
    (Nat.mod_lt _ (Nat.two_pow_pos u)) (carryNat a r pos) (by omega)
  rw [← carryNat_add] at hn
  unfold Block
  dsimp only
  exact ⟨_, _, key fun x y => 2 ^ u ≤ x + y, key fun x y => x + y + 1 = 2 ^ u, hn⟩

theorem bit_digit (a pos u j : ℕ) (hj : j < u) : bit (a / 2 ^ pos % 2 ^ u) j = bit a (pos + j) := by
  rw [Nunatak.Adder.bit_eq_mod, Nunatak.Adder.bit_eq_mod, pow_add, ← Nat.div_div_eq_div_mul]
  generalize a / 2 ^ pos = x
  obtain ⟨k, rfl⟩ : ∃ k, u = j + (k + 1) := ⟨u - j - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mul_left_mod]

/-- How the monomials of a digit are dealt, each from its lowest bit and the rest. -/
theorem monomial_steps : ∀ u ∈ [2, 3], ∀ t < 2 ^ u, 1 ≤ t → ∀ A < 2 ^ u,
    ((List.range u).find? t.testBit).getD 0 < u ∧
    (t = 2 ^ ((List.range u).find? t.testBit).getD 0 → monomial A t = bit A (((List.range u).find? t.testBit).getD 0)) ∧
    (t ≠ 2 ^ ((List.range u).find? t.testBit).getD 0 → 2 ^ ((List.range u).find? t.testBit).getD 0 < t ∧
      monomial A t = monomial A (2 ^ ((List.range u).find? t.testBit).getD 0) *
        monomial A (t - 2 ^ ((List.range u).find? t.testBit).getD 0)) := by
  decide +kernel
end Stateless.Steps.Output

import LatticeCommitment.Limbs
import Mathlib.Data.ZMod.Basic

/-! The relations and the verifier of Section B, completeness of a close (Lemma 1) and the deterministic core of
balance (Theorem 1). The key is any additive map r ↦ (Ar, Br) whose second block has four entries modulo q. -/
open Finset

namespace LatticeCommitment

/-- The arity and the bounds on limbs and carries that the relations enforce. -/
structure Ranges where
  N : ℕ
  X : ℤ
  kb : ℤ

/-- The ranges of Section A. -/
def Ranges.std (N : ℕ) : Ranges := ⟨N, Xb, LatticeCommitment.kb N⟩

/-- Condition (W). -/
def Ranges.NoWrap (p : Ranges) (q : ℕ) : Prop := (p.N + 1) * p.X + (β + 1) * p.kb < q

variable {ι V : Type*} [AddCommGroup V] {q : ℕ}

/-- Commitments: the top block, and four entries modulo q. -/
abbrev Out (V : Type*) (q : ℕ) := V × (Fin 4 → ZMod q)

/-- The vector (0, x) mod q. -/
def limbs (V : Type*) [AddCommGroup V] (q : ℕ) : (Fin 4 → ℤ) →+ Out V q where
  toFun x := (0, fun j => x j)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- All entries lie in {0, …, n}. -/
def InRange (n : ℕ) (S : ι → ℤ) : Prop := ∀ c, 0 ≤ S c ∧ S c ≤ n

/-- A commitment with an opening. -/
structure Opened (ι V : Type*) (q : ℕ) where
  cv : Out V q
  r : ι → ℤ
  x : Fin 4 → ℤ

/-- The witness of a close. -/
structure Witness (ι : Type*) where
  S : ι → ℤ
  k : Fin 3 → ℤ

variable (K : (ι → ℤ) →+ Out V q) (p : Ranges)

def Open (o : Opened ι V q) : Prop :=
  InRange 1 o.r ∧ Bdd p.X o.x ∧ o.cv = K o.r + limbs V q o.x

def Cl (C : Out V q) (u : Fin 4 → ℤ) (w : Witness ι) : Prop :=
  InRange p.N w.S ∧ Bdd p.kb w.k ∧ C = K w.S + limbs V q (u + Λ w.k)

def sumCv (l : List (Opened ι V q)) : Out V q := (l.map (·.cv)).sum
def sumR (l : List (Opened ι V q)) : ι → ℤ := (l.map (·.r)).sum
def sumX (l : List (Opened ι V q)) : Fin 4 → ℤ := (l.map (·.x)).sum

/-- A transfer close: its inputs, its witness, and its fresh commitment with the opening. -/
structure Transfer (ι V : Type*) (q : ℕ) where
  ins : List (Opened ι V q)
  w : Witness ι
  out : Opened ι V q

/-- The closes over a list of commitments, level by level. At each level the list is cut into consecutive groups of
at most N, each with a transfer close on its sum, and the outputs form the next list. The last list has the root close. -/
def Closes (b : ℤ) (root : Witness ι) : List (Opened ι V q) → List (List (Transfer ι V q)) → Prop
  | l, [] => l.length ≤ p.N ∧ Cl K p (sumCv l) (lim b) root
  | l, ts :: rest => (ts.map (·.ins)).flatten = l ∧
      (∀ t ∈ ts, t.ins.length ≤ p.N ∧ Cl K p (sumCv t.ins) t.out.x t.w ∧ Open K p t.out) ∧
      Closes b root (ts.map (·.out)) rest

/-- The vectors y = Σ r_i - S that the reduction computes, one for each close. -/
def differences (root : Witness ι) : List (Opened ι V q) → List (List (Transfer ι V q)) → List (ι → ℤ)
  | l, [] => [sumR l - root.S]
  | _, ts :: rest => ts.map (fun t => sumR t.ins - t.w.S) ++ differences root (ts.map (·.out)) rest

/-- A bundle with a witness for every statement. Each leaf has its value v(w) and its opened commitment. -/
structure Bundle (ι V : Type*) (q : ℕ) where
  b : ℤ
  leaves : List (ℤ × Opened ι V q)
  levels : List (List (Transfer ι V q))
  root : Witness ι

/-- Every witness satisfies its relation. -/
def Bundle.Valid (B : Bundle ι V q) : Prop :=
  |B.b| < 2 ^ 63 ∧ (∀ l ∈ B.leaves, Open K p l.2 ∧ val l.2.x = l.1) ∧
    Closes K p B.b B.root (B.leaves.map (·.2)) B.levels

def Bundle.differences (B : Bundle ι V q) : List (ι → ℤ) :=
  LatticeCommitment.differences B.root (B.leaves.map (·.2)) B.levels

/-- y solves SIS for the block A with bound N. -/
def SolvesSIS (N : ℕ) (y : ι → ℤ) : Prop := y ≠ 0 ∧ (K y).1 = 0 ∧ Bdd N y

variable {K p}

theorem val_sumX (l : List (Opened ι V q)) : val (sumX l) = (l.map fun o => val o.x).sum := by
  induction l with
  | nil => simp [sumX, val_zero]
  | cons a l ih => simp only [sumX, List.map_cons, List.sum_cons, val_add] at *; rw [ih]

theorem open_sum {l : List (Opened ι V q)} (h : ∀ o ∈ l, Open K p o) :
    InRange l.length (sumR l) ∧ Bdd (l.length * p.X) (sumX l) ∧ sumCv l = K (sumR l) + limbs V q (sumX l) := by
  induction l with
  | nil => simp [InRange, Bdd, sumR, sumX, sumCv]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    obtain ⟨a1, a2, a3⟩ := h a List.mem_cons_self
    simp only [sumR, sumX, sumCv, List.map_cons, List.sum_cons, List.length_cons] at *
    refine ⟨fun c => ?_, fun j => ?_, ?_⟩
    · have := h1 c; have := a1 c; simp only [Pi.add_apply]; push_cast at *; constructor <;> linarith
    · have := h2 j; have := a2 j; simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_; push_cast; linarith
    · rw [h3, a3, map_add, map_add]; abel

/-- One close: the difference lies in the kernel of A and is short, and if it is zero the values agree. -/
theorem one_close (hW : p.NoWrap q) {l : List (Opened ι V q)} (hl : ∀ o ∈ l, Open K p o) (hN : l.length ≤ p.N)
    {u : Fin 4 → ℤ} (hu : Bdd p.X u) {w : Witness ι} (hc : Cl K p (sumCv l) u w) :
    val (sumX l) = val u ∨ SolvesSIS K p.N (sumR l - w.S) := by
  obtain ⟨h1, h2, h3⟩ := open_sum hl
  obtain ⟨c1, c2, c3⟩ := hc
  have hN' : (l.length : ℤ) ≤ p.N := by exact_mod_cast hN
  have hX : 0 ≤ p.X := (abs_nonneg _).trans (hu 0)
  by_cases hy : sumR l - w.S = 0
  · left
    rw [h3, sub_eq_zero.1 hy, add_right_inj] at c3
    have key : ∀ j, sumX l j = u j + Λ w.k j := fun j => by
      have e : ((sumX l j - (u j + Λ w.k j) : ℤ) : ZMod q) = 0 := by
        have := congrFun (congrArg Prod.snd c3) j
        simp only [limbs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply] at this
        rw [Int.cast_sub, this, sub_self]
      have hΛ : |Λ w.k j| ≤ (β + 1) * p.kb := by
        have := abs_le.1 (c2 0); have := abs_le.1 (c2 1); have := abs_le.1 (c2 2)
        rw [abs_le]; fin_cases j <;> simp [Λ, β] <;> omega
      refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e) ?_)
      have a1 := abs_le.1 (h2 j); have a2 := abs_le.1 (hu j); have a3 := abs_le.1 hΛ
      have a4 := mul_le_mul_of_nonneg_right hN' hX
      unfold Ranges.NoWrap at hW
      rw [abs_lt]; constructor <;> nlinarith
    rw [show sumX l = u + Λ w.k from funext key, val_add, val_Λ, add_zero]
  · right
    refine ⟨hy, ?_, fun c => ?_⟩
    · have := congrArg Prod.fst (h3.symm.trans c3)
      simp only [limbs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, add_zero] at this
      rw [map_sub, Prod.fst_sub, this, sub_self]
    · have := h1 c; have := c1 c
      rw [Pi.sub_apply, abs_le]; constructor <;> linarith

theorem closes_sound (hW : p.NoWrap q) (hX : β ≤ p.X) {b : ℤ} (hb : |b| < 2 ^ 63) (root : Witness ι)
    (levels : List (List (Transfer ι V q))) : ∀ l, (∀ o ∈ l, Open K p o) → Closes K p b root l levels →
    (l.map fun o => val o.x).sum = b ∨ ∃ y ∈ differences root l levels, SolvesSIS K p.N y := by
  induction levels with
  | nil =>
    intro l hl ⟨hN, hc⟩
    rcases one_close hW hl hN (fun j => (lim_lt b j).le.trans hX) hc with h | h
    · left; rw [← val_sumX, h, val_lim hb]
    · exact Or.inr ⟨_, by simp [differences], h⟩
  | cons ts rest ih =>
    intro l hl ⟨hf, ht, hr⟩
    by_cases hy : ∃ t ∈ ts, SolvesSIS K p.N (sumR t.ins - t.w.S)
    · obtain ⟨t, m, h⟩ := hy
      exact Or.inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem m), h⟩
    rcases ih _ (fun o ho => by obtain ⟨t, m, rfl⟩ := List.mem_map.1 ho; exact (ht t m).2.2) hr with h | ⟨y, m, h⟩
    · left
      rw [← h, ← hf, List.map_flatten, List.sum_flatten]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun t m => ?_
      obtain ⟨t1, t2, t3⟩ := ht t m
      have := one_close hW (fun o ho => hl o (hf ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem m, ho⟩)) t1 t3.2.1 t2
      simpa [val_sumX] using this.resolve_right fun h => hy ⟨t, m, h⟩
    · exact Or.inr ⟨y, List.mem_append_right _ m, h⟩

/-- **Theorem 1, given witnesses.** The values of the leaves add up to b over the integers, or the difference
Σ r_i - S at some close is a nonzero vector in the kernel of A with entries of size at most N. -/
theorem balance (hW : p.NoWrap q) (hX : β ≤ p.X) (B : Bundle ι V q) (h : B.Valid K p) :
    (B.leaves.map (·.1)).sum = B.b ∨ ∃ y ∈ B.differences, SolvesSIS K p.N y := by
  obtain ⟨hb, hl, hc⟩ := h
  have := closes_sound hW hX hb B.root B.levels _
    (fun o ho => by obtain ⟨t, m, rfl⟩ := List.mem_map.1 ho; exact (hl t m).1) hc
  rw [List.map_map] at this
  rwa [← List.map_congr_left fun l m => (hl l m).2]

/-- Check (G) on a foreign group of n inputs with sum C, without the bound on the value. -/
def CheckG (K : (ι → ℤ) →+ Out V q) (n : ℕ) (C : Out V q) (R : ι → ℤ) (x : Fin 4 → ℤ) : Prop :=
  InRange n R ∧ Bdd (n * Xb) x ∧ C = K R + limbs V q x

/-- **Lemma 1, completeness of a close.** Honest inputs l and a foreign group that passes (G), at most N in all, whose
limbs have the value of u: the summed randomness and some carries satisfy Cl. -/
theorem close_complete {N : ℕ} (hN : (N : ℤ) ≤ β - 2) {l : List (Opened ι V q)} (hl : ∀ o ∈ l, Open K (.std N) o)
    {n : ℕ} {C : Out V q} {R : ι → ℤ} {x : Fin 4 → ℤ} (hG : CheckG K n C R x) (hn : l.length + n ≤ N)
    {u : Fin 4 → ℤ} (hu : Bdd Xb u) (hv : val (sumX l) + val x = val u) :
    ∃ k, Cl K (.std N) (sumCv l + C) u ⟨sumR l + R, k⟩ := by
  obtain ⟨h1, h2, h3⟩ := open_sum hl
  obtain ⟨g1, g2, g3⟩ := hG
  have hn' : (l.length : ℤ) + n ≤ N := by exact_mod_cast hn
  obtain ⟨k, hk, e⟩ := carries hN (D := sumX l + x - u) (by rw [val_sub, val_add, hv, sub_self]) fun j => by
    have a1 := abs_le.1 (h2 j); have a2 := abs_le.1 (hu j); have a3 := abs_le.1 (g2 j)
    simp only [Ranges.std, Xb, β, Pi.sub_apply, Pi.add_apply, abs_le] at *
    omega
  refine ⟨k, fun c => ?_, hk, ?_⟩
  · have := h1 c; have := g1 c
    simp only [Ranges.std, Pi.add_apply]; constructor <;> linarith
  · simp only [← e, add_sub_cancel, h3, g3, map_add]; abel

#print axioms balance
#print axioms close_complete
end LatticeCommitment

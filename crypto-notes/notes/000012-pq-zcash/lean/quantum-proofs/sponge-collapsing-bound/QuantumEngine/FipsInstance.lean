import QuantumEngine.SpongePermutationGame
import Fips202
/-! The sponge of FIPS 202 fits the model. -/
open Finset Classical
noncomputable section
namespace Fips202
open QueryEngine.IdealPermModel
variable {b r d ℓ : ℕ}
/-- A permutation of b-bit strings, on lists. -/
def on (σ : Equiv.Perm (Bits b)) (l : Str) : Str := List.ofFn (σ fun i => l.getD i 0)
/-- The inputs that pad to at most ℓ blocks. -/
def Msg (r ℓ : ℕ) := {N : Str // N.length + 2 ≤ ℓ * r}
instance : Fintype (Msg r ℓ) :=
  ((List.finite_length_le (ZMod 2) (ℓ * r)).subset fun _ (h : _ + 2 ≤ _) => (Nat.le_add_right _ 2).trans h).fintype
/-- The d-bit digest. -/
def digest (r ℓ d : ℕ) (σ : Equiv.Perm (Bits b)) (N : Msg r ℓ) : Bits d := fun i => (sponge b r (on σ) N.1 d).getD i 0

def toB (b : ℕ) (l : Str) : Bits b := fun i => l.getD i 0
def pad (b : ℕ) (N : Msg r ℓ) : List (Bits b) := ((blocks r N.1).map (toB b)).reverse
def spg (ℓ : ℕ) (h : r ≤ b) (hd : d ≤ r) : Spg (Bits b) (Bits (b - r)) (Bits d) :=
  bitSpg ⟨fun i => ⟨r + i, by omega⟩, fun _ _ e => Fin.ext (by simpa using e)⟩ (Fin.castLEEmb (hd.trans h)) 0 ℓ
theorem padded (r0 : 0 < r) (N : Str) : ∃ n, (N ++ pad101 r N.length).length = n * r ∧ N.length + 2 ≤ n * r ∧ n * r < N.length + 2 + r := by
  have a := Int.emod_nonneg (-(N.length : ℤ) - 2) (show (r : ℤ) ≠ 0 by omega)
  have c := Int.emod_lt_of_pos (-(N.length : ℤ) - 2) (show (0 : ℤ) < r by omega)
  have e : r ∣ (N ++ pad101 r N.length).length := Int.natCast_dvd_natCast.1 ⟨-((-(N.length : ℤ) - 2) / r), by
    have := Int.emod_add_mul_ediv (-(N.length : ℤ) - 2) r
    simp only [pad101_eq, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    push_cast; rw [Int.toNat_of_nonneg a]; linarith⟩
  obtain ⟨n, e⟩ := e
  refine ⟨n, e.trans (mul_comm _ _), ?_⟩
  rw [mul_comm, ← e]
  simp only [pad101_eq, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega
theorem unpad {N N' : Str} {j j' : ℕ} (h : N ++ (1 :: List.replicate j 0 ++ [1]) = N' ++ (1 :: List.replicate j' 0 ++ [1])) : N = N' := by
  have k : ∀ (j j' : ℕ) (A A' : Str), List.replicate j 0 ++ 1 :: A = List.replicate j' 0 ++ 1 :: A' → A = A' := fun j => by
    induction j with
    | zero => rintro (_ | j') A A' h <;> simp_all [List.replicate_succ]
    | succ j ih =>
      rintro (_ | j') A A' h
      · simp [List.replicate_succ] at h
      · exact ih j' A A' (by simpa [List.replicate_succ] using h)
  exact List.reverse_injective (k j j' _ _ (by simpa using congrArg List.reverse h))
theorem block_len (r0 : 0 < r) (N : Str) : ∀ P ∈ blocks r N, P.length = r := fun P h => by
  obtain ⟨n, e, -⟩ := padded r0 N
  simp only [blocks, e, Nat.mul_div_cancel _ r0, List.mem_map, List.mem_range] at h
  obtain ⟨i, h, rfl⟩ := h
  have := Nat.mul_le_mul_right r (show i + 1 ≤ n from h)
  rw [List.length_take, List.length_drop, e, Nat.succ_mul] at *
  omega
theorem pad_ok (r0 : 0 < r) (h : r ≤ b) (hd : d ≤ r) : (spg ℓ h hd).Flat (1 / 2 ^ d) (1 / 2 ^ (b - r)) ∧ (spg ℓ h hd).Pad (pad b : Msg r ℓ → _) := by
  refine (bit_ok (In := Msg r ℓ) _ _ 0 ℓ).imp_right fun k => k _ (fun N N' e => ?_) fun N => ?_
  · obtain ⟨n, a, -⟩ := padded r0 N.1
    obtain ⟨n', a', -⟩ := padded r0 N'.1
    have e := List.reverse_injective e
    simp only [blocks, a, a', Nat.mul_div_cancel _ r0, List.map_map] at e
    obtain rfl : n = n' := by simpa using congrArg List.length e
    refine Subtype.ext (unpad ((congrArg _ (pad101_eq r _)).symm.trans ((List.ext_getElem (a.trans a'.symm) fun i h1 h2 => ?_).trans (congrArg _ (pad101_eq r _)))))
    have m := Nat.mod_lt i r0
    have := congrFun (List.map_inj_left.1 e (i / r) (List.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← a]; exact h1))))
      ⟨i % r, by omega⟩
    simp only [Function.comp, toB, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt m, List.getElem?_drop, Nat.div_add_mod'] at this
    rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  · obtain ⟨n, a, c, e⟩ := padded r0 N.1
    have l : (pad b N).length = n := by simp only [pad, blocks, a, Nat.mul_div_cancel _ r0, List.length_reverse, List.length_map, List.length_range]
    have := N.2
    refine ⟨fun z => by rw [z] at l; simp [← l] at c, l ▸ Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (a := r) (by
      rw [Nat.succ_mul]; omega) r0.le), fun m hm i => ?_⟩
    obtain ⟨P, x, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    exact List.getD_eq_default _ _ (by rw [block_len r0 _ P x]; exact Nat.le_add_right _ _)
theorem absorb (h : r ≤ b) (hd : d ≤ r) (σ : Equiv.Perm (Bits b)) (Ps : List Str) (l : ∀ P ∈ Ps, P.length = r) :
    Ps.foldl (fun S P => on σ (List.zipWith (· + ·) S (P ++ List.replicate (b - r) 0))) (List.replicate b 0)
      = List.ofFn ((spg ℓ h hd).en ((spg ℓ h hd).chain σ (Ps.map (toB b)).reverse)) := by
  induction Ps using List.reverseRecOn with
  | nil => exact (List.ofFn_const b 0).symm
  | append_singleton Ps P ih =>
    have lp := l P (by simp)
    rw [List.foldl_append, ih fun Q q => l Q (by simp [q]), List.map_append, List.reverse_append]
    refine congrArg (fun v => List.ofFn (σ v)) (funext fun i => ?_)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith, List.getElem_ofFn]
    refine congrArg _ ?_
    rw [List.getElem_append, toB]
    split_ifs with c
    exacts [(List.getD_eq_getElem _ _ c).symm, by rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]]
theorem digest_eq (r0 : 0 < r) (h : r ≤ b) (hd : d ≤ r) : digest r ℓ d = (spg ℓ h hd).hash (pad b) := by
  funext σ N i
  have := i.2
  have e : (d + r - 1) / r = 1 := (Nat.div_eq_iff r0).2 (by omega)
  simp only [digest, sponge_eq_fast r0 h (f := on σ) (fun _ => List.length_ofFn), Fast.sponge, e, absorb (ℓ := ℓ) h hd σ _ (block_len r0 _), List.range_one, List.flatMap_singleton, Function.iterate_zero, id]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_take, List.getElem_ofFn]
  rfl
end Fips202

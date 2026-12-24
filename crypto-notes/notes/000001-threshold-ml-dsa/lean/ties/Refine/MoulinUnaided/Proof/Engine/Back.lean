import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Bytes
/-! # Own entries read back as they were written -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine
open Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed)
open _root_.Moulin (Fp)
variable {G : Setup} {α β : Type}

theorem flatMap_inj {f h : ℕ → List α} (len : ∀ g, (f g).length = (h g).length) :
    ∀ c, (List.range c).flatMap f = (List.range c).flatMap h → ∀ g < c, f g = h g
  | 0, _, _, hg => absurd hg (Nat.not_lt_zero _)
  | c + 1, e, g, hg => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e (len c)
    rcases (Nat.lt_succ_iff.1 hg).eq_or_lt with rfl | lt
    exacts [e2, flatMap_inj len c e1 g lt]
theorem unpack_packed {b n : ℕ} {x : ℕ → ℤ} (h : ∀ i < n, 0 ≤ x i ∧ x i < 2 ^ b) {i} (hi : i < n) :
    (((Wire.unpack b n (packed b n x)).getD i 0 : ℕ) : ℤ) = x i := by
  have := Wire.unpack_pack (bits := b) (l := List.ofFn fun i : Fin n => (x i).toNat) fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    have := h k k.isLt; zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  rw [List.length_ofFn] at this
  rw [packed, this, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, Int.toNat_of_nonneg (h i hi).1]
theorem residues_back {m n} {x : ℕ → ℤ} (h : ∀ i < n, 0 ≤ x i ∧ x i < value m) {i} (hi : i < n) :
    residuesIn m n (residueBytes m n x) i = x i := by
  obtain ⟨e, r⟩ := residuesIn_of (y := residueBytes m n x) ⟨x, rfl⟩
  generalize residuesIn m n (residueBytes m n x) = y at e r
  have small (z : ℕ → ℤ) (g i) : 0 ≤ z i % prime g ∧ z i % prime g < 2 ^ Nat.size (prime g) :=
    ⟨Int.emod_nonneg _ (prime_pos g).ne', (Int.emod_lt_of_pos _ (prime_pos g)).trans (by exact_mod_cast Nat.lt_size_self _)⟩
  have same : y i ≡ x i [ZMOD value m] := crt m fun g hg => by
    have := flatMap_inj (fun g => by simp only [packed, Wire.pack, List.length_ofFn]) _ e g hg
    exact (unpack_packed (fun i _ => small y _ i) hi).symm.trans (this ▸ unpack_packed (fun i _ => small x _ i) hi)
  rwa [Int.ModEq, Int.emod_eq_of_lt (r i).1 (r i).2, Int.emod_eq_of_lt (h i hi).1 (h i hi).2] at same
theorem elem_back {d n : ℕ} (hd : Stride d) {v : Fin n → O} (hv : ∀ e, In d (v e)) {x : ℕ → ℤ}
    (h : ∀ i < 16384 / d * n, x i = coefs d (nth v) i) (e : Fin n) : elem d x e = v e := by
  have at' : nth v e = v e := by simp [nth]
  rw [← at', ← elem_coefs hd (v := nth v) (at' ▸ hv e), elem, elem]
  exact poly_congr d fun i hi => h _ ((Nat.add_lt_add_left hi _).trans_le (by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ e.isLt))
theorem res_back {m} {d n : ℕ} (hd : Stride d) {v : Fin n → O} (hv : ∀ e, In d (v e)) (h : ∀ e i, 0 ≤ co (v e) i ∧ co (v e) i < value m) (e : Fin n) :
    elem d (residuesIn m (16384 / d * n) (res m d n v)) e = v e :=
  elem_back hd hv (fun i hi => residues_back (fun k _ => by
    unfold coefs nth; split
    exacts [h _ _, by rw [co_zero]; exact ⟨le_rfl, value_pos m⟩]) hi) e
theorem pos_back {v : Fin 6 → O} (hv : ∀ e, In 16 (v e)) (e : Fin 6) :
    elem 16 (residuesIn .Q3 6144 (res .Q3 16 6 fun e => pos Q0 (v e))) e = pos Q0 (v e) :=
  res_back (m := .Q3) (.inr (.inl rfl)) (fun e => (In_iff (by norm_num)).2 fun i hi => by
    rw [co_pos_eq, (In_iff (by norm_num)).1 (hv e) i hi, Int.zero_emod]) (fun e i => by
      have p := value_pos .Q3
      rw [co_pos_eq, value_eq.2.2.1] at *; exact ⟨Int.emod_nonneg _ p.ne', Int.emod_lt_of_pos _ p⟩) e
theorem shifted_back {v : Fin 6 → O} (hv : ∀ e, In 16 (v e)) (small : ∀ e, Moulin.Engine.size (v e) ≤ 4600) (e : Fin 6) :
    elem 16 (fun n => sumsIn 1 14 6144 (shifted 14 6144 (coefs 16 (nth v))) n - 2 ^ 13) e = v e :=
  elem_back (.inr (.inl rfl)) hv (fun i hi => by
    rw [sumsIn, Nat.clog_one_right, add_zero, shifted, unpack_packed (fun k _ => ?_) hi]; · norm_num
    have : (coefs 16 (nth v) k).natAbs ≤ 4600 := by
      unfold coefs nth; split
      exacts [(Moulin.Engine.natAbs_le_size _ _).trans (small _), by rw [co_zero]; norm_num]
    omega) e
end Refine.MoulinUnaided.Engine

import Refine.MoulinLines.Proof.Base
/-! # The quadratic character -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-- The table of the character after the squares of 1, .., k - 1 are marked. -/
def marked (p k a : ℕ) : ℤ := if ∃ i ∈ Ico 1 k, i * i % p = a then 1 else if a = 0 then 0 else -1
theorem marked_succ {p k : ℕ} (hk : 1 ≤ k) (a : ℕ) : marked p (k + 1) a = if k * k % p = a then 1 else marked p k a := by
  unfold marked
  by_cases c : k * k % p = a
  · rw [if_pos c, if_pos ⟨k, mem_Ico.2 ⟨hk, by omega⟩, c⟩]
  · rw [if_neg c]
    refine if_congr ⟨fun ⟨i, hi, e⟩ => ⟨i, ?_, e⟩, fun ⟨i, hi, e⟩ => ⟨i, ?_, e⟩⟩ rfl rfl
    · have : i ≠ k := fun h => c (h ▸ e)
      rw [mem_Ico] at hi ⊢; omega
    · rw [mem_Ico] at hi ⊢; omega
theorem marked_all {p a : ℕ} (hp : p.Prime) (ha : a < p) : marked p (p / 2 + 1) a = jacobiSym a p := by
  have := Fact.mk hp
  have two := hp.two_le
  unfold marked
  split
  · next h =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [mem_Ico] at hi
    have co : Nat.Coprime i p := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
    rw [Int.natCast_mod, ← jacobiSym.mod_left, Nat.cast_mul, ← sq, jacobiSym.sq_one' (by simpa using co)]
  split
  · next h => rw [h, Nat.cast_zero, jacobiSym.zero_left (by omega)]
  · next h h0 =>
    rw [← jacobiSym.legendreSym.to_jacobiSym, eq_comm, legendreSym.eq_neg_one_iff]
    rintro ⟨x, hx⟩
    rw [Int.cast_natCast] at hx
    have e : ((x.valMinAbs.natAbs * x.valMinAbs.natAbs : ℕ) : ZMod p) = a := by
      rw [Nat.cast_mul, ZMod.natCast_natAbs_valMinAbs, hx]; split <;> ring
    have e' := (ZMod.natCast_eq_natCast_iff' ..).1 e
    rw [Nat.mod_eq_of_lt ha] at e'
    refine h ⟨_, mem_Ico.2 ⟨Nat.pos_of_ne_zero fun z => h0 ?_, Nat.lt_succ_of_le (ZMod.natAbs_valMinAbs_le x)⟩, e'⟩
    rw [← e', z, zero_mul, Nat.zero_mod]

theorem character_spec (h64 : Words64) (p : Usize) (hp : p.val.Prime) (_h2 : p.val ≠ 2) (hl : p.val < 2 ^ 32) :
    paley.character p ⦃ r => ints r.val = (List.range p.val).map fun a : ℕ => jacobiSym a p.val ⦄ := by
  have big := usize_max h64
  have two := hp.two_le
  unfold paley.character paley.character_loop
  step with alloc.vec.from_elem_spec as ⟨c, hc, hc'⟩
  step as ⟨x, back, hx, hback⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine Circ.span_loop _ (fun k (s : alloc.vec.Vec I8) => ints s.val = (List.range p.val).map (marked p.val k)) _ _ _ _
    (by simp [hj]) ?_ ?_ ?_
  · rw [hback, alloc.vec.Vec.set_val_eq, hc]
    refine List.ext_getElem (by simp [ints]) fun a h1 h2 => ?_
    by_cases z : a = 0 <;> simp [ints, marked, z, Ne.symm]
  · intro k it it' s h1 hk e hs
    have len : s.val.length = p.val := by simpa [ints] using congrArg List.length hs
    have sq : k.val * k.val ≤ 2 ^ 32 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    have wide (x : Usize) : (UScalar.cast .U64 x).val = x.val := by scalar_tac
    unfold paley.character_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    have fits : (UScalar.cast .U64 k).val * (UScalar.cast .U64 k).val ≤ U64.max := by rw [wide]; scalar_tac
    have pos : (UScalar.cast .U64 p).val ≠ 0 := by rw [wide]; omega
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    rw [wide] at hu hw
    have lt : w.val < p.val := hw ▸ Nat.mod_lt _ (by omega)
    have hv : (UScalar.cast .Usize w).val = u.val % p.val := by rw [← hw]; scalar_tac
    generalize UScalar.cast .Usize w = v at hv
    step as ⟨y, put, hy, hput⟩
    refine ⟨_, rfl, ?_⟩
    rw [hput, alloc.vec.Vec.set_val_eq, ints, List.map_set, ← ints, hs]
    refine List.ext_getElem (by simp) fun a _ _ => ?_
    rw [List.getElem_set, List.getElem_map, List.getElem_map, List.getElem_range, marked_succ h1, hv, hu]
    rfl
  · intro it it' s e hs
    unfold paley.character_loop.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.trans (List.map_congr_left fun a ha => ?_)⟩
    rw [hj, hi]; exact marked_all hp (List.mem_range.1 ha)
end Refine.MoulinLines

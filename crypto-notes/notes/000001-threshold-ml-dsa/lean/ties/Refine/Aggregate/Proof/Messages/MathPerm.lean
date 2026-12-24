import Aggregate.Circuit.Statement.Fidelity.Join
import Aggregate.Honest.Proof.Permutation
import Refine.Aggregate.Proof.Rounds.MathLane
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Refine.Aggregate.Math.Keccak
namespace Refine.Aggregate.Math.Sponge
open Refine.Aggregate.Math.Keccak Aggregate.Iop Aggregate.Iop.Fidelity

noncomputable def kw (w : Lane) : K := Fields.word w.toNat
def lanes (A : Keccak.State) : Aggregate.Honest.Permutation.Lanes := fun x y => Keccak.lane A (x.val + 5 * y.val)

theorem cell_eq (A : Keccak.State) (x y : ℕ) : cell A x y = lanes A (Fin.ofNat 5 x) (Fin.ofNat 5 y) := rfl
theorem lanes_cells (f : ℕ → ℕ → Lane) (x y : Fin 5) : lanes (cells f) x y = f x y := by
  rw [lanes, lane_cells _ _ (by omega)]
  congr 1 <;> omega
theorem of0 (x : Fin 5) : Fin.ofNat 5 x.val = x := by revert x; decide
theorem of1 (x : Fin 5) : Fin.ofNat 5 (x.val + 1) = x + 1 := by revert x; decide
theorem of2 (x : Fin 5) : Fin.ofNat 5 (x.val + 2) = x + 2 := by revert x; decide
theorem of4 (x : Fin 5) : Fin.ofNat 5 (x.val + 4) = x - 1 := by revert x; decide
theorem of3 (x y : Fin 5) : Fin.ofNat 5 (x.val + 3 * y.val) = x + 3 * y := by revert x y; decide
theorem parity_eq (A : Keccak.State) (x : ℕ) : parity A x = Aggregate.Honest.Permutation.col (lanes A) (Fin.ofNat 5 x) := by
  simp only [parity, Aggregate.Honest.Permutation.col, cell_eq, BitVec.xor_assoc]
  rfl
theorem lanes_theta (A : Keccak.State) : lanes (Keccak.theta A) = Aggregate.Honest.Permutation.theta (lanes A) := by
  funext x y
  simp only [Keccak.theta, lanes_cells, Aggregate.Honest.Permutation.theta, parity_eq, cell_eq, of0, of1, of4, BitVec.xor_assoc]
theorem offset_eq : ∀ x y : Fin 5, offset x y = Aggregate.Honest.Permutation.offs.getD (x.val + 5 * y.val) 0 := by decide +kernel
theorem lanes_rho (A : Keccak.State) : lanes (Keccak.rho A) = Aggregate.Honest.Permutation.rho (lanes A) := by
  funext x y
  simp only [Keccak.rho, lanes_cells, Aggregate.Honest.Permutation.rho, cell_eq, of0, offset_eq]
theorem lanes_pi (A : Keccak.State) : lanes (pi A) = Aggregate.Honest.Permutation.pi (lanes A) := by
  funext x y
  simp only [pi, lanes_cells, Aggregate.Honest.Permutation.pi, cell_eq, of0, of3]
theorem lanes_chi (A : Keccak.State) : lanes (Keccak.chi A) = Aggregate.Honest.Permutation.chi (lanes A) := by
  funext x y
  simp only [Keccak.chi, lanes_cells, Aggregate.Honest.Permutation.chi, cell_eq, of0, of1, of2]
theorem lanes_iota (c : ℕ) (A : Keccak.State) : lanes (Keccak.iota (.ofNat 64 c) A) = Aggregate.Honest.Permutation.iota c (lanes A) := by
  funext x y
  simp only [Keccak.iota, lanes, Aggregate.Honest.Permutation.iota, lane_set]
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [Keccak.lane]
  · rw [if_neg h, if_neg (fun e => h ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩)]
    simp
theorem bits_round (c : ℕ) (A : Keccak.State) : Aggregate.Honest.Permutation.bits (lanes (Keccak.round A (.ofNat 64 c))) =
    Aggregate.Iop.Keccak.iota c (Aggregate.Iop.Keccak.chi (piStep (rhoStep (Aggregate.Iop.Keccak.theta (Aggregate.Honest.Permutation.bits (lanes A)))))) := by
  have p : ∀ a, Aggregate.Honest.Permutation.bits (Aggregate.Honest.Permutation.pi a) = piStep (Aggregate.Honest.Permutation.bits a) := fun _ => rfl
  simp only [Keccak.round, lanes_iota, lanes_chi, lanes_pi, lanes_rho, lanes_theta, Aggregate.Honest.Permutation.bits_iota, Aggregate.Honest.Permutation.bits_chi, p,
    Aggregate.Honest.Permutation.bits_rho, Aggregate.Honest.Permutation.bits_theta]
theorem constants_eq : (List.range' (24 - 12) 12).map constant =
    ((List.range 6).map (Aggregate.Iop.Keccak.rc 0) ++ (List.range 6).map (Aggregate.Iop.Keccak.rc 1)).map (BitVec.ofNat 64) := by decide +kernel
theorem bits_half (j : ℕ) (A : Keccak.State) (i : ℕ) :
    Aggregate.Honest.Permutation.bits (lanes ((((List.range i).map (Aggregate.Iop.Keccak.rc j)).map (BitVec.ofNat 64)).foldl Keccak.round A)) =
      run j (Aggregate.Honest.Permutation.bits (lanes A)) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, bits_round, ih, run]
theorem bits_keccakP (A : Keccak.State) :
    Aggregate.Honest.Permutation.bits (lanes (keccakP 12 A)) = run 1 (run 0 (Aggregate.Honest.Permutation.bits (lanes A)) 6) 6 := by
  unfold keccakP
  rw [constants_eq, List.map_append, List.foldl_append, bits_half, bits_half]

theorem bit_kw (w : Lane) (z : Fin 64) : bit β (kw w) z = Aggregate.Honest.Permutation.bz (w.getLsbD z) := bit_word _ _

theorem perm_keccakP (A : Keccak.State) (col : ℕ → K) (h0 : ∀ l < 16, col l = kw (Keccak.lane A l)) (h1 : Keccak.lane A 16 = 0)
    (h2 : ∀ l, 17 ≤ l → l < 25 → col (l - 1) = kw (Keccak.lane A l)) (c : ℕ) (hc : 49 ≤ c ∧ c < 64) :
    perm col c = kw (Keccak.lane (keccakP 12 A) (if c < 56 then c - 49 else c - 39)) := by
  have inj : ∀ a b : K, (∀ z, bit β a z = bit β b z) → a = b := fun a b h =>
    β.repr.injective (Finsupp.ext h)
  refine inj _ _ fun z => ?_
  set l := if c < 56 then c - 49 else c - 39 with hl
  have e : l = (Fin.ofNat 5 l).val + 5 * (Fin.ofNat 5 (l / 5)).val := by
    simp only [Fin.val_ofNat, hl]; split_ifs <;> omega
  have out : ∀ f, bit β (ofBits f) z = f z := fun f => by
    rw [bit, ofBits, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have r : Aggregate.Honest.Permutation.bz ((Keccak.lane (keccakP 12 A) l).getLsbD z) =
      Aggregate.Honest.Permutation.bits (lanes (keccakP 12 A)) (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)) z := by
    rw [Aggregate.Honest.Permutation.bits, lanes, ← e]
  rw [bit_kw, r, bits_keccakP, perm, out, half_form one_lt_two, half_form two_pos]
  refine congrArg (fun B => run 1 (run 0 B 6) 6 (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)) z) ?_
  funext x y z
  have : Aggregate.Iop.Keccak.lane x y < 25 := by unfold Aggregate.Iop.Keccak.lane; omega
  change _ = Aggregate.Honest.Permutation.bz ((Keccak.lane A (Aggregate.Iop.Keccak.lane x y)).getLsbD z)
  generalize Aggregate.Iop.Keccak.lane x y = n at this ⊢
  split_ifs with a b
  · rw [h0 n a, bit_kw]
  · rw [h2 n b this, bit_kw]
  · rw [show n = 16 by omega, h1]; simp [Aggregate.Honest.Permutation.bz]

end Refine.Aggregate.Math.Sponge

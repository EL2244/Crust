import Proof.Shrincs.Bytes
import Proof.Shrincs.Pure
/-! The scheme's plans compute the same results as the recursions on hash values. -/
open Classical
namespace Upgrade.Shrincs.Reference
open ManyKeys Scheme
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (v : Pos → Word)

theorem merkle_congr (h) : ∀ m z i x {p p' : ℕ → Word}, (∀ j < m, p j = p' j) → merkleRoot h m z i x p = merkleRoot h m z i x p'
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, _, _, _, _, _, e => by
    rw [merkleRoot, merkleRoot, e 0 (by omega)]
    exact merkle_congr h m _ _ _ fun j hj => e _ (by omega)
theorem merkle_top (h) : ∀ m z i x p, merkleRoot h (m + 1) z i x p = h (z + m + 1) (i / 2 ^ (m + 1))
    (if i / 2 ^ m % 2 = 1 then ![p m, merkleRoot h m z i x p] else ![merkleRoot h m z i x p, p m])
  | 0, _, _, _, _ => by simp [merkleRoot]
  | m + 1, z, i, x, p => by
    rw [merkleRoot, merkle_top h m, merkleRoot]
    simp only [Nat.div_div_eq_div_mul, ← pow_succ', show z + 1 + m + 1 = z + (m + 1) + 1 by omega]

theorem children (i : ℕ) {f : Fin 2 → Word} {x y} (a : f (fin 2 i) = x) (h : ∀ j, j ≠ fin 2 i → f j = y) :
    f = if i % 2 = 1 then ![y, x] else ![x, y] := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [show fin 2 i = 0 from Fin.ext e] at a h
    rw [ite_eq_right (by omega), ← a, ← h 1 (by decide)]
    funext j; fin_cases j <;> rfl
  · rw [show fin 2 i = 1 from Fin.ext e] at a h
    rw [ite_eq_left e, ← a, ← h 0 (by decide)]
    funext j; fin_cases j <;> rfl

theorem eval_xmssPath (l t) : ∀ m z i x, z + m ≤ 9 → evalP H v (climb (xmssPath l t m z i) x) =
    merkleRoot (xmssHash H l t) m z i (evalP H v x) fun y => v (.xmssNode l t (fin _ (z + y)) (fin _ (i / 2 ^ y ^^^ 1)))
  | 0, _, _, _, _ => rfl
  | m + 1, z, i, x, h => by
    rw [xmssPath, climb, eval_xmssPath l t m _ _ _ (by omega), merkleRoot]
    congr 1
    · refine congrArg (fun x => H (.hash _ x)) (children i (congrArg _ (ite_eq_left rfl)) fun j e =>
        (congrArg _ (ite_eq_right e)).trans (congrArg v ?_))
      have : j.1 < 2 := j.2
      simp [Tw.ins, Tw.ar, Fin.ext_iff, xor_one] at e ⊢; omega
    · funext y; simp only [Nat.div_div_eq_div_mul, ← pow_succ', add_assoc, add_comm 1]
theorem eval_fxmssPath : ∀ m z i x, z + m ≤ 255 → evalP H v (climb (fxmssPath m z i) x) =
    merkleRoot (fxmssHash H) m z i (evalP H v x) fun y => v (.fxmssNode (fin _ (z + y)) (fin _ (i / 2 ^ y ^^^ 1)))
  | 0, _, _, _, _ => rfl
  | m + 1, z, i, x, h => by
    rw [fxmssPath, climb, eval_fxmssPath m _ _ _ (by omega), merkleRoot]
    congr 1
    · refine congrArg (fun x => H (.hash _ x)) (children i (congrArg _ (ite_eq_left rfl)) fun j e =>
        (congrArg _ (ite_eq_right e)).trans (congrArg v ?_))
      have : j.1 < 2 := j.2
      simp [Tw.ins, Tw.ar, Fin.ext_iff, xor_one] at e ⊢; omega
    · funext y; simp only [Nat.div_div_eq_div_mul, ← pow_succ', add_assoc, add_comm 1]
theorem eval_forsPlan (t k i) : ∀ z, evalP H v (forsPlan t k i z) = merkleRoot (forsHash H t k) z 0 i
    (H (.hash (.forsLeaf t k (fin _ i)) fun _ => v (.forsSk t k (fin _ i))))
    fun y => v (.forsNode t k (fin _ y) (fin _ (i / 2 ^ y ^^^ 1)))
  | 0 => rfl
  | z + 1 => by
    rw [merkle_top, ← eval_forsPlan t k i z]
    rw [zero_add]
    exact congrArg (fun x => H (.hash _ x)) (children _ (congrArg _ (ite_eq_left rfl)) fun j e =>
      congrArg (evalP H v) (ite_eq_right e))

theorem eval_chain (k c d) (f : Word → ℕ → Word)
    (hf : ∀ x (j : Fin 15), H (.hash ((scheme n tries).step k c j) fun _ => x) = f x j) (j) (le : d ≤ j) :
    evalP H v (chain k c d j) = (List.range' d (j - d)).foldl f (v ((scheme n tries).link k c d)) := by
  induction j using Fin.induction with
  | zero => obtain rfl : d = 0 := Fin.le_zero_iff.1 le
            rfl
  | succ j ih =>
    rw [chain, Fin.induction_succ]
    split_ifs with e
    · simp [← e, evalP]
    · have : d.val ≤ j.val := by rw [Fin.le_def] at le; simp [Fin.ext_iff] at *; omega
      rw [Fin.val_succ, Nat.succ_sub this, List.range'_concat, List.foldl_concat, evalP, one_mul,
        Nat.add_sub_cancel' this, ← hf]
      exact congrArg (fun x => H (.hash _ fun _ => x)) (ih this)

theorem filter_two (b : Fin 2) : (List.finRange 2).filter (fun j => decide (j ≠ b)) = [b + 1] := by
  revert b; decide
theorem siblings_xmss (l t) : ∀ m z i, z + m ≤ 9 → ((xmssPath l t m z i).flatMap fun e =>
    ((List.finRange _).filter (· ≠ e.2)).map (Tw.ins e.1)) =
      (List.range m).map fun y => .xmssNode l t (fin _ (z + y)) (fin _ (i / 2 ^ y ^^^ 1))
  | 0, _, _, _ => rfl
  | m + 1, z, i, h => by
    rw [xmssPath, List.flatMap_cons, siblings_xmss l t m _ _ (by omega), List.range_succ_eq_map, filter_two]
    simp [Tw.ins, Tw.ar, Fin.ext_iff, xor_one, Fin.val_add, Nat.div_div_eq_div_mul, pow_succ', add_assoc, add_comm 1]; omega
theorem siblings_fxmss : ∀ m z i, z + m ≤ 255 → ((fxmssPath m z i).flatMap fun e =>
    ((List.finRange _).filter (· ≠ e.2)).map (Tw.ins e.1)) =
      (List.range m).map fun y => .fxmssNode (fin _ (z + y)) (fin _ (i / 2 ^ y ^^^ 1))
  | 0, _, _, _ => rfl
  | m + 1, z, i, h => by
    rw [fxmssPath, List.flatMap_cons, siblings_fxmss m _ _ (by omega), List.range_succ_eq_map, filter_two]
    simp [Tw.ins, Tw.ar, Fin.ext_iff, xor_one, Fin.val_add, Nat.div_div_eq_div_mul, pow_succ', add_assoc, add_comm 1]; omega

end Upgrade.Shrincs.Reference

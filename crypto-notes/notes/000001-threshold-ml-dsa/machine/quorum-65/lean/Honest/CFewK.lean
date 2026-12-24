import Honest.CGen
import Honest.CFewKA
/-! A zero source, too few pairs or candidates, or a bad coin in a key generation. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon E2E.PE Fields MM Spec Classical Skel Skel.Dist
open Sig.Circ (numN)

section
variable {R : Par} (h : AllHonest R) (k : R.kind = .keygen)
include h k
theorem dealt_win (m n : Nat) (hn : m + n ≤ 2 ^ 22) (G : (Fin n → FP) → Rat) :
    (unifT (Ix → FP)).E (fun w => G fun i => dealtK R w (m + i)) = (unifT (Fin n → FP)).E G :=
  (dealtK_unif h k (m + n) hn fun a => G fun i => a ⟨m + i, by omega⟩).trans (window m n G)
theorem dealt_point (m : Nat) (hm : m < 2 ^ 22) (c : FP) :
    (unifT (Ix → FP)).E (fun w => ind (decide (dealtK R w m = c))) = 1 / 16291530649 :=
  (dealt_win h k m 1 hm fun a => ind (decide (a 0 = c))).trans (point c)
theorem dealt_tail (m : Nat) {N a b T r j : Nat} (hn : m + N ≤ 2 ^ 22) (hN : N = a * b) (hT : 2 ^ b = T + r) {l : Rat} (h0 : 0 < l) (h1 : l ≤ 1) :
    (unifT (Ix → FP)).E (fun w => if ∀ i, i < N → dealtK R w (m + i) ≠ 0 then
      ind (decide (cntT a (fun i => decide (numN (fun t => bitOf (dealtK R w (m + (b * i + t)))) b < T)) < j + 1)) else 0)
      ≤ (l ^ j)⁻¹ * (((T + r : Nat) : Rat)⁻¹ * (T * l + r)) ^ a := by
  let G : (Fin N → Bool) → Rat := fun g =>
    ind (decide (cntT a (fun i => decide (numN (fun t => ofFin g false (b * i + t)) b < T)) < j + 1))
  refine Rat.le_trans ?_ (Rat.le_trans (signs_le N G fun _ => ind_nonneg _) (tail hN hT h0 h1))
  rw [← dealt_win h k m N hn]
  refine le_of_eq' (E_congr _ fun w => ?_)
  by_cases z : ∀ i, i < N → dealtK R w (m + i) ≠ 0
  · rw [if_pos z, if_pos fun i : Fin N => z i i.isLt]
    refine congrArg (fun c => ind (decide (c < j + 1))) (cntT_congr fun i hi => ?_)
    rw [Sig.Circ.numN_congr (b' := fun t => ofFin (fun i : Fin N => bitOf (dealtK R w (m + i))) false (b * i + t)) fun t ht => by
      unfold ofFin; rw [dif_pos (hN ▸ idx_lt hi ht)]]
  · rw [if_neg z, if_neg fun x => z fun i hi => x ⟨i, hi⟩]
end

theorem sum_numN (b : Nat → Bool) : ∀ n, ((List.range n).map fun t => 2 ^ t * (b t).toNat).sum = numN b n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_numN b n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; rfl
theorem two_bits (b : Nat → Bool) : decide (numN b 2 < 3) = !(b 0 && b 1) := by
  have : numN b 2 = 0 + 2 ^ 0 * (b 0).toNat + 2 ^ 1 * (b 1).toNat := rfl
  rw [this]; cases h0 : b 0 <;> cases h1 : b 1 <;> decide
/-- The number of hits of p below n, and the mark of a low count on values that are not 0. -/
noncomputable def hits (n : Nat) (p : Nat → Prop) : Rat := Skel.lsum (List.range n) fun i => ind (decide (p i))
noncomputable def low (x : Nat → FP) (m N a b T j : Nat) : Rat := if ∀ i, i < N → x (m + i) ≠ 0 then
  ind (decide (cntT a (fun i => decide (numN (fun t => bitOf (x (m + (b * i + t)))) b < T)) < j + 1)) else 0
theorem hits_nonneg (n : Nat) (p : Nat → Prop) : 0 ≤ hits n p := lsum_nonneg fun _ _ => ind_nonneg _
theorem low_nonneg (x : Nat → FP) (m N a b T j : Nat) : 0 ≤ low x m N a b T j := by
  unfold low; split; exact ind_nonneg _; exact Rat.le_refl
theorem hits_one {n m : Nat} {p : Nat → Prop} (hm : m < n) (hp : p m) : 1 ≤ hits n p := by
  have := le_lsum_of_mem (u := List.range n) (f := fun i => ind (decide (p i))) (fun _ _ => ind_nonneg _) (List.mem_range.2 hm)
  rw [decide_eq_true hp] at this; exact this
theorem low_one {x : Nat → FP} {m N a b T j : Nat} (z : ∀ i, i < N → x (m + i) ≠ 0)
    (c : cntT a (fun i => decide (numN (fun t => bitOf (x (m + (b * i + t)))) b < T)) < j + 1) : 1 ≤ low x m N a b T j := by
  unfold low; rw [if_pos z, decide_eq_true c]; exact Rat.le_refl
theorem E_hits {α : Type} (d : Dist α) (n : Nat) (p : α → Nat → Prop) (c : Rat) (h : ∀ i, i < n → d.E (fun w => ind (decide (p w i))) = c) :
    d.E (fun w => hits n (p w)) = n * c := by
  unfold hits
  rw [E_lsum, Skel.lsum_congr fun i hi => h i (List.mem_range.1 hi), Skel.lsum_const, List.length_range]
theorem kept_eq (x : Nat → FP) (n : Nat) : cntT n (fun i => decide (numN (fun t => bitOf (x (0 + (2 * i + t)))) 2 < 3)) =
    ((List.range n).filter fun j => !(bitOf (x (2 * j)) && bitOf (x (2 * j + 1)))).length := by
  unfold cntT; simp only [two_bits, Nat.zero_add, Nat.add_zero]
theorem cand_eq (x : Nat → FP) (n m b T : Nat) : cntT n (fun i => decide (numN (fun t => bitOf (x (m + (b * i + t)))) b < T)) =
    ((List.range n).filter fun c => ((List.range b).map fun t => 2 ^ t * (bitOf (x (m + b * c + t))).toNat).sum < T).length := by
  unfold cntT; simp only [sum_numN, Nat.add_assoc]
theorem coin_eq {x : Nat → FP} {o : Nat} {e : EP} (h : eltAt XP x o = e) : x o = XP.coord e 0 := by
  rw [← h]; exact (XP.coord_ofCoords (fun k => x (o + k)) 0 (by rw [spec_fields.1.1]; omega)).symm
theorem ind_le_four {p : Prop} {a b c d : Rat} (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h3 : 0 ≤ c) (h4 : 0 ≤ d) (h : p → 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) :
    ind (decide p) ≤ a + b + c + d := by
  by_cases f : p
  · have := h f; rw [decide_eq_true f]; show (1 : Rat) ≤ _; grind
  · rw [decide_eq_false f]; show (0 : Rat) ≤ _; grind
theorem dealt_low {R : Par} (h : AllHonest R) (k : R.kind = .keygen) (m : Nat) {N a b T r j : Nat} (hn : m + N ≤ 2 ^ 22) (hN : N = a * b)
    (hT : 2 ^ b = T + r) {l : Rat} (h0 : 0 < l) (h1 : l ≤ 1) : (unifT (Ix → FP)).E (fun w => low (dealtK R w) m N a b T j)
      ≤ (l ^ j)⁻¹ * (((T + r : Nat) : Rat)⁻¹ * (T * l + r)) ^ a := dealt_tail h k m hn hN hT h0 h1
theorem dealt_pt {R : Par} (h : AllHonest R) (k : R.kind = .keygen) (m : Nat) (hm : m < 2 ^ 22) (c : FP) :
    (unifT (Ix → FP)).E (fun w => ind (@decide (dealtK R w m = c) (propDecidable _))) = 1 / 16291530649 :=
  (E_congr _ fun _ => congrArg ind (congrArg (@decide _) (Subsingleton.elim _ _))).trans (dealt_point h k m hm c)
attribute [local irreducible] hits low dealtK cntT
theorem few_le (R : Par) (w : Ix → FP) : ind (decide (FewK R w)) ≤ hits 18728 (fun n => dealtK R w n = 0) + low (dealtK R w) 0 15600 7800 2 3 5631 +
    low (dealtK R w) 15600 3128 92 34 16291530649 72 + hits 329 fun j => dealtK R w 27938 = XP.coord (XP.emb (nat (j + 1))) 0 := by
  refine ind_le_four (hits_nonneg ..) (low_nonneg ..) (low_nonneg ..) (hits_nonneg ..) fun f => ?_
  by_cases z : ∃ n, n < 18728 ∧ dealtK R w n = 0
  · obtain ⟨n, hn, e⟩ := z
    exact .inl (hits_one hn e)
  · rcases f with f | f | f | ⟨j, j1, j2, e⟩
    · exact absurd f z
    · refine .inr (.inl (low_one (fun i hi x => z ⟨_, by omega, x⟩) ?_))
      rw [kept_eq]; unfold keptK at f; exact f
    · refine .inr (.inr (.inl (low_one (fun i hi x => z ⟨_, by omega, x⟩) ?_)))
      rw [cand_eq]; unfold candK at f; exact f
    · refine .inr (.inr (.inr (hits_one (m := j - 1) (by omega) ?_)))
      rw [show j - 1 + 1 = j by omega]
      exact coin_eq e
theorem four_le {a b c d b' c' z : Rat} (hb : b ≤ b') (hc : c ≤ c') (h : a + b' + c' + d ≤ z) : a + b + c + d ≤ z := by grind

theorem fewK_le (R : Par) (h : AllHonest R) (k : R.kind = .keygen) : (unifT (Ix → FP)).Pr (fun w => decide (FewK R w)) ≤ 1 / 2 ^ 19 := by
  have ea := E_hits (unifT (Ix → FP)) 18728 (fun w n => dealtK R w n = 0) _ fun n hn => dealt_pt h k n (Nat.lt_trans hn (by decide)) 0
  have ed := E_hits (unifT (Ix → FP)) 329 (fun w j => dealtK R w 27938 = XP.coord (XP.emb (nat (j + 1))) 0) _ fun j _ =>
    dealt_pt h k 27938 (by omega) _
  have eb := dealt_low h k 0 (N := 15600) (a := 7800) (b := 2) (T := 3) (r := 1) (j := 5631) (by omega) (by omega) (by omega) (l := 13 / 15)
    (by decide +kernel) (by decide +kernel)
  have ec := dealt_low h k 15600 (N := 3128) (a := 92) (b := 34) (T := 16291530649) (r := 888338535) (j := 72) (by omega) (by omega) (by omega)
    (l := 1 / 5) (by decide +kernel) (by decide +kernel)
  have nb : (((13 : Rat) / 15) ^ 5631)⁻¹ * (((3 + 1 : Nat) : Rat)⁻¹ * (((3 : Nat) : Rat) * (13 / 15) + ((1 : Nat) : Rat))) ^ 7800 ≤ 2 / 10 ^ 7 := by
    decide +kernel
  have nc : (((1 : Rat) / 5) ^ 72)⁻¹ * (((16291530649 + 888338535 : Nat) : Rat)⁻¹ *
      (((16291530649 : Nat) : Rat) * (1 / 5) + ((888338535 : Nat) : Rat))) ^ 92 ≤ 4 / 10 ^ 7 := by decide +kernel
  have fin : ((18728 : Nat) : Rat) * (1 / 16291530649) + 2 / 10 ^ 7 + 4 / 10 ^ 7 + ((329 : Nat) : Rat) * (1 / 16291530649) ≤ 1 / 2 ^ 19 := by
    decide +kernel
  refine Rat.le_trans (E_mono _ (few_le R)) ?_
  rw [E_add, E_add, E_add, ea, ed]
  exact four_le (Rat.le_trans eb nb) (Rat.le_trans ec nc) fin
end Threshold.Moulin.Hon

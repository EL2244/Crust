import Rep3.Circuit.KeccakForm
import Rep3.Spec.Programs
import Faest.Proof.Bits
/-! `H₅` is ten bits of 24 rounds on one block. -/
namespace Faest.Rep3.Keccak
variable {A B : Cube} {i n : Nat}

def Same (A B : Cube) : Prop := ∀ i, i < 1600 → A i = B i

def after (A : Cube) : Nat → Cube
  | 0 => A
  | n + 1 => round n (after A n)

theorem chi_eq (A : Cube) (i) : chi A i = ((A (along 1 i) && A (along 2 i)) ^^ linearPart A i) :=
  (by decide : ∀ a b c : Bool, (a ^^ (!b && c)) = ((b && c) ^^ (a ^^ c))) (A (along 0 i)) (A (along 1 i)) (A (along 2 i))

theorem linear_eq (A : Cube) (i) : linear A i = (sources i).foldr (fun j b => A j ^^ b) false := by
  have : ∀ k, theta A k = (cube (fun x y z => index x y z :: [0, 1, 2, 3, 4].flatMap fun y' =>
      [index (x + 4) y' z, index (x + 1) y' (z + 63)]) k).foldr (fun j b => A j ^^ b) false := fun k => by
    simp only [theta, cube, column, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.foldr, Bool.xor_false]
    have : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
    have : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
    ac_rfl
  exact this _

theorem sources_lt {j} (h : j ∈ sources i) : j < 1600 := by
  have lt (x y z) : index x y z < 1600 := by unfold index; omega
  simp only [sources, cube, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with h | ⟨_, _, h | h⟩ <;> rw [h] <;> exact lt ..

theorem linear_congr (h : ∀ j ∈ sources i, A j = B j) : linear A i = linear B i := by
  simp only [linear_eq]
  generalize sources i = l at h
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr, h a (.head _), ih fun j hj => h j (.tail _ hj)]

theorem linear_xor (A B : Cube) (i) : linear (fun j => A j ^^ B j) i = (linear A i ^^ linear B i) := by
  simp only [linear_eq]
  induction sources i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr, ih]
    exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))) _ _ _ _

theorem linear_zero (i) : linear (fun _ => false) i = false := by
  simpa only [Bool.xor_self] using linear_xor (fun _ => false) (fun _ => false) i

theorem Same.linear (h : Same A B) : linear A = linear B := funext fun _ => linear_congr fun j hj => h j (sources_lt hj)
theorem Same.round (h : Same A B) : round n A = round n B := by unfold Keccak.round; rw [h.linear]

theorem mem_everywhere : i ∈ everywhere ↔ i < 1600 := List.mem_range

theorem mem_lateAnds {j} : j ∈ lateAnds ↔ ∃ i, i < 10 ∧ ∃ k, k < 3 ∧ j ∈ sources (along k i) := by
  simp only [lateAnds, List.mem_eraseDups, List.mem_flatMap, List.mem_range]

theorem round_late (h : ∀ j ∈ lateAnds, A j = B j) (hi : i < 10) : round n A i = round n B i := by
  have (k) (hk : k < 3) := linear_congr (i := along k i) fun j hj => h j (mem_lateAnds.2 ⟨i, hi, k, hk, hj⟩)
  simp only [round, iota, chi_eq, linearPart, this 0 (by omega), this 1 (by omega), this 2 (by omega)]

theorem first_ands (h : ∀ j, ¬ (160 ≤ j ∧ j < 288) → A j = false) (hi : i < 1600) :
    i ∈ firstAnds ∨ (linear A (along 1 i) && linear A (along 2 i)) = false := by
  have (k) (hk : seesLabel k = false) : linear A k = false :=
    (linear_congr fun j hj => h j fun c => List.any_eq_false.1 hk j hj (decide_eq_true c)).trans (linear_zero k)
  rw [firstAnds, List.mem_filter, mem_everywhere]
  cases a : seesLabel (along 1 i)
  · simp [this _ a]
  cases b : seesLabel (along 2 i)
  · simp [this _ b]
  · exact .inl ⟨hi, rfl⟩

theorem shiftedChi_eq {m r image : Cube} (h : image i = chi r i) : shiftedChi m r image i = chi (fun j => m j ^^ r j) i := by
  simp only [shiftedChi, h, chi_eq, linearPart]
  generalize m (along 0 i) = a, m (along 1 i) = b, m (along 2 i) = c, r (along 0 i) = a', r (along 1 i) = b', r (along 2 i) = c'
  revert a b c a' b' c'; decide

theorem getElem?_tab (A : Cube) (h : i < n) : (tab n A)[i]? = some (A i) := by simp [tab, h]

theorem load_store (A : Cube) : Same (load (store A)) A := fun i hi => by
  rw [load, store, Array.getD_eq_getD_getElem?, List.getElem?_toArray, getElem?_tab A hi]; rfl

theorem load_keccakF {S} (h : Same (load S) A) : Same (load (keccakF S)) (after A 24) := by
  unfold keccakF
  generalize 24 = n
  induction n with
  | zero => exact h
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih.round, after]; exact load_store _

theorem load_absorb {P : Bits} (h : P.length = rate) : Same (load (absorb P)) (after (P.getD · false) 24) := by
  rw [absorb, h, Nat.div_self (by decide), List.range_one, List.foldl_cons, List.foldl_nil]
  refine load_keccakF fun i hi => ?_
  rw [load_store _ i hi]
  by_cases c : i < rate <;> simp [load, c, h]

theorem getD_squeeze (S) {d} (hd : i < d) (hr : i < rate) : (squeeze S d).getD i false = load S i := by
  rw [squeeze, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hd, List.range_succ_eq_map, List.flatMap_cons,
    List.getElem?_append_left (by simpa [tab] using hr), getElem?_tab _ hr, Nat.repeat, Option.getD_some]

theorem getD_insert (p q : Bits) (x : BitVec n) (i) : (p ++ (toBits x ++ q)).getD i false =
    ((p ++ (toBits (0 : BitVec n) ++ q)).getD i false ^^ (p.length ≤ i && x.getLsbD (i - p.length))) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, toBits_length]
  split
  next h => simp [Nat.not_le.2 h]
  next h =>
    split
    next k => simp [toBits, k, Nat.not_lt.1 h]
    next k => simp [BitVec.getLsbD_of_ge x _ (Nat.not_lt.1 k)]

def value (h : Held Cube) (s : State) : Cube := fun i => h.m s i ^^ h.r s i

theorem h5_eq {C : Ctx} {H : Query → C.Ans} (hl : C.P.lam = 128) (hH : IsShake H) (iv e) (lab : Sec C.Key) (s) (hi : i < 10) :
    (withHash H (C.h5 iv e (lab s))).getLsbD i = after (value (block C iv e lab) s) 24 i := by
  have e1 : withHash H (C.h5 iv e (lab s)) = (H ⟨.H5, C.h5Input iv e (lab s)⟩).setWidth 10 := rfl
  have hM : i < C.P.M := by unfold Params.M; omega
  have len : (C.h5Input iv e (lab s) ++ toBits (domain .H5)).length = 296 := by simp [Ctx.h5Input, hl]
  have e2 : value (block C iv e lab) s = fun i => (C.h5Input iv e (lab s) ++ toBits (domain .H5) ++ padding 296).getD i false := by
    funext i
    have := getD_insert (toBits iv ++ toBits (BitVec.ofNat 32 e)) (toBits (domain .H5) ++ padding 296) (lab s) i
    simp only [List.length_append, toBits_length, Nat.reduceAdd, ← List.append_assoc] at this
    simp only [value, block, Ctx.h5Input, this]
  rw [e1, hH, BitVec.getLsbD_setWidth, shakeHash, ← KeccakForm.shake128_eq, getLsbD_ofBits, decide_eq_true hi, decide_eq_true hM, Bool.true_and, Bool.true_and,
    shake128, getD_squeeze _ hM (by unfold rate; omega), len, e2]
  refine load_absorb ?_ i (by omega)
  rw [List.length_append, len, padding, List.length_append, List.length_append, List.length_replicate]; rfl

end Faest.Rep3.Keccak

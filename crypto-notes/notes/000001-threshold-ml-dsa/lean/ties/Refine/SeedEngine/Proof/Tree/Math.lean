import Refine.SeedEngine.Proof.Tree.Coins
/-! # The model's parts, read on layers by index -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

open _root_.SeedEngine.Proof _root_.SeedEngine.Proof.TreeAt Stage Classical

/-- The leaves by their bits. -/
def byBits (T : ℕ → K) : List Bool → K := fun x => T (indexOf x)
/-- What the rounds so far leave of the layer below the stage. -/
def remains (T : ℕ → K) (d : ℕ) (t : Stage K) : ℕ → K := t.s.foldl (fun f z => bindAt z f) (layerOf T (d - t.u.length - 1))

theorem ext_congr (u : List K) {f g : ℕ → K} (h : ∀ n, f n = g n) : extendIndex u f = extendIndex u g := by
  rw [funext h]
theorem ext_add (u : List K) (f g : ℕ → K) : extendIndex u (fun n => f n + g n) = extendIndex u f + extendIndex u g := by
  simp only [extendIndex, mul_add, sum_add_distrib]
theorem ext_mul (u : List K) (c : K) (f : ℕ → K) : extendIndex u (fun n => c * f n) = c * extendIndex u f := by
  simp only [extendIndex, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem ext_one (u : List K) : extendIndex u (fun _ => 1) = 1 := by
  rw [← extend_indexOf]; exact LinkTree.extend_const u 1
theorem ext_cons (a : K) (u : List K) (g : ℕ → K) :
    extendIndex (a :: u) g = (1 + a) * extendIndex u (fun n => g (2 * n)) + a * extendIndex u (fun n => g (2 * n + 1)) := by
  simp only [← extend_indexOf, extend, indexOf, Bool.toNat_false, Bool.toNat_true, add_zero]
theorem ext_bind (s y : List K) (f : ℕ → K) {b : ℕ} (hb : b < 2) : extendIndex (s ++ y) (fun n => f (2 * n + b)) =
    extendIndex y fun n => s.foldl (fun f z => bindAt z f) f (2 * n + b) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [List.cons_append, ext_cons, List.foldl_cons, ← ih, ← ext_mul, ← ext_mul, ← ext_add]
    refine ext_congr _ fun n => ?_
    rw [bindAt, show (2 * n + b) / 2 = n by omega, show (2 * n + b) % 2 = b by omega, show 2 * (2 * n) + b = 4 * n + b by omega,
      show 2 * (2 * n + 1) + b = 4 * n + 2 + b by omega]
    ring
theorem ext_elements (x : List Bool) (g : ℕ → K) : extendIndex (elements x) g = g (indexOf x) := by
  have := LinkTree.extend_elements x [] (fun x => g (indexOf x))
  rwa [List.append_nil, extend_indexOf, extend, List.append_nil] at this

variable (T : ℕ → K) (d : ℕ) (t : Stage K)

theorem child_eq (y : List K) : t.childAt first (byBits T) d y 0 = extendIndex y (fun n => remains T d t (2 * n)) ∧
    t.childAt first (byBits T) d y 1 = extendIndex y (fun n => remains T d t (2 * n + 1)) := by
  obtain ⟨h0, h1⟩ := (orderFirst K first (fun _ => rfl) T d).2.2.2.1 t y
  exact ⟨h0.trans (ext_bind t.s y _ (b := 0) (by omega)), h1.trans (ext_bind t.s y _ (b := 1) (by omega))⟩
theorem child_four (x : List Bool) :
    t.childAt first (byBits T) d (0 :: elements x) 0 = remains T d t (4 * indexOf x) ∧
    t.childAt first (byBits T) d (0 :: elements x) 1 = remains T d t (4 * indexOf x + 1) ∧
    t.childAt first (byBits T) d (1 :: elements x) 0 = remains T d t (4 * indexOf x + 2) ∧
    t.childAt first (byBits T) d (1 :: elements x) 1 = remains T d t (4 * indexOf x + 3) := by
  have e : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  simp only [(child_eq T d t _).1, (child_eq T d t _).2, ext_cons, ext_elements, e, add_zero, one_mul, zero_mul, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega
/-- t(0) and t(1) of a round. -/
def atBit (a : ℕ) : K :=
  extendIndex (t.u.drop (t.s.length + 1)) fun x => remains T d t (4 * x + a) * remains T d t (4 * x + a + 1)
theorem side_eq (a : ℕ) : extendIndex (t.u.drop (t.s.length + 1)) (sideOf (some a) (remains T d t)) = atBit T d t a + 1 := by
  rw [atBit, ← ext_one (t.u.drop (t.s.length + 1)), ← ext_add]; rfl
variable {t}
theorem part_ends (e : t.Ends) : t.partAt first (byBits T) d = (remains T d t 0, remains T d t 1) := by
  simp only [partAt, if_pos e, (child_eq T d t _).1, (child_eq T d t _).2]
  simp [extendIndex]
theorem part_inside (e : ¬ t.Ends) :
    (t.partAt first (byBits T) d).2 = extendIndex (t.u.drop (t.s.length + 1)) (squareOf (remains T d t)) ∧
    (t.partAt first (byBits T) d).1 + (t.partAt first (byBits T) d).2 = atBit T d t 0 + atBit T d t 2 := by
  simp only [partAt, if_neg e, atBit, ← extend_indexOf, ← LinkTree.extend_add, (child_four T d t _).1, (child_four T d t _).2.1,
    (child_four T d t _).2.2.1, (child_four T d t _).2.2.2]
  refine ⟨rfl, LinkTree.extend_congr _ fun x _ => ?_⟩
  simp only [add_zero, add_assoc, Nat.reduceAdd]
  generalize remains T d t (4 * indexOf x) = a0, remains T d t (4 * indexOf x + 1) = b0, remains T d t (4 * indexOf x + 2) = a1,
    remains T d t (4 * indexOf x + 3) = b1
  linear_combination (a0 * b0 + a0 * b1 + b0 * a1) * two_K
theorem truth_inside (e : ¬ t.Ends) (hu : t.u.length < d) : t.truthAt first (byBits T) d =
    (1 + t.u.getD t.s.length 0) * atBit T d t 0 + t.u.getD t.s.length 0 * atBit T d t 2 := by
  have hi : t.s.length < t.u.length := not_le.1 e
  have e0 : ∀ x, elements (K := K) (false :: x) = 0 :: elements x := fun x => by simp [elements]
  have e1 : ∀ x, elements (K := K) (true :: x) = 1 :: elements x := fun x => by simp [elements]
  rw [truthAt, if_pos hu, List.drop_eq_getElem_cons hi, extend, List.getD_eq_getElem _ _ hi]
  simp only [e0, e1, atBit, ← extend_indexOf, (child_four T d t _).1, (child_four T d t _).2.1,
    (child_four T d t _).2.2.1, (child_four T d t _).2.2.2, add_zero, add_assoc, Nat.reduceAdd]
/-- The sum of the two coefficients, from the true claim. -/
theorem gap_eq (e : ¬ t.Ends) (hu : t.u.length < d) (hc : t.c = t.truthAt first (byBits T) d) :
    let a := t.u.getD t.s.length 0
    let B := extendIndex (t.u.drop (t.s.length + 1)) (sideOf (some (if a = 0 then 2 else 0)) (remains T d t))
    (if a = 0 then t.c + B + 1 else (t.c + B + 1) * Ring.inverse a) =
      (t.partAt first (byBits T) d).1 + (t.partAt first (byBits T) d).2 := by
  intro a B
  rw [(part_inside T d e).2, hc, truth_inside T d e hu]
  simp only [B, side_eq]
  change (if a = 0 then (1 + a) * _ + a * _ + _ + 1 else ((1 + a) * _ + a * _ + _ + 1) * Ring.inverse a) = _
  split_ifs with h
  · rw [h]; linear_combination two_K
  · obtain ⟨b, hb⟩ := isField_K.mul_inv_cancel h
    have hi : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a (IsUnit.of_mul_eq_one b hb)
    generalize atBit T d t 0 = x, atBit T d t 2 = y, Ring.inverse a = i at *
    linear_combination (x + y) * hi + (x + 1) * i * two_K
theorem step_first (p : K × K) (z : K) : t.stepAt first p z =
    if t.Ends then ⟨z :: t.s, [], p.1 + z * (p.1 + p.2)⟩
    else ⟨t.u, t.s ++ [z], t.c + (t.u.getD t.s.length 0 + z) * p.1 + (t.u.getD t.s.length 0 + z ^ 2) * p.2⟩ :=
  (orderFirst K first (fun _ => rfl) 0 0).2.2.2.2 t p z
/-- The last pair of a layer gives the sum of the coefficients in the first round of the next one. -/
theorem both_eq (e : t.Ends) (hs : t.s.length = t.u.length) (hd : t.u.length + 1 < d) (z c : K) :
    let t' : Stage K := ⟨z :: t.s, [], c⟩
    (t.partAt first (byBits T) d).1 + (t.partAt first (byBits T) d).2 =
      (t'.partAt first (byBits T) d).1 + (t'.partAt first (byBits T) d).2 := by
  intro t'
  have e' : ¬ t'.Ends := by simp [t', Ends]
  obtain ⟨h0, h1⟩ := (orderFirst K first (fun _ => rfl) T d).2.2.2.1 t []
  rw [(part_inside T d e').2]
  simp only [partAt, if_pos e]
  refine congrArg₂ (· + ·) (h0.trans ?_) (h1.trans ?_) <;>
  · simp only [atBit, t', remains, List.append_nil, List.length_nil, List.drop_succ_cons, List.drop_zero, List.foldl_nil,
      List.length_cons, hs, zero_add]
    rw [show d - t.u.length - 1 = d - (t.u.length + 1) - 1 + 1 by omega]
    refine ext_congr _ fun n => ?_
    rw [layerOf]; congr 2 <;> omega

/-! ## The honest list -/
variable (g : Common.Bytes) (p : ℕ) (V : List Bool → K) (masks : List K)
/-- Part i of the honest list. -/
def hon (i : ℕ) : K × K := pair (honestList g p V d masks (i + 1)) i
/-- Its coin. -/
def coinOf : ℕ → K := linkCoin g p (hon d g p V masks + pair masks)
theorem honest_length (i : ℕ) : (honestList g p V d masks i).length = 2 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [honestList, List.length_append, ih, List.length_cons, List.length_nil]; omega
theorem pair_append {l : List K} {i : ℕ} (h : l.length = 2 * i) (a b : K) :
    pair (l ++ [a, b]) i = (a, b) ∧ ∀ j < i, pair (l ++ [a, b]) j = pair l j := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp [pair, List.getD_eq_getElem?_getD, ← h]
  · simp only [pair, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
theorem pair_honest {i j : ℕ} (h : j < i) : pair (honestList g p V d masks i) j = hon d g p V masks j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | rfl
    · rw [honestList, (pair_append (honest_length ..) _ _).2 j c, ih c]
    · rfl
theorem coin_honest {i j : ℕ} (h : j < i) :
    linkCoin g p (pair (honestList g p V d masks i) + pair masks) j = coinOf d g p V masks j :=
  linkCoin_congr fun k hk => by simp only [Pi.add_apply, pair_honest d g p V masks (show k < i by omega)]
theorem hon_eq (c₀ : K) (q : ℕ → K × K) (i : ℕ) : hon d g p V masks i = (afterAt first c₀ q (coinOf d g p V masks) i).partAt first V d := by
  rw [hon, honestList, (pair_append (honest_length ..) _ _).1,
    after_congr first 0 (p' := 0) (fun _ _ => rfl) fun j hj => coin_honest d g p V masks hj, part_after V d c₀ q]
  rfl
theorem honest_succ (i : ℕ) : honestList g p V d masks (i + 1) =
    honestList g p V d masks i ++ [(hon d g p V masks i).1, (hon d g p V masks i).2] := by
  rw [hon, honestList, (pair_append (honest_length ..) _ _).1]
theorem two_parts (d : ℕ) : 2 * parts d = d * (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [LinkTree.parts_succ]; nlinarith

theorem honestParts : HonestParts := fun g p V d masks c₀ => by
  intro l z
  have h : ∀ c, ∀ i < parts d, pair l i = (afterAt first c (pair l) z i).partAt first V d := fun c i hi => by
    rw [pair_honest d g p V masks hi, hon_eq d g p V masks c (pair l),
      after_congr first c (fun _ _ => rfl) fun j hj => coin_honest d g p V masks (show j < parts d by omega)]
  exact ⟨by rw [honest_length, two_parts], h c₀, accepts_of_honest rfl (h _)⟩

/-- The stages of the honest run on the leaves T. -/
def stage (i : ℕ) : Stage K := afterAt first (layerOf T d 0) (hon d g p (byBits T) masks) (coinOf d g p (byBits T) masks) i
theorem stage_part (i : ℕ) : hon d g p (byBits T) masks i = (stage T d g p masks i).partAt first (byBits T) d := hon_eq ..
theorem stage_true {i : ℕ} (h : i ≤ parts d) : (stage T d g p masks i).c = (stage T d g p masks i).truthAt first (byBits T) d := by
  refine true_from (n := 0) ?_ (fun j _ _ => (hon_eq d g p _ masks 0 0 j)) (Nat.zero_le i) h
  show _ = truthAt first ⟨[], [], _⟩ _ _
  rw [truth_start _ _ _ _ (Nat.zero_le _), extend]
  exact ((orderFirst K first (fun _ => rfl) T d).2.1 d []).symm
theorem stage_lengths {k m : ℕ} (h : m ≤ k) :
    (stage T d g p masks (parts k + m)).u.length = k ∧ (stage T d g p masks (parts k + m)).s.length = m := after_lengths _ _ _ _ h
theorem stage_succ (i : ℕ) : stage T d g p masks (i + 1) =
    (stage T d g p masks i).stepAt first (hon d g p (byBits T) masks i) (coinOf d g p (byBits T) masks i) := rfl

end Refine.SeedEngine.Proof

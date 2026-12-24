import Refine.Rime.Witness.Toy
import Rime.Model.OpenForm
/-! # Toy functions that give a whole honest run at each line of the open form -/
namespace Rime.Tie.OpenTie.Witness
open Common Finset Rime.Open Rime.Lemmas.Sampler Rime.Tie.Witness Rime.Tie.Witness.Whole

/-- The bytes of one string of the sampler, by their place: for a nonce, and for the blur. -/
def nonceByte (p : ℕ) : Fin 256 := if 44 ≤ p ∧ p < 136 then 255 else 0
def blurByte (p : ℕ) : Fin 256 := if 44 ≤ p ∧ p < 49 then 0 else if p = 49 then 0xF0 else 255
/-- Strings that all hold these bytes. -/
def strings (byte : ℕ → Fin 256) : Strings := fun c i => byte (136 * (c % 5) + i)
/-- What a run needs of a place P. The share zero passes the key check. The nonce is (a, b), with the high part h and the residue
r. At the blur x the coin zero accepts, and the largest coin does not. One response passes the tests on sizes and sums. -/
structure Spot (ℓ : Line) (P : Place) (a b r x : ℤ) (h : ℕ) : Prop where
  (check : checkAt ℓ P 0 = true)
  (nonce : gaussianSample (32 * P.V, 1) (P.V, 1) (strings nonceByte) = some (fun _ => a, fun _ => b)) (high : (b : Fq).val / 2 ^ 13 = h)
  (yes : ∀ U, floorOn P P.lnMZ 0 x U 0 = .accept) (no : ∀ U, floorOn P P.lnMZ 0 x U (2 ^ 64 - 1) = if U < P.Phi then .mark else .excuse)
  (short : short P (fun _ => a) (fun _ => r) = true) (sums : sumTest P [(challenge, fun _ => a, fun _ => r)] = true) (size : a.natAbs < 10 ^ 5)
/-- What a run needs of a line. The piece zero is drawn, and the blur is x. The high parts of t nonces open to w, whose cell v
lies just below zero. -/
structure Toy (ℓ : Line) (a b : Place → ℤ) (r x : ℤ) (h w v : ℕ) : Prop where
  (mem : ℓ ∈ lines) (spot : ∀ j, Spot ℓ (ℓ.place j) (a (ℓ.place j)) (b (ℓ.place j)) r x h)
  (draw : ℓ.dist.draw (fun c => pieceByte ℓ.dist c) = some 0)
  (blur : ∃ c d, gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (strings blurByte) = some (fun _ => c, fun _ => d) ∧ 2 ^ 12 * c + d = x)
  (high : h < 1024 ∧ h < 2 ^ bits ℓ.t) (res : (-((h * 2 ^ 13 + 2 ^ 12 : ℕ) : Fq)).valMinAbs = r)
  (first : ∀ m : Fin ℓ.K, (live ℓ.K 0 m).val = 4 ↔ m.val = 0) (few : 0 < ℓ.K ∧ ℓ.K ≤ 125) (four : (audited ℓ.K 0).length = 4)
  (opened : (((ℓ.t • (h : ZMod (2 ^ bits ℓ.t))).val * 2 ^ 13 + ℓ.t * 2 ^ 12 : ℕ) : Fq) = w)
  (cell : (((((w : Fq).val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048).val = v) (low : v < 2048)
theorem lanes (byte : ℕ → Fin 256) (i : ℕ) (hi : i < 64) :
    Strings.bit (strings byte) i = fun p => decide (p < 5440) && (byte (p / 8)).val.testBit (p % 8) := funext fun p => by
  by_cases h : p < 5440
  · rw [Strings.bit, dif_pos ⟨hi, h⟩, strings, decide_eq_true h, Bool.true_and]; congr 3; dsimp only; omega
  · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false h, Bool.false_and]
theorem squares {n : ℕ} (c : Challenge) (a : ℤ) : ∑ i, scale (n := n) c (fun _ => a) i ^ 2 = n * (a ^ 2 * ∑ k, times c (fun _ => 1) k ^ 2) := by
  have (i : Fin (n * 256)) : scale (n := n) c (fun _ => a) i = a * times c (fun _ => 1) i.modNat := by
    simp only [scale, ringMul, times, Int.cast_id, mul_sum, mul_one]; exact sum_congr rfl fun _ _ => mul_comm ..
  simp only [this]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [show ∀ (j : Fin n) (k : Fin 256), (finProdFinEquiv (j, k)).modNat = k from fun j k =>
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, k)), mul_pow, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
theorem times_one (a : Fin 256 → ℤ) (k : Fin 256) :
    times a (fun _ => 1) k = 2 * ∑ m ∈ range (k + 1), a (.ofNat 256 m) - ∑ m ∈ range 256, a (.ofNat 256 m) := by
  have e (m : Fin 256) : (if k - m ≤ k then a m else -a m) = 2 * (if m.val < k + 1 then a (.ofNat 256 m) else 0) - a (.ofNat 256 m) := by
    have : k - m ≤ k ↔ m.val < k + 1 := by rw [Fin.le_def, Fin.sub_def]; dsimp only; omega
    rw [Fin.ofNat_val_eq_self]; simp only [this]; split <;> ring
  rw [times, ← (Equiv.subLeft k).sum_comp]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_one, e]
  rw [Fin.sum_univ_eq_sum_range fun m => 2 * (if m < k + 1 then a (.ofNat 256 m) else 0) - a (.ofNat 256 m), sum_sub_distrib, ← mul_sum,
    ← sum_filter, show (range 256).filter (· < k.val + 1) = range (k + 1) from by ext; simp; omega]
theorem sweep (f : ℕ → ℤ) (T : ℤ) (n : ℕ) : (List.range n).foldl (fun (s : ℤ × ℤ) m => (s.1 + f m, s.2 + (2 * (s.1 + f m) - T) ^ 2)) (0, 0) =
    (∑ m ∈ range n, f m, ∑ k ∈ range n, (2 * ∑ m ∈ range (k + 1), f m - T) ^ 2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp only [List.foldl_cons, List.foldl_nil, sum_range_succ _ n]
theorem walk : ∑ k, times (conj challenge) (fun _ => 1) k ^ 2 = 68456 := by
  simp only [times_one]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, (fun m => conj challenge (.ofNat 256 m)) = f := ⟨_, rfl⟩
  simp only [show ∀ m, conj challenge (.ofNat 256 m) = f m from congrFun hf]
  have t : ∑ m ∈ range 256, f m = (-25) := (congrArg Prod.fst (sweep f 0 256)).symm.trans (by rw [← hf]; decide +kernel)
  rw [Fin.sum_univ_eq_sum_range fun k => (2 * ∑ m ∈ range (k + 1), f m - ∑ m ∈ range 256, f m) ^ 2, t]
  exact (congrArg Prod.snd (sweep f (-25) 256)).symm.trans (by rw [← hf]; decide +kernel)
theorem check_zero (nb nom lam : ℕ) (off : ℤ) (h : off + lam + 1176 ≤ 0) : keyCheck nb nom lam off 0 = true := by
  have g (m : Fin 256) : gram 0 m = 0 := by simp [gram, times, part, conj]
  have step (s : ℤ) (k : ℕ) : mgfStep (.ofFn fun _ => 0, s, true) k = (.ofFn fun _ => 0, s + (k - 1 : ℤ), true) := by
    have m : mirror (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [mirror]
    have sq : squared (.ofFn fun _ => 0) = .ofFn fun _ => 0 := by ext; simp [squared, times]
    simp [mgfStep, m, sq]
  have all (l : List ℕ) (s : ℤ) : l.foldl mgfStep (.ofFn fun _ => 0, s, true) = (.ofFn fun _ => 0, s + (l.map fun k : ℕ => (k - 1 : ℤ)).sum, true) := by
    induction l generalizing s with
    | nil => simp
    | cons k l ih => rw [List.foldl_cons, step, ih, List.map_cons, List.sum_cons, add_assoc]
  have sum : (((List.range 48).map (49 - ·)).map fun k : ℕ => (k - 1 : ℤ)).sum = 1176 := by decide
  simp only [keyCheck, g, zero_mul, Int.zero_ediv, spread, logMgf, Fin.getElem_fin, Vector.getElem_ofFn, mul_zero, all, sum]
  simpa using h
theorem floor_cases (P : Place) (h : 0 < P.Phi) (E Q x U R) : floorOn P E Q x U R = if U < P.Phi then floorOn P E Q x 0 R else floorOn P E Q x P.Phi R := by
  unfold floorOn; dsimp only
  rw [if_pos h, if_neg (lt_irrefl _)]
/-- All lanes with the bits f give the values a and b, with no tie. -/
def gives (f : ℕ → Bool) (v₁ v₂ : ℕ × ℕ) (a b : ℤ) : Bool :=
  (fun x y => (List.range 44).all fun g => value f x y g = (if g < 20 then a else b, false)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)
attribute [local irreducible] blk value gaussianSample in
theorem sample_of {v₁ v₂ X f a b} (bit : ∀ i < 64, Strings.bit X i = f) (h : gives f v₁ v₂ a b = true) :
    gaussianSample v₁ v₂ X = some (fun _ => a, fun _ => b) := sample_const v₁ v₂ X f a b bit h
attribute [local irreducible] gives gaussianSample in
theorem draw_zero (a b : ℕ) (h : gives (fun p => decide (352 ≤ p ∧ p < 5440)) (a, 256) (b, 256) 0 0 = true) :
    (PieceDist.gauss a b).draw (fun c => pieceByte (.gauss a b) c) = some 0 :=
  sample_of (v₁ := (a, 256)) (v₂ := (b, 256)) (a := 0) (b := 0) (fun i hi => funext fun p => by
    have : ∀ c < 8, (255 : Fin 256).val.testBit c = true := by decide
    by_cases h : p < 5440
    · rw [Strings.bit, dif_pos ⟨hi, h⟩, pieceByte, if_neg nofun]; split
      · rename_i c; dsimp only at c; rw [decide_eq_false (by omega)]; exact Nat.zero_testBit _
      · rename_i c; dsimp only at c; rw [this _ (Nat.mod_lt _ (by decide)), decide_eq_true (by omega)]
    · rw [Strings.bit, dif_neg fun c => h c.2, decide_eq_false (by omega)]) h
/-- The two values of the nonce at a place, by its variance in units of 10^5. -/
def nonceAt (P : Place) : ℤ × ℤ := let v := P.V / 10 ^ 5
  if 2500 < v then (-16558, -4556) else if 2000 < v then (-17582, -4876) else if 1700 < v then (-17590, -4884) else
  if 1600 < v then (-18102, -4884) else if 1550 < v then (-18102, -5141) else if 1400 < v then (-18230, -5141) else
  if 1250 < v then (-18230, -2069) else if 1200 < v then (-18486, -2197) else (-19510, -2197)
abbrev blur : ℤ := 2 ^ 12 * 165686 + 41420
end Rime.Tie.OpenTie.Witness

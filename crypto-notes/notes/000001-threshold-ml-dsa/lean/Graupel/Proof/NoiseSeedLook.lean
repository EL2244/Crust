import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Seed
open Finset Function Graupel.Proof.Rows

def stretch (c : ℕ → ZP) (v : Values) (a n : ℕ) : Values := ∑ k ∈ range n, ((c (a + k)).val : ZMod P4) • v ^ k
variable {c : ℕ → ZP} {v : Values}
theorem stretch_add (a n m) : stretch c v a (n + m) = stretch c v a n + stretch c v (a + n) m * v ^ n := by
  simp only [stretch, sum_range_add, sum_mul, pow_add, add_assoc, smul_mul_assoc, mul_comm (v ^ n)]
theorem stretch_blocks (a b) : ∀ m, stretch c v a (b * (m + 1)) =
    ∑ i : Fin m, stretch c v (a + b * (i + 1)) b * v ^ (b * (i + 1)) + stretch c v a b
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, stretch_add, stretch_blocks a b m, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring
theorem stretch_whole (φ : Slot → ZP) (n) {y : Slot → ℤ} (h : ∀ s, ∑ k ∈ range n, c k * φ s ^ k = y s) :
    Near 1 (stretch c (whole fun s => (φ s).val) 0 n) (whole y) := by
  refine .trans (.of_eq ?_) (near_whole (m := fun s => ∑ k ∈ range n, (c k).val * ((φ s).val : ℤ) ^ k) fun s => ?_)
  · funext s; simp [stretch, whole, Algebra.smul_def, -ZMod.natCast_val]
  · simp [← h s]

variable {r : Run} [hF : Fact First]
def Fed : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | D, (e, a, b, _) :: t => e = a + b ∧ a ∈ D ∧ b ∈ D ∧ Fed (e :: D) t
instance fedDecidable : ∀ D t, Decidable (Fed D t)
  | _, [] => isTrue trivial
  | D, (e, _, _, _) :: t => have := fedDecidable (e :: D) t; inferInstanceAs (Decidable (_ ∧ _))
theorem gives_powers : ∀ t D w, Fed D t → (∀ i ∈ D, Near 1 (r.val (w i)) (v ^ i)) →
    Gives r (powers w t) fun w' => ∀ i ∈ D ++ t.map (·.1), Near 1 (r.val (w' i)) (v ^ i)
  | [], _, _, _, h => .pure (by simpa using h)
  | (e, a, b, l) :: t, D, w, ⟨he, ha, hb, ht⟩, h =>
    (gives_mulSum _ _ _ _ _ _ (by norm_num) (by simp) (by simp)).bind fun y hy =>
      (gives_powers t (e :: D) _ ht fun i hi => by
        by_cases k : i = e
        · rw [k, update_self, he, pow_add]
          exact hy.near.trans (by simpa using (h a ha).mul (h b hb))
        · rw [update_of_ne k]; exact h i (by simpa [k] using hi)).mono fun _ x i hi => x i (by
        simp only [List.map_cons, List.mem_append, List.mem_cons] at hi ⊢; tauto)

omit hF in
theorem sum_picked (f : ℕ → Values) (P : ℕ → Bool) (h : ∀ k, P k = false → f k = 0) :
    ∀ n, (((List.range' 1 n).filter P).map f).sum + f 0 = ∑ k ∈ range (n + 1), f k
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, ← sum_picked f P h n, List.range'_1_concat, List.filter_append, add_comm 1 n]
    cases k : P (n + 1) <;> simp [k, h, add_right_comm]
def Suits (p : Scheme) (c : ℕ → ZP) : Prop := (∃ h, p.b = 2 * h + 2) ∧ (p.odd → ∀ e, e % 2 = 0 → c e = 0)
theorem gives_piece {p : Scheme} {w : ℕ → Ct} (hp : Suits p c)
    (small : ∀ i < p.b, 0 < i → (p.odd → i % 2 = 1) → Near 1 (r.val (w i)) (v ^ i))
    (large : ∀ i : Fin 7, Near 1 (r.val (w (p.b * (i + 1)))) (v ^ (p.b * (i + 1)))) (j l f) :
    Gives r (piece p c w j l f) (Has r · (l - 1) f 1 (stretch c v (8 * p.b * j) (8 * p.b))) := by
  obtain ⟨⟨h, hb⟩, odd⟩ := hp
  have job (i g) : Gives r (lincomb (((List.range' 1 (p.b - 1)).filter fun r => !p.odd || r % 2 == 1).map fun r =>
      (w r, ((c (8 * p.b * j + p.b * i + r)).val : ZMod P4))) (c (8 * p.b * j + p.b * i)).val l g 1 1)
      (Has r · l g 1 (stretch c v (8 * p.b * j + p.b * i) p.b)) := by
    refine (gives_lincomb _ _ _ _ (by norm_num)).mono fun _ x => x.congr ?_
    have even : 8 * p.b * j + p.b * i = 2 * ((h + 1) * (8 * j + i)) := by rw [hb]; ring
    generalize 8 * p.b * j + p.b * i = n at even
    rw [stretch, show range p.b = range (p.b - 1 + 1) by congr 1; omega, ← sum_picked _ (fun r => !p.odd || r % 2 == 1)
      fun k hk => by simp at hk; simp [odd hk.1 (n + k) (by omega)], List.map_map]
    refine .add (.list fun i hi => .smul _ ?_) (.of_eq (by simp [Algebra.algebraMap_eq_smul_one]))
    simp [List.mem_range'_1] at hi
    exact small i (by omega) (by omega) fun o => by simpa [o] using hi.2
  refine (Gives.each fun i : Fin 7 => job (i + 1) _).bind fun x hx => (job 0 _).bind fun y hy =>
    (gives_mulSum _ _ _ _ _ _ (by norm_num) ?_ (by simp [hy.factor])).mono fun _ z => (z.congr ?_).cast rfl (by simp) rfl
  · simp only [List.forall_mem_ofFn_iff]
    exact fun i => by simp [(hx i).factor]
  · rw [mul_comm 8 p.b, stretch_blocks _ _ 7, List.map_ofFn, List.sum_ofFn, mul_comm p.b 8]
    exact (Near.sum fun i _ => (hx i).near.mul (large i)).add (by simpa using hy.near)
omit hF in
theorem gives_either {β γ} {b : Prop} [Decidable b] {m m' : Build β} {f : β → Build γ} {p q} (h : b → Gives r m p)
    (h' : ¬ b → Gives r m' p) (k : ∀ x, p x → Gives r (f x) q) : Gives r (if b then m >>= f else m' >>= f) q := by
  split
  exacts [(h ‹_›).bind k, (h' ‹_›).bind k]
def Stocked (p : Scheme) : Prop := let D := 1 :: p.recipes.map (·.1)
  Fed [1] p.recipes ∧ (∀ i < p.b, 0 < i → (p.odd → i % 2 = 1) → i ∈ D) ∧ (∀ i : Fin 7, p.b * (i + 1) ∈ D) ∧
    ∀ j : Fin 4, 8 * p.b * (j + 1) ∈ D
theorem gives_lookUp {p : Scheme} {x : Ct} (hp : Suits p c) (hs : Stocked p) (hx : Near 1 (r.val x) v) :
    Gives r (lookUp p c x) (Has r · 18 1 1 (stretch c v 0 (6 * (8 * p.b) + 1))) := by
  obtain ⟨fed, small, large, giant⟩ := hs
  refine (gives_powers (v := v) _ _ _ fed (by simpa using hx)).bind fun w hw => ?_
  have one := gives_piece hp (fun i a b c => hw i (small i a b c)) fun i => hw _ (large i)
  have g (j : Fin 4) := hw _ (giant j)
  have g1 := g 0; have g2 := g 1; have g3 := g 2; have g4 := g 3
  have top : p.odd → c (6 * (8 * p.b)) = 0 := fun o => hp.2 o _ (by omega)
  refine (Gives.each fun j : Fin 3 => one _ _ _).bind fun q hq => (one _ _ _).bind fun q5 h5 => (one _ _ _).bind fun q4 h4 => ?_
  have q1 := hq 0; have q2 := hq 1; have q3 := hq 2
  clear g hq hw giant
  generalize 8 * p.b = s at *
  simp [mul_comm s] at g1 g2 g3 g4 q1 q2 q3 h4 h5
  refine gives_either (p := (Has r · 20 (gone 19 1 / (w (4 * s)).factor * gone 20 1) 1
      (stretch c v (4 * s) s + ((c (6 * s)).val : ZMod P4) • v ^ (2 * s)))) (fun o => .pure (h4.cast rfl rfl (by simp [top o])))
    (fun _ => (gives_lincomb _ _ _ _ (by norm_num)).mono fun _ z => z.congr (by simpa using h4.near.add (g2.smul _)))
    fun q4 h4 => (gives_mulSum _ _ _ _ _ _ (by norm_num) (by simp [h5.factor]) (by simp [h4.factor])).bind fun y hy =>
      (one _ _ _).bind fun q0 h0 => (gives_mulSum _ _ _ _ _ _ (by norm_num)
        (by simp [q1.factor, q2.factor, q3.factor, hy.factor]) (by simp [h0.factor])).mono fun _ z =>
          (z.congr ?_).cast rfl (by simp) rfl
  have all := ((q1.near.mul g1).add ((q2.near.mul g2).add ((q3.near.mul g3).add
    ((hy.near.trans (by simpa using (h5.near.mul g1).add h4.near)).mul g4)))).add h0.near
  refine .trans (by simpa using all) (.of_eq ?_)
  rw [stretch_add, mul_comm 6 s, stretch_blocks _ _ 5]
  simp [Fin.sum_univ_five, mul_comm s, stretch.eq_1 c v _ 1, Algebra.smul_def]
  ring

omit hF in
theorem eval_below {p : Polynomial ZP} {n : ℕ} (h : p.degree < n) (x) : ∑ k ∈ range n, p.coeff k * x ^ k = p.eval x := by
  rcases eq_or_ne p 0 with rfl | k
  · simp
  · exact (Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt k).2 h) x).symm
omit hF in
theorem sum_odd (a : ℕ → ZP) (x : ZP) : ∀ n, ∑ k ∈ range (2 * n + 1), (if k % 2 = 1 then a (k / 2) else 0) * x ^ k =
    x * ∑ j ∈ range n, a j * (x ^ 2) ^ j
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_odd a x n, sum_range_succ,
      if_pos (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
    ring
omit hF in
theorem near_square (φ : Slot → ZP) :
    Near 1 (whole (fun s => (φ s).val) * whole fun s => (φ s).val) (whole fun s => (φ s ^ 2).val) :=
  .trans (.of_eq (funext fun s => by simp [whole, -ZMod.natCast_val]))
    (near_whole (m := fun s => (φ s).val * (φ s).val) fun s => by simp [sq])
theorem looked : Looked := fun r x l f φ hx => by
  obtain ⟨cells, degree, sign⟩ : Looks := hF.out.2.1.2.1
  refine ⟨fun t => (gives_lookUp ⟨⟨7, rfl⟩, fun _ e h => if_neg (by omega)⟩ (by unfold Stocked; decide +kernel) hx.near).mono
    fun _ z => z.congr (stretch_whole φ _ fun s => ?_), (gives_mul hx hx (by norm_num) 1 _).bind fun y hy =>
    (gives_lookUp (v := whole fun s => (φ s ^ 2).val) ⟨⟨3, rfl⟩, by simp [all384]⟩ (by unfold Stocked; decide +kernel)
      (hy.near.trans (near_square φ))).mono fun _ z => z.congr (stretch_whole (fun s => φ s ^ 2) _ fun s => ?_)⟩
  · exact (sum_odd _ _ 384).trans (by rw [eval_below (cells t).1, (cells t).2])
  · exact (eval_below (n := 385) degree _).trans (by rw [sign]; simp)
end Graupel.Proof.Noise.Slots.Seed

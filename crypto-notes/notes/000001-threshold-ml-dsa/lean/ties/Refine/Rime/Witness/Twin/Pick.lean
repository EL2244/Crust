import Refine.Rime.Witness.Twin.PickCells
/-! # The scores and the pick -/
namespace RimeTwin.Pick
open Common Finset Function Fips204.Twin ShortLived.Packed
open Fips204 (integerToBytes real)
open Rime (Cells phases least admissible Challenge)

/-- What one place costs, for its value z before the reduction mod 2^16. -/
def cost (z : ℤ) : ℤ :=
  let d := 16384 - min |z % 2 ^ 16 - 32768| 32767
  let g := max (3208 - |d|) 0 / 4
  if 0 ≤ d then g ^ 2 else 2 * (3208 / 4) ^ 2 - g ^ 2
/-- The low part of the key, as a fraction of q in 19 bits. -/
def lowOf (t : Vec 6 Fq) : Vec 6 ℤ := fun p => (modpm (t p).val 8192 * 2 ^ 19 + q / 2) / q
theorem choose_eq (t : Vec 6 Fq) (C : Cells) (c : Fin 8 → Challenge) : Rime.choose 21372 t C c =
    least ((List.finRange 8).filter fun m => admissible (c m)) fun m => ∑ p, cost (C.o m p + scale (c m) (lowOf t) p + 32768) := by
  have e : (3208 : ℤ) = (21372 * 24 / 10 * 2 ^ 19 / q : ℕ) := by decide
  unfold Rime.choose
  rewrite [Common.low_fun]
  dsimp only
  refine congrArg _ (funext fun m => ?_)
  rw [Fin.getElem_fin, Vector.getElem_ofFn, ← e, show (fun p : Fin (6 * 256) =>
    (Vector.ofFn fun p => (modpm (t p).val 8192 * 2 ^ 19 + q / 2) / q)[p]) = lowOf t from funext fun p => Vector.getElem_ofFn ..]
  rfl
theorem costN_eq {u : ℕ} {z : ℤ} (h : (u : ℤ) = z % 65536) : (costN u : ℤ) = cost z := by
  have sq {g : ℕ} (l : g ≤ 802) : ((1286408 - g * g : ℕ) : ℤ) = 2 * (3208 / 4) ^ 2 - (g : ℤ) ^ 2 := by
    rw [Nat.cast_sub ((Nat.mul_le_mul l l).trans (by decide)), Nat.cast_mul, pow_two (g : ℤ)]; rfl
  rw [costN, now_eq, cost, show z % 2 ^ 16 = u from h.symm]
  generalize e : cond (Nat.ble 32768 u) _ _ = a
  replace e : min |(u : ℤ) - 32768| 32767 = a := by
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq, Nat.sub_eq] at e
    rw [abs_eq_max_neg]; split_ifs at e <;> omega
  simp only [e, now_eq, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, show ∀ x y, Nat.div x y = x / y from fun _ _ => rfl]
  by_cases c : a ≤ 16384
  · rw [if_pos c, if_pos (by omega), Nat.cast_mul, ← pow_two, abs_of_nonneg (by omega)]; congr 1; omega
  · rw [if_neg c, if_neg (by omega), sq (g := (19592 - a) / 4) (by omega), abs_of_neg (by omega)]; congr 2; omega
theorem lowN_eq (x : Fq) : ((lowN x.val : ℕ) : ZMod 65536) = ((modpm x.val 8192 * 2 ^ 19 + q / 2) / q : ℤ) := by
  have e : (lowN x.val : ℤ) = (modpm x.val 8192 * 2 ^ 19 + q / 2) / q + 65536 := by
    rw [← Int.add_mul_ediv_right _ _ (by decide), lowN, now_eq, show ∀ x y, Nat.div x y = x / y from fun _ _ => rfl, Int.natCast_div]
    refine congrArg (· / (8380417 : ℤ)) ?_
    simp only [modpm, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, q, show ∀ x y, Nat.mod x y = x % y from fun _ _ => rfl]
    split_ifs <;> omega
  rw [← Int.cast_natCast, e, Int.cast_add, show ((65536 : ℤ) : ZMod 65536) = 0 by decide, add_zero]
theorem is_low (T : ℕ) : Is 65536 6 (fun r => poly 65536 fun x => lowN (Nat.mod (dig 23 T (Nat.add (Nat.mul 256 r) x)) 8380417))
    fun p => lowOf (rests q 6 23 T) p := fun r => has_poly wide16 fun k => by
  rw [ShortLived.Packed.row, lowOf, ← lowN_eq, rests, ZMod.val_natCast, finProdFinEquiv_apply_val, add_comm]; rfl
theorem scoreOf_eq {t O} {u o : Vec 6 ℤ} (ht : Is 65536 6 t fun p => u p) (ho : ∀ p : Fin (6 * 256), (dig 16 O p : ℤ) % 65536 = (o p + 32768) % 65536)
    (C : ℕ) : (scoreOf t O C : ℤ) = ∑ p, cost (o p + scale (ballOf C) u p + 32768) := by
  rw [scoreOf, now_eq, now_eq, sumN_eq, sum_range, Nat.cast_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [now_eq, now_eq, sumN_eq, sum_range, Nat.cast_sum]
  refine sum_congr rfl fun k _ => costN_eq ?_
  have e := ((has_straight C).scale wide16 (ht r)).dig k
  have v := ZMod.val_intCast (n := 65536) (scale (ballOf C) u (finProdFinEquiv (r, k)))
  rw [cast_scale] at v
  have := ho (finProdFinEquiv (r, k))
  rw [finProdFinEquiv_apply_val, add_comm] at this
  replace v : (dig 64 (fold 65536 (straight C * t r)) k : ℤ) = scale (ballOf C) u (finProdFinEquiv (r, k)) % 65536 := e ▸ v
  simp only [Nat.add_eq, Nat.mul_eq, show ∀ x y, Nat.mod x y = x % y from fun _ _ => rfl]
  dsimp only at this
  omega
theorem least_at {α : Type} (f : α → ℤ) (l₁ l₂ : List α) (a : α) (h₁ : ∀ b ∈ l₁, f a < f b) (h₂ : ∀ b ∈ l₂, f a ≤ f b) :
    least (l₁ ++ a :: l₂) f = some a := by
  have first (l : List α) (x : Option α) (hx : ∀ b ∈ x, f a < f b) (h : ∀ b ∈ l, f a < f b) :
      ∀ b ∈ l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) x, f a < f b := by
    induction l generalizing x with
    | nil => exact hx
    | cons y l ih =>
      refine ih _ (fun b e => ?_) fun b m => h b (.tail _ m)
      obtain rfl := Option.some.inj e
      cases x with
      | none => exact h y (.head _)
      | some x => rw [Option.elim_some]; split_ifs; exacts [h y (.head _), hx x rfl]
  have start := first l₁ none nofun h₁
  rw [least, List.foldl_append, List.foldl_cons]
  generalize List.foldl _ none l₁ = x at start
  rw [show (x.elim a fun b => if f a < f b then a else b) = a by cases x with | none => rfl | some x => exact if_pos (start x rfl)]
  induction l₂ with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, Option.elim_some, if_neg (not_lt.2 (h₂ y (.head _)))]; exact ih fun b m => h₂ b (.tail _ m)
theorem least_filter {n : ℕ} {P : Fin n → Bool} {f : Fin n → ℤ} {a : Fin n} (ha : P a) (h : ∀ b, P b → (b < a → f a < f b) ∧ f a ≤ f b) :
    least ((List.finRange n).filter P) f = some a := by
  have s := (List.pairwise_lt_finRange n).filter P
  have all (b) (m : b ∈ (List.finRange n).filter P) := h b (List.mem_filter.1 m).2
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem (List.mem_filter.2 ⟨List.mem_finRange a, ha⟩)
  rw [e] at s all ⊢
  exact least_at f l₁ l₂ a (fun b m => (all b (by simp [m])).1 ((List.pairwise_append.1 s).2.2 b m a (.head _))) fun b m => (all b (by simp [m])).2
theorem take_out (x : Bytes) : take 48 (real.out x) = real.h x 48 :=
  List.ext_getElem (by rw [take, Fips204.Xof.h, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, Fips204.Xof.h, Fips204.Xof.out, List.getElem_take, List.getElem_ofFn]

/-- What picks shows of the candidates, their challenges and the choice. -/
theorem _root_.RimeTwin.picks_spec {A W a0 a1 T mu} {y : Try} (hP : phases A W = phasesOf y.opened a0 a1) (hκ : (phasesOf y.opened a0 a1).best 21372 = y.shift)
    (h : picks a0 a1 T mu y = true) : let X := Rime.cells A 21372 W; let F := real.out
    X.shift = y.shift ∧ X.w1 y.pick = rests 16 6 4 y.high ∧
    Rime.choose 21372 (rests q 6 23 T) X (fun j => sampleInBall (F (take 48 (F (mu ++ w1Encode (X.w1 j)))))) = some y.pick ∧
    take 48 (F (mu ++ w1Encode (X.w1 y.pick))) = y.ct ∧ sampleInBall (F y.ct) = ballOf y.ball ∧ admissible (ballOf y.ball) = true := by
  rw [picks, now_eq, Bool.and_eq_true] at h
  intro X F
  have eX : X = _ := cells_eq hP hκ h.1
  clear_value X
  subst eX
  replace h := h.2
  generalize mk 16 (placeN _ _ _ _) 1536 = V at h ⊢
  have high := high_eq y.shift V y.near0 y.near1 y.near2
  have off m p := off_eq y.shift V y.near0 y.near1 y.near2 p m
  have low := (is_low T).cut
  rw [now_eq, now_eq, tab_eq, tab_eq, tab_eq, tab_eq] at h
  generalize cut 6 _ = t at h low
  generalize mk 16 (fun p => offN 16384 (dig 16 V p)) 1536 = O at h off
  generalize mk 4 _ 1536 = U at h high
  refine ⟨rfl, ?_⟩
  generalize candidatesOf _ _ _ _ _ = X at high off ⊢
  generalize eH : cut 8 (fun m => moved 4 _ _ _ _ _ _) = H at h
  replace high (m : Fin 8) : X.w1 m = rests 16 6 4 (H m) := by rw [high, ← eH, cut_eq _ m.isLt]
  clear eH
  generalize eC : cut 8 (fun m => Fips204.Twin.hash _ _ _) = C at h
  replace eC (m : Fin 8) : sampleInBall (F (take 48 (F (mu ++ w1Encode (X.w1 m))))) = ballOf (C m) := by
    rw [← eC, cut_eq _ m.isLt, Fips204.Twin.hash_eq, high, encode_rests, take_out, ballN_spec]
  generalize eS : cut 8 _ = S at h
  replace eS (m : Fin 8) : (S m : ℤ) = if admissible (ballOf (C m)) then
      ∑ p, cost (X.o m p + scale (ballOf (C m)) (lowOf (rests q 6 23 T)) p + 32768) + 1 else 0 := by
    rw [← eS, cut_eq _ m.isLt, Bool.cond_eq_ite, ← scoreOf_eq low (off m)]
    simp only [passes_eq]
    split_ifs <;> rfl
  simp only [Bool.and_eq_true, Bool.or_eq_true, allN_iff, Nat.blt_eq, Nat.beq_eq, Fips204.Twin.hash_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨pos, all⟩, e₁⟩, e₂⟩, e₃⟩ := h
  have ad : admissible (ballOf (C y.pick)) = true := by
    by_contra n; have := eS y.pick; rw [if_neg n] at this; omega
  have ct : take 48 (F (mu ++ w1Encode (X.w1 y.pick))) = y.ct := by rw [high, e₁, encode_rests, take_out, e₃]
  refine ⟨e₁ ▸ high _, ?_, ct, by rw [← ct, eC, e₂], e₂ ▸ ad⟩
  simp only [choose_eq, eC]
  refine least_filter ad fun b hb => ?_
  have sa := eS y.pick
  have sb := eS b
  have nn : (0 : ℤ) ≤ scoreOf t (moved 16 O b y.near0 y.near1 y.near2 fun p => offN 49152 (dig 16 V p)) (C b) := Int.natCast_nonneg _
  rw [scoreOf_eq low (off b)] at nn
  rw [if_pos ad] at sa
  rw [if_pos hb] at sb
  have := all b b.isLt
  simp only [Bool.cond_eq_ite, Nat.blt_eq, Fin.lt_def] at this ⊢
  split_ifs at this <;> simp only [Nat.blt_eq, Nat.ble_eq] at this <;> omega
end RimeTwin.Pick

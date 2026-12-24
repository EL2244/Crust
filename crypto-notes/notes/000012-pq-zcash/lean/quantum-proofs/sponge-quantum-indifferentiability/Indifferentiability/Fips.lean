import Indifferentiability.Main
import Indifferentiability.Witness
import QuantumEngine.FipsInstance
/-! The sponge of FIPS 202 in the model; the bound by size; pins of the game. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Bits)
open Fips202 (blocks pad101 toB block_len)

section fips
variable {r c ℓ : ℕ} (π : Equiv.Perm (Bits r × Bits c))
def flat (s : Bits r × Bits c) : Fips202.Str := List.ofFn s.1 ++ List.ofFn s.2
/-- π on lists of r + c bits, outer part first. -/
def onLists (l : Fips202.Str) : Fips202.Str := flat (π (fun i => l.getD i 0, fun i => l.getD (r + i) 0))
/-- The string pad(N) 0^j, last block first. -/
def padZero (r : ℕ) (N : Fips202.Str) (j : ℕ) : List (Bits r) := List.replicate j 0 ++ ((blocks r N).map (toB r)).reverse
theorem on_flat (s : Bits r × Bits c) : onLists π (flat s) = flat (π s) := by
  rw [onLists]; congr 3 <;> funext i <;> simp [flat, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left]
theorem ofFn_toB {P : Fips202.Str} (h : P.length = r) : List.ofFn (toB r P) = P :=
  List.ext_getElem (by simp [h]) fun i a b => by simp [toB, List.getD_eq_getElem?_getD, b]
theorem flat_add (s : Bits r × Bits c) {P : Fips202.Str} (h : P.length = r) :
    List.zipWith (· + ·) (flat s) (P ++ List.replicate c 0) = flat (s + (toB r P, 0)) := by
  rw [flat, List.zipWith_append (by simp [h]), flat]
  congr 1 <;> refine List.ext_getElem (by simp [h]) fun i a _ => ?_
  · simp [toB, List.getD_eq_getElem?_getD, show i < P.length by simp at a; omega]
  · simp
theorem fips_absorb (Ps : List Fips202.Str) (l : ∀ P ∈ Ps, P.length = r) :
    Ps.foldl (fun S P => onLists π (List.zipWith (· + ·) S (P ++ List.replicate c 0))) (List.replicate (r + c) 0)
      = flat (absorb π (Ps.map (toB r)).reverse) := by
  induction Ps using List.reverseRecOn with
  | nil => simp [flat, absorb, List.ofFn_const, Pi.zero_def]
  | append_singleton Ps P ih =>
    rw [List.foldl_append, ih fun Q q => l Q (by simp [q]), List.map_append, List.reverse_append, List.foldl_cons, List.foldl_nil,
      flat_add _ (l P (by simp)), on_flat]; rfl
theorem fips_squeeze (u : List (Bits r)) (j : ℕ) : (onLists π)^[j] (flat (absorb π u)) = flat (absorb π (List.replicate j 0 ++ u)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, on_flat, List.replicate_succ, List.cons_append, absorb, Prod.mk_zero_zero, add_zero]
theorem fips_sponge (r0 : 0 < r) (N : Fips202.Str) (d : ℕ) (w : ℕ → Str (Bits r) ℓ) (h : ∀ j < (d + r - 1) / r, (w j).1 = padZero r N j) :
    Fips202.sponge (r + c) r (onLists π) N d = ((List.range ((d + r - 1) / r)).flatMap fun j => List.ofFn (sponge π (w j))).take d := by
  simp only [Fips202.sponge_eq_fast r0 (Nat.le_add_right r c) (f := onLists π) (fun _ => by simp [onLists, flat]), Fips202.Fast.sponge, Nat.add_sub_cancel_left, fips_absorb π _ (block_len r0 N), fips_squeeze]
  refine congrArg _ (List.flatMap_congr fun j a => ?_)
  rw [sponge, h j (List.mem_range.1 a), flat, List.take_left' (by simp)]; rfl
theorem padZero_str (r0 : 0 < r) (N : Fips202.Str) {j : ℕ} (h : N.length + 2 + j * r ≤ ℓ * r) : ∃ w : Str (Bits r) ℓ, w.1 = padZero r N j := by
  obtain ⟨n, a, b, e⟩ := Fips202.padded r0 N
  have l : (padZero r N j).length = j + n := by
    simp only [padZero, blocks, a, Nat.mul_div_cancel _ r0, List.length_append, List.length_replicate, List.length_reverse, List.length_map,
      List.length_range]
  have n0 : 0 < n := Nat.pos_of_ne_zero fun z => by simp [z] at b
  exact ⟨⟨padZero r N j, fun z => by rw [z] at l; simp at l; omega, l ▸ Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (a := r) (by
    rw [Nat.succ_mul, Nat.add_mul]; omega) r0.le)⟩, rfl⟩
theorem padZero_inj (r0 : 0 < r) {N N' : Fips202.Str} {j j' : ℕ} (h : padZero r N j = padZero r N' j') : N = N' ∧ j = j' := by
  have f : ∀ N j, ((padZero r N j).reverse.map List.ofFn).flatten = N ++ pad101 r N.length ++ List.replicate (j * r) 0 := fun N j => by
    obtain ⟨n, a, -⟩ := Fips202.padded r0 N
    have t : ∀ (P : Fips202.Str) m, ((List.range m).map fun i => (P.drop (i * r)).take r).flatten = P.take (m * r) := fun P m => by
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]; simp
    rw [padZero, List.reverse_append, List.reverse_reverse, List.map_append, List.flatten_append, List.map_map,
      List.map_congr_left (f := List.ofFn ∘ toB r) (g := id) fun P p => ofFn_toB (block_len r0 N P p), List.map_id]
    congr 1
    · simp only [blocks, t, a, Nat.mul_div_cancel _ r0]; rw [← a, List.take_length]
    · simp [List.ofFn_const, Pi.zero_def]
  have k : ∀ (j j' : ℕ) (A A' : Fips202.Str), List.replicate j 0 ++ 1 :: A = List.replicate j' 0 ++ 1 :: A' → j = j' := fun j => by
    induction j with
    | zero => rintro (_ | j') A A' h <;> simp_all [List.replicate_succ]
    | succ j ih =>
      rintro (_ | j') A A' h
      · simp [List.replicate_succ] at h
      · exact congrArg _ (ih j' A A' (by simpa [List.replicate_succ] using h))
  have e := (f N j).symm.trans ((congrArg (fun l => (l.reverse.map List.ofFn).flatten) h).trans (f N' j'))
  obtain rfl : j = j' := Nat.eq_of_mul_eq_mul_right r0 (k _ _ _ _ (by simpa [Fips202.pad101_eq] using congrArg List.reverse e))
  exact ⟨Fips202.unpad (by simpa only [Fips202.pad101_eq] using List.append_cancel_right e), rfl⟩
end fips

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
variable {W : Type} [Fintype W]
/-- Primitive queries plus the lengths of construction queries. -/
def Query.size : Query W R C ℓ → ℕ
  | .prim _ => 1
  | .cons k _ _ _ => k
def Dist.size (A : Dist W R C ℓ) : ℕ := (A.prog.map (·.1.size)).sum
theorem cost_le (A : Dist W R C ℓ) : A.cost ≤ 2 * A.size := by
  rw [Dist.size, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun s _ => by cases s.1 <;> simp [Query.cost, Query.size]
theorem by_size {s t : ℕ} (h : s ≤ 2 * t) (r c : ℕ) : 22 * √s ^ 3 / √(2 ^ c) + 9 * √s ^ 3 / √(2 ^ (r + c)) ≤ 90 * √t ^ 3 / √(2 ^ c) := by
  have a : √(s : ℝ) ≤ 1.4143 * √t := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (s : ℝ) ≤ 2 * t := by exact_mod_cast h
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]⟩
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 3
  have d : 9 * √s ^ 3 / √(2 ^ (r + c)) ≤ 9 * √s ^ 3 / √(2 ^ c) := div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)))
  refine (add_le_add le_rfl d).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_pow] at b; linarith [pow_nonneg (Real.sqrt_nonneg (t : ℝ)) 3]
/-- The construction query on the blocks a, b, reading both prefixes. -/
theorem two_blocks (π : Equiv.Perm (R × C)) (a b : R) (P) (z : R × C) (y : Fin 2 → R) :
    (Query.cons 2 (fun _ => ⟨[b, a], by simp, le_rfl⟩) (fun _ => le_rfl) fun _ _ => true : Query Unit R C 2).mat (M := Unit) (sponge π) P *ᵥ
      dirac (((), z, y), ()) = dirac (((), z, ![y 0 + (π (a, 0)).1, y 1 + (π (π (a, 0) + (b, 0))).1]), ()) := by
  simp only [Query.mat]
  rw [pm_pt]
  refine congrArg (fun v => dirac (((), z, v), ())) (funext fun i => ?_)
  fin_cases i <;> simp [addF, sponge, absorb, Str.pre]
/-- Ask forward at x, move the answer to the work space, ask the inverse there. -/
def roundTrip (x : R × C) : Dist (R × C) R C ℓ where
  init := dirac (0, 0, 0)
  unit := by rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq]; simp [dirac, apply_ite]
  prog := [(.prim fun _ => some (false, x), pm fun a => (a.2.1, a.1, a.2.2)), (.prim fun y => some (true, y), pm fun a => a)]
  uni := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨QueryEngine.pm_uni fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩, QueryEngine.pm_uni fun _ _ h => h⟩
theorem lft_pt {A M : Type} [Fintype A] [Fintype M] (σ : A → A) (a : A) (m : M) : lft (pm σ) *ᵥ dirac (a, m) = dirac (σ a, m) := by
  funext x; rw [mulVec, dotProduct, sum_eq_single (a, m) (fun y _ n => by simp [dirac, n]) (by simp)]
  by_cases h : x.2 = m <;> simp [lft, pm, dirac, Prod.ext_iff, h]
theorem round_trip (x : R × C) : (roundTrip x : Dist _ R C ℓ).cost = 2 ∧ pr (roundTrip x : Dist _ R C ℓ).real (fun a => a.2.1 = x) = 1 := by
  refine ⟨rfl, ?_⟩
  rw [Dist.real, pr_dens, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← card_univ, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [show ∀ f P, (roundTrip x : Dist _ R C ℓ).out f P () = run f P (roundTrip x).prog (dirac ((0, 0, 0), ())) from fun f P =>
    congrArg (run f P (roundTrip x).prog) (funext fun ⟨y, _⟩ => by simp only [roundTrip, dirac, if_true, Prod.mk.injEq, and_true]; congr)]
  simp only [roundTrip, run, Query.mat, lft_pt, pm_pt]
  rw [sum_pt fun y : Regs (R × C) R C ℓ × Unit => y.1.2.1 = x, if_pos (by simp [addZ, ans])]; simp
/-- The string of the blocks 0 and ρ. -/
def two (ρ : R) : Str R (ℓ + 2) := ⟨[ρ, 0], by simp, by simp⟩
/-- Ask for the hash ρ of the block 0, then for the hash of the blocks 0 and ρ. -/
def extend : Dist R R C (ℓ + 2) where
  init := dirac (0, 0, 0)
  unit := by rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq]; simp [dirac, apply_ite]
  prog := [(.cons 1 (fun _ => .one 0) (fun _ => le_rfl) fun _ _ => true, pm fun a => (a.1 + a.2.2 0, a.2)),
    (.cons 2 two (fun _ => le_rfl) fun _ i => decide (i = 1), pm fun a => a)]
  uni := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨QueryEngine.pm_uni fun ⟨_, _⟩ ⟨_, _⟩ h => by
      obtain ⟨a, rfl⟩ := Prod.mk.inj h; exact Prod.ext (add_right_cancel a) rfl, QueryEngine.pm_uni fun _ _ h => h⟩
omit [NeZero ℓ] in
/-- The two hashes agree when the inner part of π(0) is 0. -/
theorem extend_wins {M : Type} [Fintype M] (S) (s : M) : (extend : Dist R R C (ℓ + 2)).cost = 4 ∧
    1 / (Fintype.card C : ℝ) ≤ pr (extend : Dist R R C (ℓ + 2)).real (fun a => a.2.2 0 = a.2.2 1) ∧
    pr ((extend : Dist R R C (ℓ + 2)).idealWith S s) (fun a => a.2.2 0 = a.2.2 1) = 1 / Fintype.card R := by
  have ne : ∀ ρ : R, (Str.one 0 : Str R (ℓ + 2)) ≠ two ρ := fun ρ e => by simpa [Str.one, two] using congrArg (·.1.length) e
  have k : ∀ {M : Type} [Fintype M] (f : Str R (ℓ + 2) → R) P (s : M),
      ∑ x, (if x.1.2.2 0 = x.1.2.2 1 then ‖(extend : Dist R R C (ℓ + 2)).out f P s x‖ ^ 2 else 0)
      = if f (.one 0) = f (two (f (.one 0))) then 1 else 0 := fun f P s => by
    rw [show (extend : Dist R R C (ℓ + 2)).out f P s = run f P (extend : Dist R R C (ℓ + 2)).prog (dirac ((0, 0, 0), s)) from
      congrArg (run f P _) (funext fun ⟨y, m⟩ => by by_cases a : m = s <;> simp [extend, dirac, a])]
    simp only [extend, run, Query.mat, lft_pt, pm_pt]
    rw [sum_pt fun x : Regs R R C (ℓ + 2) × _ => x.1.2.2 0 = x.1.2.2 1]
    simp [addF, two, Str.one, Str.pre]; congr
  refine ⟨rfl, ?_, ?_⟩
  · have n : (0 : ℝ) < Fintype.card (Equiv.Perm (R × C)) := Nat.cast_pos.2 Fintype.card_pos
    rw [Dist.real, pr_dens, sum_congr rfl fun π _ => k _ _ _, le_div_iff₀ n, one_div_mul_eq_div,
      ← shift_count (fun π : Equiv.Perm (R × C) => (π 0).2) (fun κ π => Equiv.addRight (0, κ) * π) (fun _ => mul_right_injective _)
        (fun _ _ => rfl) _ fun _ => Iff.rfl]
    refine sum_le_sum fun π _ => ?_
    by_cases c : (π 0).2 = 0
    · have : π 0 + ((π 0).1, 0) = 0 := Prod.ext (ZModModule.add_self _) (by simp [c])
      simp [c, sponge, absorb, two, Str.one, Prod.mk_zero_zero, this]
    · rw [if_neg c]; positivity
  · rw [Dist.idealWith, pr_dens, sum_congr rfl fun F _ => k F _ _, shift_count (fun F => F (two (F (.one 0))) - F (.one 0))
      (fun r F => F + Pi.single (two (F (.one 0))) r) (fun r F G e => by
        have := congrFun e (.one 0)
        simp only [Pi.add_apply, Pi.single_eq_of_ne (ne _), add_zero] at this
        beta_reduce at e; rw [this] at e; exact add_right_cancel e)
      (fun r F => by simp [Pi.single_eq_of_ne (ne _), add_sub_right_comm]) _ fun F => by rw [sub_eq_zero, eq_comm], div_right_comm,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end SpongeIndiff

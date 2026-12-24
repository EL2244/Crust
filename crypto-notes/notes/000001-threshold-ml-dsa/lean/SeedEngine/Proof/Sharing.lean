import SeedEngine.Statement.Sharing
import SeedEngine.Proof.SharingTools

/-! # Proofs: sharing from seeds, and one value for each sum of products -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common

theorem onePolynomial : OnePolynomial := fun _ _ _ _ _ _ _ h p => Points.shares_point h _ p

theorem without_congr {H R : Type} [Zero R] {f : ℕ} {j : H} {p p' : Sets H f → R}
    (h : ∀ U : Sets H f, j ∉ U.1 → p U = p' U) : without j p = without j p' := by
  funext U
  unfold without
  split_ifs with hU
  · rfl
  · exact h U hU

theorem readsOwn : ReadsOwn := fun _ _ _ _ π _ a _ _ _ h => ⟨π.point_congr a h, without_congr h⟩

/-- The points of the members of `B` do not read the piece of `B`. -/
theorem point_update {H R V : Type} [Fintype H] [CommRing R] (π : Points H R) (a : R) {f : ℕ} (up : V → R) (B : Sets H f)
    (p : Sets H f → V) (z : V) {l : H} (hl : l ∈ B.1) :
    π.point a (fun U => up (update p B z U)) l = π.point a (fun U => up (p U)) l :=
  π.point_congr a fun U hU => by rw [update_of_ne (fun e : U = B => hU (e ▸ hl))]

/-- What `pr` reads of a value from seeds is the sum of its pieces. -/
theorem pr_sum_up {H σ ι : Type} (k : Kind H σ) (t : Finset ι) (p : ι → k.V) : k.pr (∑ i ∈ t, k.up (p i)) = ∑ i ∈ t, p i := by
  simp only [map_sum, k.pr_up]

theorem sum_update_eq {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] (p : ι → V) (i : ι) (z : V) :
    ∑ u, update p i z u = ∑ u ∈ univ.erase i, p u + z := by
  rw [sum_update_of_mem (mem_univ i), add_comm, sdiff_singleton_eq_erase]

theorem onePiece : OnePiece := by
  intro H σ _ k f s B p
  conv_rhs => rw [← unif_map_add (∑ U ∈ univ.erase B, p U), PMF.map_comp]
  congr 1
  funext z
  refine Prod.ext ?_ (funext fun l => point_update k.pts _ k.up B p z l.2)
  simp only [pr_sum_up, sum_update_eq, comp]

theorem linear : Linear := fun _ _ k _ _ S d _ _ _ _ _ c h h' =>
  ⟨Points.Shares.const k.pts _ S d c, h.add_max h', h.mul h', fun m => h.map m⟩

theorem interpolates : Interpolates := fun _ _ _ _ _ _ _ _ _ hd h => h.interpolate subset_rfl hd

theorem fills : Fills := fun _ _ _ _ _ h B v y =>
  ⟨Points.shares_fill h _ B v y, fun _ hl => Points.fill_mem h v y hl, fun _ hB hs _ hj => hs.eq_fill h hB hj⟩

/-- The terms of a panel sum to the form, in the ring of points. -/
theorem terms_sum {H R T U : Type} [Fintype T] [Fintype U] [CommRing R] (π : Points H R) {f : ℕ} {P : Finset H}
    {a : T → R} {x y : T → H → R} {x₀ y₀ : T → R} {a' : U → R} {w : U → H → R} {w₀ : U → R}
    (hx : ∀ t, π.Shares (a t) P f (x t) (x₀ t)) (hy : ∀ t, π.Shares (a t) P f (y t) (y₀ t))
    (hw : ∀ u, π.Shares (a' u) P f (w u) (w₀ u)) (hP : 2 * f + 1 ≤ #P ∨ (IsEmpty T ∧ f + 1 ≤ #P)) :
    ∑ j ∈ P, (∑ t, π.weight (a t) P j * (x t j * y t j) + ∑ u, π.weight (a' u) P j * w u j) =
      ∑ t, x₀ t * y₀ t + ∑ u, w₀ u := by
  rw [sum_add_distrib, sum_comm, sum_comm (s := P)]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rcases hP with hP | ⟨hT, _⟩
    · exact ((hx t).mul_two (hy t)).interpolate subset_rfl (by omega)
    · exact hT.elim t
  · exact sum_congr rfl fun u _ => (hw u).interpolate subset_rfl (by omega)

theorem oneValue : OneValue := by
  intro H σ T U _ _ k f P s x y x₀ y₀ s' w w₀ hx hy hw hP
  rw [← map_sum, terms_sum k.pts hx hy hw hP]

/-- A set with more members than another has a member outside it. -/
theorem exists_outside {H : Type} {M C : Finset H} (h : #C < #M) : ∃ j ∈ M, j ∉ C := exists_mem_notMem_of_card_lt_card h

theorem honestMembers : HonestMembers := by
  intro H f C M hC
  refine ⟨fun hM => ⟨fun U => ?_, fun hf => ?_⟩, fun hM => exists_outside (by omega)⟩
  · have h1 := card_union_le U.1 C
    have h2 := U.2
    obtain ⟨j, hj, hn⟩ := exists_outside (M := M) (C := U.1 ∪ C) (by omega)
    exact ⟨j, hj, fun h => hn (mem_union_left _ h), fun h => hn (mem_union_right _ h)⟩
  · obtain ⟨j, hj, hn⟩ := exists_outside (M := M) (C := C) (by omega)
    have h1 := card_insert_le j C
    obtain ⟨l, hl, hm⟩ := exists_outside (M := M) (C := insert j C) (by omega)
    exact ⟨j, hj, l, hl, fun e => hm (e ▸ mem_insert_self _ _), hn, fun h => hm (mem_insert_of_mem h)⟩

/-! ## The lifted bit -/
section Lifted
variable {n : ℕ}

/-- Reading modulo 2 is a map of rings. -/
def parityHom (n : ℕ) : ZMod (2 ^ (n + 1)) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)

theorem parity_eq (x : ZMod (2 ^ (n + 1))) : parity x = parityHom n x := by
  rw [parityHom, ZMod.castHom_apply, parity, ZMod.natCast_val]

theorem parity_val (b : ZMod 2) : parity ((b.val : ℕ) : ZMod (2 ^ (n + 1))) = b := by
  rw [parity_eq, map_natCast, ZMod.natCast_zmod_val]

theorem parity_square (x : ZMod (2 ^ (n + 1))) : parity (x ^ 2 + x) = 0 := by
  rw [parity_eq, map_add, map_pow]
  generalize parityHom n x = b
  revert b
  decide

/-- An odd value is a unit. -/
theorem isUnit_of_parity {x : ZMod (2 ^ (n + 1))} (h : parity x = 1) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_two_right, ← ZMod.natCast_eq_one_iff_odd]
  exact h

theorem eq_of_square {x y : ZMod (2 ^ (n + 1))} (h : x ^ 2 + x = y ^ 2 + y) (hp : parity x = parity y) : x = y := by
  have hu : IsUnit (x + y + 1) := by
    refine isUnit_of_parity ?_
    rw [parity_eq, map_add, map_add, map_one, ← parity_eq, ← parity_eq, hp]
    generalize parity y = b
    revert b
    decide
  have h0 : (x + y + 1) * (x - y) = 0 := by linear_combination h
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 h0)

theorem exists_root (θ : ZMod (2 ^ (n + 1))) (hθ : parity θ = 0) (b : ZMod 2) : ∃ x, x ^ 2 + x = θ ∧ parity x = b := by
  have hp : ∀ (x : ZMod (2 ^ (n + 1))) (c : ZMod 2), parity x = 0 → parity (x + ((c.val : ℕ) : ZMod (2 ^ (n + 1)))) = c := fun x c hx => by
    rw [parity_eq, map_add, ← parity_eq, ← parity_eq, hx, parity_val, zero_add]
  have inj : Injective fun x : ZMod (2 ^ (n + 1)) => x ^ 2 + x + (((parity x).val : ℕ) : ZMod (2 ^ (n + 1))) := by
    intro x y h
    have h1 : parity x = parity y := by
      rw [← hp _ (parity x) (parity_square x), ← hp _ (parity y) (parity_square y)]
      exact congrArg parity h
    simp only [h1, add_left_inj] at h
    exact eq_of_square h h1
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 inj) (θ + ((b.val : ℕ) : ZMod (2 ^ (n + 1))))
  have h1 : parity x = b := by
    rw [← hp _ (parity x) (parity_square x), ← hp θ b hθ]
    exact congrArg parity hx
  simp only [h1, add_left_inj] at hx
  exact ⟨x, hx, h1⟩

theorem isUnit_step (x : ZMod (2 ^ (n + 1))) : IsUnit (-1 - 2 * x) := by
  refine isUnit_of_parity ?_
  rw [parity_eq, map_sub, map_neg, map_one, map_mul, map_ofNat]
  generalize parityHom n x = b
  revert b
  decide

/-- Two roots of one value are equal or sum to `-1`, and the quotient is the bit that tells which. -/
theorem quotient_eq {x x₀ : ZMod (2 ^ (n + 1))} (h : x₀ ^ 2 + x₀ = x ^ 2 + x) :
    (x - x₀) * Ring.inverse (-1 - 2 * x₀) = ((parity x - parity x₀).val : ℕ) := by
  by_cases hp : parity x = parity x₀
  · rw [eq_of_square h.symm hp]
    simp
  · have h1 : parity x = parity (-1 - x₀) := by
      rw [parity_eq (-1 - x₀), map_sub, map_neg, map_one, ← parity_eq]
      revert hp
      generalize parity x = b
      generalize parity x₀ = c
      revert b c
      decide
    have h2 : x = -1 - x₀ := eq_of_square (by linear_combination -h) h1
    have h3 : (parity x - parity x₀).val = 1 := by
      revert hp
      generalize parity x = b
      generalize parity x₀ = c
      revert b c
      decide
    rw [h3, show x - x₀ = -1 - 2 * x₀ by rw [h2]; ring, Ring.mul_inverse_cancel _ (isUnit_step x₀), Nat.cast_one]

/-- The sum of two bits, in any ring. -/
theorem xor_val {R : Type} [CommRing R] (e c : ZMod 2) :
    ((e.val : ℕ) : R) + (1 - 2 * (e.val : ℕ)) * (c.val : ℕ) = ((e + c).val : ℕ) := by
  have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases h e with rfl | rfl <;> rcases h c with rfl | rfl <;> simp [h11, ZMod.val_one]
  ring

/-- The lifted wire for any root is the bit less the parity of the root. -/
theorem wire_eq {x x₀ : ZMod (2 ^ (n + 1))} (φ : ZMod 2) (h : x₀ ^ 2 + x₀ = x ^ 2 + x) :
    ((φ - parity x).val : ZMod (2 ^ (n + 1))) + (1 - 2 * (φ - parity x).val) * ((x - x₀) * Ring.inverse (-1 - 2 * x₀)) =
      ((φ - parity x₀).val : ℕ) := by
  rw [quotient_eq h, xor_val, sub_add_sub_cancel]

end Lifted

theorem lifted : Lifted := fun _ =>
  ⟨fun _ _ h => eq_of_square (congrArg Prod.fst h) (congrArg Prod.snd h), parity_square, exists_root,
    fun _ ϱ₀ φ hp h => ⟨isUnit_step ϱ₀, by rw [wire_eq φ h, hp, sub_zero]⟩⟩

/-! ## The map `γ` -/

/-- Each number below `2ⁿ` has `n` bits. -/
theorem exists_bits (n x : ℕ) (hx : x < 2 ^ n) : ∃ β : Fin n → Bool, ∑ i : Fin n, 2 ^ i.val * (β i).toNat = x := by
  induction n generalizing x with
  | zero => exact ⟨Fin.elim0, by simp at hx ⊢; omega⟩
  | succ n ih =>
    obtain ⟨β, hβ⟩ := ih (x / 2) (by rw [pow_succ] at hx; omega)
    refine ⟨Fin.cons (decide (x % 2 = 1)) β, ?_⟩
    have h : ∑ i : Fin n, 2 ^ (i.val + 1) * (β i).toNat = 2 * (x / 2) := by
      rw [← hβ, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, h]
    by_cases h2 : x % 2 = 1 <;> simp [h2] <;> omega

theorem bits_lt (n : ℕ) (β : Fin n → Bool) : ∑ i : Fin n, 2 ^ i.val * (β i).toNat < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih fun i => β i.castSucc
    have h2 : 2 ^ n * (β (Fin.last n)).toNat ≤ 2 ^ n := mul_le_of_le_one_right' (Bool.toNat_le _)
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem gamma_eq (β : Fin 23 → Bool) : ∑ i, gammaWeight i * (β i).toNat =
    (∑ i : Fin 23, 2 ^ i.val * (β i).toNat) - (∑ i : Fin 23, 2 ^ i.val * (β i).toNat) / 2 ^ 10 := by
  have hlow := bits_lt 10 fun i => β (Fin.castAdd 13 i)
  have hsum : ∑ i : Fin 23, 2 ^ i.val * (β i).toNat = ∑ i : Fin 10, 2 ^ i.val * (β (Fin.castAdd 13 i)).toNat +
      1024 * ∑ i : Fin 13, 2 ^ i.val * (β (Fin.natAdd 10 i)).toNat := by
    rw [Fin.sum_univ_add (a := 10) (b := 13), mul_sum]
    exact congrArg₂ _ rfl (sum_congr rfl fun i _ => by rw [Fin.val_natAdd, pow_add]; ring)
  have hγ : ∑ i, gammaWeight i * (β i).toNat = ∑ i : Fin 10, 2 ^ i.val * (β (Fin.castAdd 13 i)).toNat +
      1023 * ∑ i : Fin 13, 2 ^ i.val * (β (Fin.natAdd 10 i)).toNat := by
    rw [Fin.sum_univ_add (a := 10) (b := 13), mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
    · rw [gammaWeight, if_pos (by simp), Fin.val_castAdd]
    · have h : 2 ^ 10 * 2 ^ i.val - 2 ^ i.val = 1023 * 2 ^ i.val := by omega
      rw [gammaWeight, if_neg (by simp), Fin.val_natAdd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, h]
  rw [hγ, hsum]
  omega

theorem gamma : Gamma := by
  refine ⟨by decide, gamma_eq, fun β => ?_, fun x hx => ?_⟩
  · have := bits_lt 23 β
    rw [gamma_eq]
    omega
  · obtain ⟨β, hβ⟩ := exists_bits 23 (x + min (x / 1023) 8191) (by omega)
    exact ⟨β, by rw [gamma_eq, hβ]; omega⟩

end SeedEngine.Proof

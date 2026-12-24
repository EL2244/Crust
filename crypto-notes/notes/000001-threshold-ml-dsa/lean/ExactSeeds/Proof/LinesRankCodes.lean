import ExactSeeds.Proof.LinesRankSound
import ExactSeeds.Statement.Circuits
/-! # From the checker to the rank of a code, and the codes for nine and seventeen parties -/
noncomputable section
namespace ExactSeeds.Proof.Rank
open Classical Finset Common Matrix Lines

/-- A code in which party `i` holds `t + 1` columns. -/
abbrev Cyc (M t : ℕ) := Code (ZMod (M + 1)) (ZMod (M + 1)) (Option (Fin t) × ZMod (M + 1))
variable {M t : ℕ}
/-- The columns in the order of their dealers. -/
def col (M t k : ℕ) : Option (Fin t) × ZMod (M + 1) :=
  (if h : k % (t + 1) = 0 then none else some ⟨k % (t + 1) - 1, by have := Nat.mod_lt k (show 0 < t + 1 by omega); omega⟩, (k / (t + 1) : ℕ))
/-- The rows of the code modulo `p q`, packed. -/
def rows (w : ℕ) (c : Cyc M t) : List ℕ :=
  (List.range (M + 1)).map fun i => pack w ((M + 1) * (t + 1)) fun k => (c.E (i : ℕ) (col M t k) % 8556405757).toNat
/-- The linear form of column `k`. -/
def form (c : Cyc M t) (m k : ℕ) : (ZMod (M + 1) → ZMod m) →ₗ[ZMod m] ZMod m :=
  if k < (M + 1) * (t + 1) then ∑ i, c.mod m i (col M t k) • LinearMap.proj i else 0
theorem gen_map {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {P : ℕ → V → Prop} {x : ι → ℕ} {b : ι → V}
    (h : ∀ i, P (x i) (b i)) (l : List ι) : ∃ S : Submodule F V, Gen P (l.map x) S ∧ ∀ i ∈ l, b i ∈ S := by
  induction l with
  | nil => exact ⟨⊥, .nil, by simp⟩
  | cons i l ih =>
    obtain ⟨S, g, hS⟩ := ih
    refine ⟨_, .cons (h i) g, fun i' hi' => ?_⟩
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (hS _ hi')
variable {m w f : ℕ} [Fact m.Prime] (hm : ((N : ℕ) : ZMod m) = 0) (c : Cyc M t)
include hm in
theorem inv_rows (hw : N * (2 * N) ^ (M + 1) < 2 ^ w) (u : ZMod (M + 1) → ZMod m) : Inv w (form c m) 0 (rows w c) u := by
  have hlt : ∀ z : ℤ, (z % 8556405757).toNat < N := fun z => by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < 8556405757 by norm_num); simp only [N]; omega
  have hNw : N ≤ 2 ^ w := le_trans (Nat.le_mul_of_pos_right _ (by norm_num [N])) hw.le
  have hc : ∀ z : ℤ, (((z % 8556405757).toNat : ℕ) : ZMod m) = z := fun z => by
    have h0 : ((8556405757 : ℤ) : ZMod m) = 0 := by exact_mod_cast hm
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_def, Int.cast_sub, Int.cast_mul,
      h0, zero_mul, sub_zero]
  obtain ⟨S, g, hS⟩ := gen_map (F := ZMod m) (P := Rep w (form c m) 0 N)
    (x := fun i : ℕ => pack w ((M + 1) * (t + 1)) fun k => (c.E (i : ℕ) (col M t k) % 8556405757).toNat)
    (b := fun i : ℕ => Pi.single (i : ZMod (M + 1)) 1) (fun i k => by
      rw [limb_pack _ _ fun k => (hlt _).trans_le hNw, zero_add, form]
      split_ifs
      · refine ⟨(hlt _).le, ?_⟩
        simp [hc, Pi.single_apply, Code.mod]
      · simp) (List.range (M + 1))
  refine ⟨N, S, g, by simpa [rows] using hw, ?_⟩
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  simpa using hS i.val (List.mem_range.2 (ZMod.val_lt i))
/-- A code hides if the only vector that the columns outside a small set annihilate is zero. -/
theorem hides_of (hd : ∀ d, c.dealer d = d.2) (h : ∀ (u : ZMod (M + 1) → ZMod m) (C : Finset ℕ), #C ≤ f →
    (∀ e ∉ C, ∀ s < t + 1, form c m ((t + 1) * e + s) u = 0) → u = 0) : c.Hides m f := by
  intro C hC
  suffices hli : LinearIndependent (ZMod m)
      ((c.mod m).submatrix id (Subtype.val : {d // c.dealer d ∉ C} → _)).row by convert hli.rank_matrix
  refine Fintype.linearIndependent_iff.2 fun u hu => congrFun (h u (C.image ZMod.val)
    (card_image_le.trans hC) fun e he s hs => ?_)
  rw [form]
  split_ifs with hk
  · have hdiv : ((t + 1) * e + s) / (t + 1) = e := by rw [Nat.mul_add_div t.succ_pos, Nat.div_eq_of_lt hs, add_zero]
    have heM : e < M + 1 := by
      by_contra hn
      have : (t + 1) * (M + 1) ≤ (t + 1) * e := Nat.mul_le_mul_left _ (by omega)
      rw [mul_comm (M + 1)] at hk; omega
    have hout : c.dealer (col M t ((t + 1) * e + s)) ∉ C := fun hin => he (mem_image.2 ⟨_, hin, by
      rw [hd]; simp only [col, hdiv]; exact ZMod.val_cast_of_lt heM⟩)
    have := congrFun hu ⟨_, hout⟩
    simpa [Finset.sum_apply, mul_comm, Matrix.row] using this
  · rfl
include hm in
theorem hides_of_walk (hd : ∀ d, c.dealer d = d.2) (hw : N * (2 * N) ^ (M + 1) < 2 ^ w) {n : ℕ}
    (h : walk w (t + 1) n f (rows w c) = true) : c.Hides m f :=
  hides_of c hd fun u C hC hu => walk_sound hm n 0 f _ (inv_rows hm c hw u) ⟨C, hC, fun e _ => hu e⟩ h
theorem primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
theorem zeroQ : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num [N, q])
theorem zeroP : ((N : ℕ) : ZMod 1021) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num [N])
theorem walk9 : walk 350 2 9 4 (rows (M := 8) 350 code9) = true := by decide +kernel
theorem walk17 : walk 630 3 17 8 (rows (M := 16) 630 code17) = true := by decide +kernel
end ExactSeeds.Proof.Rank

namespace ExactSeeds.Proof
open Common Lines Rank
theorem rank9 : Rank9 :=
  haveI := primeQ
  ⟨hides_of_walk (M := 8) zeroQ code9 (fun _ => rfl) (by decide +kernel) walk9,
    hides_of_walk (M := 8) zeroP code9 (fun _ => rfl) (by decide +kernel) walk9⟩
theorem rank17 : Rank17 :=
  haveI := primeQ
  ⟨hides_of_walk (M := 16) zeroQ code17 (fun _ => rfl) (by decide +kernel) walk17,
    hides_of_walk (M := 16) zeroP code17 (fun _ => rfl) (by decide +kernel) walk17⟩
end ExactSeeds.Proof

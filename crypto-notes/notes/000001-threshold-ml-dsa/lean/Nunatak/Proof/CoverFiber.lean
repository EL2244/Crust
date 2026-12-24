import Nunatak.Proof.Cover
import Nunatak.Statement.Attempt
import Mathlib
/-! # Coverage for vectors of pieces

A nonce holds a piece of `ℤ/8q` at each of its 1280 places, and the commitment a piece of `ℤ/16q` at each of its 1536
places. Coverage holds at each place with the hidden piece in any of the three places (`cover3`), and the places do not
interact, so it holds for whole vectors (`coverVec`): with the two known pieces fixed, as the hidden vector runs over all
vectors, its rounding and the representatives of its remainders take each value once. So the hidden vectors with a given
rounding form a set of exactly `q^n` points (`card_fiber`), and a nonce piece drawn given its rounding is uniform on that
set (`given_fiber`). Read modulo `q`, the sum of the three pieces is the representative of the remainder, and a
representative is fixed by its class modulo `q`; so the rounding and the sum modulo `q` fix the hidden piece
(`hidden_eq`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- The three pieces at place `i` of three vectors. -/
def at3 {ι α : Type} (X : Fin 3 → ι → α) (i : ι) : Fin 3 → α := fun K => X K i

theorem at3_update {ι α : Type} (X : Fin 3 → ι → α) (J : Fin 3) (x : ι → α) (i : ι) :
    at3 (update X J x) i = update (at3 X i) J (x i) := by
  funext K
  by_cases h : K = J
  · subst h; simp [at3]
  · simp [at3, update_of_ne h]

theorem succ_ne (J : Fin 3) : J + 1 ≠ J := by fin_cases J <;> decide
theorem succ_succ_ne (J : Fin 3) : J + 2 ≠ J := by fin_cases J <;> decide

/-- The start of the window does not read the hidden piece. -/
theorem start3_update {k : ℕ} (b : ℕ) (J : Fin 3) (P : Fin 3 → ZMod (k * q)) (x : ZMod (k * q)) :
    start3 b J (update P J x) = start3 b J P := by
  unfold start3
  rw [update_of_ne (succ_ne J), update_of_ne (succ_succ_ne J)]

/-- Two integers of one window `[a, a + q)` with the same class modulo `q` are equal. -/
theorem window_inj {a N N' : ℤ} (h1 : a ≤ N ∧ N < a + q) (h2 : a ≤ N' ∧ N' < a + q) (h : (N : Fq) = (N' : Fq)) :
    N = N' := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub N' N q).1 h.symm
  obtain ⟨t, ht⟩ := this
  have e : ((q : ℕ) : ℤ) = 8380417 := by norm_num
  rw [e] at h1 h2 ht
  omega

/-- **The rounding and the sum modulo `q` fix the hidden piece**, at `k = 8` or `k = 16`. -/
theorem hidden_eq {k : ℕ} (b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (P : Fin 3 → ZMod (k * q)) {x y : ZMod (k * q)}
    (hr : rnd3 k b (update P J x) = rnd3 k b (update P J y))
    (hs : ∑ K, ((update P J x K).val : Fq) = ∑ K, ((update P J y K).val : Fq)) : x = y := by
  have hc := cover3 k b hk J P
  have ex := hc.2.1 x
  have ey := hc.2.1 y
  rw [Fin.sum_univ_three, Fin.sum_univ_three, sum_val_eq k b hk (start3 b J P), sum_val_eq k b hk (start3 b J P)] at hs
  have hN := window_inj ex ey hs
  obtain ⟨z, -, hz⟩ := hc.2.2 _ _ ex.1 ex.2
  exact (hz x ⟨rfl, rfl⟩).trans (hz y ⟨hr.symm, hN.symm⟩).symm

section Vector
variable {ι : Type} {k : ℕ}

/-- **Coverage for vectors.** With the pieces other than `J` fixed, for every rounding `g` and every `N` in the product
of the windows, exactly one hidden vector has that rounding and those representatives. -/
theorem coverVec (b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (g : ι → ZMod k) (N : ι → ℤ)
    (hN : ∀ i, start3 b J (at3 X i) ≤ N i ∧ N i < start3 b J (at3 X i) + q) :
    ∃! x : ι → ZMod (k * q), (∀ i, rnd3 k b (at3 (update X J x) i) = g i) ∧
      ∀ i, repFrom k (start3 b J (at3 X i)) (rem3 k b (at3 (update X J x) i)) = N i := by
  simp only [at3_update]
  have h : ∀ i, ∃ y, (rnd3 k b (update (at3 X i) J y) = g i ∧
      repFrom k (start3 b J (at3 X i)) (rem3 k b (update (at3 X i) J y)) = N i) ∧
      ∀ z, (rnd3 k b (update (at3 X i) J z) = g i ∧
        repFrom k (start3 b J (at3 X i)) (rem3 k b (update (at3 X i) J z)) = N i) → z = y :=
    fun i => (cover3 k b hk J (at3 X i)).2.2 (g i) (N i) (hN i).1 (hN i).2
  choose x hx huniq using h
  exact ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, fun y hy => funext fun i => huniq i (y i) ⟨hy.1 i, hy.2 i⟩⟩

/-- Each representative of a hidden vector lies in its window. -/
theorem repVec_mem (b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (x : ι → ZMod (k * q))
    (i : ι) : start3 b J (at3 X i) ≤ repFrom k (start3 b J (at3 X i)) (rem3 k b (at3 (update X J x) i)) ∧
      repFrom k (start3 b J (at3 X i)) (rem3 k b (at3 (update X J x) i)) < start3 b J (at3 X i) + q := by
  rw [at3_update]
  exact (cover3 k b hk J (at3 X i)).2.1 (x i)

variable [Fintype ι] [DecidableEq ι] [NeZero (k * q)]

/-- The hidden vectors that give the rounding `g`. It is irreducible, since unfolding it lists the vectors. -/
@[irreducible] def fiber (k b : ℕ) [NeZero (k * q)] (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (g : ι → ZMod k) :
    Finset (ι → ZMod (k * q)) :=
  univ.filter fun x => ∀ i, rnd3 k b (at3 (update X J x) i) = g i

theorem mem_fiber (b : ℕ) (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (g : ι → ZMod k) (x : ι → ZMod (k * q)) :
    x ∈ fiber k b J X g ↔ ∀ i, rnd3 k b (at3 (update X J x) i) = g i := by
  unfold fiber
  simp only [mem_filter, mem_univ, true_and]

/-- **The fiber has exactly `q^n` points**: the representatives of the remainders map it one to one onto the product of
the windows. -/
theorem card_fiber (b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (g : ι → ZMod k) :
    (fiber k b J X g).card = q ^ Fintype.card ι := by
  have hbij : (fiber k b J X g).card =
      (Fintype.piFinset fun i => Ico (start3 b J (at3 X i)) (start3 b J (at3 X i) + q)).card := by
    refine Finset.card_bij (fun x _ i => repFrom k (start3 b J (at3 X i)) (rem3 k b (at3 (update X J x) i))) ?_ ?_ ?_
    · intro x _
      simp only [Fintype.mem_piFinset, mem_Ico]
      exact fun i => repVec_mem b hk J X x i
    · intro x hx y hy hxy
      have hx' := (mem_fiber b J X g x).1 hx
      have hy' := (mem_fiber b J X g y).1 hy
      obtain ⟨z, -, hz⟩ := coverVec b hk J X g _ (repVec_mem b hk J X x)
      exact (hz x ⟨hx', fun i => rfl⟩).trans (hz y ⟨hy', fun i => (congrFun hxy i).symm⟩).symm
    · intro N hN
      obtain ⟨x, hx, -⟩ := coverVec b hk J X g N (fun i => mem_Ico.1 (Fintype.mem_piFinset.1 hN i))
      exact ⟨x, (mem_fiber b J X g x).2 hx.1, funext hx.2⟩
  rw [hbij, Fintype.card_piFinset]
  simp [Int.card_Ico]

theorem fiber_nonempty (b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (X : Fin 3 → ι → ZMod (k * q)) (g : ι → ZMod k) :
    (fiber k b J X g).Nonempty := by
  rw [← Finset.card_pos, card_fiber b hk]
  positivity

end Vector

/-- A uniform draw given a test that some value passes is a uniform draw from the values that pass it. -/
theorem given_unif_eq {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] :
    given (unif α) P = (unif {a // P a}).map Subtype.val := by
  obtain ⟨a0, h0⟩ := ‹Nonempty {a // P a}›
  rw [given, dif_pos ⟨a0, h0, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' b, {x | P x}.indicator (unif α) b = Fintype.card {a // P a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Fintype.card_subtype]
    simp [Set.indicator, ← Finset.sum_filter]
  rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
  by_cases h : P a
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, PMF.uniformOfFintype_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
    simp [Set.indicator, h]

/-- The image of a uniform draw under a one-to-one map onto a set of the same size is uniform. -/
theorem unif_map_inj {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (inj : Injective f)
    (card : Fintype.card α = Fintype.card β) : (unif α).map f = unif β := by
  have bij : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩
  ext y
  obtain ⟨x, rfl⟩ := bij.2 y
  rw [PMF.map_apply, tsum_eq_single x (fun x' hx' => if_neg fun e => hx' (inj e).symm)]
  simp [card]

/-- The rounding of a nonce, place by place. -/
theorem gOf_eq_iff (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : gOf X = g ↔ ∀ i, rnd3 8 16 (at3 X i) = g i := by
  simp only [funext_iff, gOf, rnd3, at3]

/-- A uniform draw from a finite set, through the subtype. -/
theorem unif_subtype_map {α : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty) [Nonempty {x // x ∈ s}] :
    (unif {x // x ∈ s}).map Subtype.val = PMF.uniformOfFinset s hs := by
  ext a
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  by_cases h : a ∈ s
  · rw [tsum_eq_single ⟨a, h⟩ (fun b hb => if_neg fun e => hb (Subtype.ext e.symm)), if_pos rfl, if_pos h,
      PMF.uniformOfFintype_apply, Fintype.card_coe]
  · rw [if_neg h]
    exact ENNReal.tsum_eq_zero.2 fun b => if_neg fun (e : a = b.1) => h (by rw [e]; exact b.2)

/-- The nonce pieces whose rounding, with the known pieces of `X`, is `g`. -/
abbrev nonceFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : Finset NoncePiece := fiber 8 16 J X g

theorem nonceFiber_nonempty (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : (nonceFiber J X g).Nonempty :=
  fiber_nonempty (k := 8) 16 (Or.inl rfl) J X g

theorem card_nonceFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    (nonceFiber J X g).card = q ^ 1280 := by
  rw [nonceFiber, card_fiber (k := 8) 16 (Or.inl rfl), Fintype.card_fin]

theorem mem_nonceFiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) :
    x ∈ nonceFiber J X g ↔ gOf (update X J x) = g := by
  rw [nonceFiber, mem_fiber, gOf_eq_iff]

/-- **Given its rounding, the hidden piece of a nonce is uniform on the fiber**, a set of exactly `q^1280` points
(`card_nonceFiber`). -/
theorem given_fiber (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    given (unif NoncePiece) (fun x => gOf (update X J x) = g) =
      PMF.uniformOfFinset (nonceFiber J X g) (nonceFiber_nonempty J X g) := by
  have : Nonempty {x // x ∈ nonceFiber J X g} :=
    ⟨⟨(nonceFiber_nonempty J X g).choose, (nonceFiber_nonempty J X g).choose_spec⟩⟩
  have e : (fun x => gOf (update X J x) = g) = fun x => x ∈ nonceFiber J X g := by
    funext x
    exact propext (mem_nonceFiber J X g x).symm
  rw [e, given_unif_eq]
  convert unif_subtype_map (nonceFiber J X g) (nonceFiber_nonempty J X g)

end Nunatak

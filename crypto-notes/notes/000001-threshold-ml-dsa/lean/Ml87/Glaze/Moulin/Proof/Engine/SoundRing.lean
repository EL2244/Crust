import Ml87.Glaze.Moulin.Proof.Engine.FactsCong
import Ml87.Glaze.Moulin.Proof.Engine.FactsGamma
import Ml87.Glaze.Moulin.Proof.Engine.SoundPlan
-- A copy of `Moulin.Proof.Engine.SoundRing`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {ι : Type} {d N M : ℕ} {x y γ : O}

theorem co_le_size (x : O) (i : ℕ) : (co x i).natAbs ≤ size x := size_le_iff.1 le_rfl i
theorem abs_co_le (x : O) (i : ℕ) : |co x i| ≤ size x := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast co_le_size x i
theorem size_le_of_abs {b : ℕ} (h : ∀ i < 16384, |co x i| ≤ b) : size x ≤ b := size_le_iff.2 fun i => by
  by_cases hi : i < 16384
  · have := h i hi; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  · simp [co_eq_zero x (not_lt.1 hi)]
theorem size_zero : size 0 = 0 := Nat.le_zero.1 (size_le_iff.2 fun i => by simp [co_zero])
theorem size_add (x y : O) : size (x + y) ≤ size x + size y := size_le_iff.2 fun i => by
  have := co_le_size x i; have := co_le_size y i; rw [co_add]; omega
theorem size_neg (x : O) : size (-x) = size x :=
  le_antisymm (size_le_iff.2 fun i => by have := co_le_size x i; rw [co_neg]; omega)
    (size_le_iff.2 fun i => by have := co_le_size (-x) i; rw [co_neg] at this; omega)
theorem size_sub (x y : O) : size (x - y) ≤ size x + size y := by
  rw [sub_eq_add_neg, ← size_neg y]; exact size_add _ _
theorem size_smul (a : ℤ) (x : O) : size (a • x) ≤ a.natAbs * size x := size_le_iff.2 fun i => by
  rw [co_smul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (co_le_size x i)
theorem size_sum (s : Finset ι) (f : ι → O) : size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [size_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (size_add _ _).trans (by omega)
theorem size_strand (hd : d ∣ 16384) (j : ℕ) (x : O) : size (strand d j x) ≤ size x := size_le_iff.2 fun i => by
  rw [co_strand hd]; split_ifs
  · exact co_le_size _ _
  · simp
theorem lenSq_nonneg (x : O) : 0 ≤ lenSq x := sum_nonneg fun _ _ => sq_nonneg _
theorem co_sq_le (x : O) (i : ℕ) : co x i ^ 2 ≤ lenSq x := by
  by_cases hi : i < 16384
  · exact single_le_sum (f := fun i => co x i ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
  · rw [co_eq_zero x (not_lt.1 hi)]; simpa using lenSq_nonneg x
theorem size_le_of_lenSq {b : ℕ} (h : lenSq x ≤ (b : ℤ) ^ 2) : size x ≤ b := size_le_of_abs fun i _ =>
  abs_le_of_sq_le_sq' ((co_sq_le x i).trans h) (by positivity) |> abs_le.2
theorem lenSq_le_len2 [Fintype ι] (v : ι → O) (s : ι) : lenSq (v s) ≤ len2 v :=
  single_le_sum (f := fun s => lenSq (v s)) (fun _ _ => lenSq_nonneg _) (mem_univ s)
theorem co_cen (N : ℕ) (x : O) {i : ℕ} (hi : i < 16384) : co (cen N x) i = (co x i : ZMod N).valMinAbs := by
  rw [cen, co_onCo, if_pos hi]
theorem in_onCo (hd : d ∣ 16384) {f : ℤ → ℤ} (hf : f 0 = 0) (hx : In d x) : In d (onCo f x) :=
  (In_iff hd).2 fun i hi => by rw [co_onCo, (In_iff hd).1 hx i hi, hf, ite_self]
theorem in_cen (hd : d ∣ 16384) (N : ℕ) (hx : In d x) : In d (cen N x) := in_onCo hd (by simp) hx
theorem in_pos (hd : d ∣ 16384) (N : ℕ) (hx : In d x) : In d (pos N x) := in_onCo hd (by simp) hx

theorem cong_map {f : O → O} (hf : ∀ x y, f (x + y) = f x + f y) (h : Cong N x y) : Cong N (f x) (f y) := by
  obtain ⟨z, hz⟩ := h
  let g : O →+ O := AddMonoidHom.mk' f hf
  exact ⟨f z, by have := congrArg g hz; rwa [map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this⟩
theorem cong_of_eq (h : x = y) : Cong N x y := h ▸ Cong.refl N x
theorem cong_sub_zero : Cong N (x - y) 0 ↔ Cong N x y := by simp [Cong]
theorem cen_eq_zero (h : Cong N x 0) : cen N x = 0 := by
  rw [cen_congr h]; exact ext_co fun i hi => by rw [co_cen N 0 hi, co_zero]; simp
theorem eq_of_cong_lt (h : Cong N x y) (hs : size (x - y) < N) : x = y := ext_co fun i _ => by
  have h1 := ((cong_iff N x y).1 h i).symm.dvd
  have h2 := co_le_size (x - y) i
  rw [co_sub] at h2
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simpa using h2.trans_lt hs)
  omega
theorem zero_of_gap {a f : O} {b : ℕ} (h : Cong N ((b : ℤ) • a) f) (hf : size f < b) (hN : b * size a + size f < N) :
    a = 0 := by
  have e : (b : ℤ) • a = f := eq_of_cong_lt h ((size_sub _ _).trans_lt (by
    have := size_smul b a; simp only [Int.natAbs_natCast] at this; omega))
  refine ext_co fun i _ => ?_
  have h1 := co_le_size f i
  rw [← e, co_smul, Int.natAbs_mul, Int.natAbs_natCast, e] at h1
  have h2 : b * (co a i).natAbs < b * 1 := by omega
  have := Nat.lt_of_mul_lt_mul_left h2
  rw [co_zero]; omega
theorem three_dvd {a b c n : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (i : Fin 3) : ![a, b, c] i ∣ n := by
  fin_cases i
  exacts [ha, hb, hc]
theorem modOf_dvd (i : Fin 3) : modOf i ∣ Q := by
  rw [modOf]; exact three_dvd dvd_rfl QK_dvd_Q Q0_dvd_Q i

theorem Gap.in128 (h : Gap γ) : In 128 γ := by
  obtain ⟨c, c', -, rfl⟩ := h; exact In.sub (by norm_num) (In_gamma c) (In_gamma c')
theorem Gap.size_mul (h : Gap γ) (y : O) : size (γ * y) ≤ 64 * size y := by
  obtain ⟨c, c', -, rfl⟩ := h; exact size_gamma_sub_mul c c' y
theorem Gap.inv (h : Gap γ) : ∃ δ, In 128 δ ∧ Cong Q (γ * δ) 1 := by
  obtain ⟨c, c', hc, rfl⟩ := h; exact gamma_sub_unit hc
theorem Gap.cancel (h : Gap γ) (hM : M ∣ Q) (e : Cong M (γ * x) (γ * y)) : Cong M x y := by
  obtain ⟨δ, -, hδ⟩ := h.inv
  have h1 := hδ.of_dvd hM
  have h2 (v : O) : Cong M (δ * (γ * v)) v := by
    have := h1.mul (Cong.refl M v); rwa [one_mul, show γ * δ * v = δ * (γ * v) by ring] at this
  exact (h2 x).symm.trans (((Cong.refl M δ).mul e).trans (h2 y))
theorem Fit.mem {D : Scene G} {j : Party G} (h : Fit D j) : j ∈ D.t.old \ G.C := by
  have := List.mem_of_mem_head? (Option.mem_def.2 h.head)
  simpa [honest] using this
theorem card_on (hG : G.Ok) (ρ : ℕ) : #(G.on ρ) ≤ 128 := by
  have : #(G.on ρ) ≤ #(Icc 1 128) := card_le_card_of_injOn G.point (fun j _ => by
    simpa using hG.1 j) (hG.2 ρ).1.injOn
  simpa using this
theorem Fit.card {D : Scene G} {j : Party G} (h : Fit D j) : D.T ≤ 128 := by
  have ht := h.task.2
  unfold Scene.T Task.old
  split <;> rename_i hk <;> rw [hk] at ht
  · exact card_on h.setup _
  · exact (card_le_card ht.1).trans (card_on h.setup _)
  · exact (card_le_card ht.1).trans (card_on h.setup _)
end Moulin.Engine.Sound

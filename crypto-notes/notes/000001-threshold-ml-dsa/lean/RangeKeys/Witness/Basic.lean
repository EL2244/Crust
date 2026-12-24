import RangeKeys.Witness.Statement
import RangeKeys.Proof.Agree
import ShortLived.Proof.Rows
import Common.Tools.Calls
import Common.Tools.Encoding
import Common.Tools.Ring
/-! # Premises, decoding and the controls that need no run -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function Polynomial
variable {G : Setting}

/-! ## Decoding -/
theorem point_inj (h : G.N ≤ 128) {l l' : Party G} (e : ((l.val + 1 : ℕ) : Fq) = (l'.val + 1 : ℕ)) : l = l' := by
  have h1 := l.isLt; have h2 := l'.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at e
  exact Fin.ext (by omega)
/-- The weights at 0 read off the constant coefficient. -/
theorem weights_pow {n : ℕ} {x : Fin n → Fq} (hx : Injective x) {k : ℕ} (hk : k < n) :
    ∑ i, (∏ j ∈ univ.erase i, x j / (x j - x i)) * x i ^ k = if k = 0 then 1 else 0 := by
  have h := Lagrange.eq_interpolate (s := univ) (v := x) (f := (X : Fq[X]) ^ k) hx.injOn
    (by rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast hk)
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_pow, eval_X, zero_pow_eq] at h0
  rw [h0]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, Lagrange.basis, eval_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, ← neg_sub (x j), inv_neg, neg_mul_neg,
    div_eq_inv_mul]
variable {M : Type} [AddCommGroup M] [Module Fq M] (S : Fin G.D ↪ Party G)
theorem atZero_poly (h : G.N ≤ 128) (v : M) (coef : Fin G.f → M) :
    atZero S (fun l => v + ∑ k, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) • coef k) = v := by
  have hx : Injective fun i => (((S i).val + 1 : ℕ) : Fq) := fun i j e => S.injective (point_inj h e)
  have h0 := weights_pow hx (k := 0) (Nat.succ_pos _)
  have hk (k : Fin G.f) := weights_pow hx (k := k.val + 1) (Nat.succ_lt_succ k.isLt)
  simp only [pow_zero, mul_one, if_true] at h0
  simp only [atZero, smul_add, sum_add_distrib, ← sum_smul, h0, one_smul, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, hk, Nat.succ_ne_zero, if_false, zero_smul, sum_const_zero, add_zero]
theorem decodes : Decodes := fun _ h S c => atZero_poly S h _ c.coef
theorem atZero_add (u u' : Party G → M) : atZero S (fun l => u l + u' l) = atZero S u + atZero S u' := by
  simp only [atZero, smul_add, sum_add_distrib]
theorem atZero_sum {ι : Type} (I : Finset ι) (u : ι → Party G → M) :
    atZero S (fun l => ∑ i ∈ I, u i l) = ∑ i ∈ I, atZero S (u i) := by
  simp only [atZero, smul_sum]; exact sum_comm
theorem atZero_map {M' : Type} [AddCommGroup M'] [Module Fq M'] (φ : M →ₗ[Fq] M') (u : Party G → M) :
    atZero S (fun l => φ (u l)) = φ (atZero S u) := by simp only [atZero, map_sum, map_smul]
theorem atZero_scale (c : Fin 256 → ℤ) (u : Party G → Vec 5 Fq) :
    atZero S (fun l => scale c (u l)) = scale c (atZero S u) := by simp only [atZero, scale_sum, scale_smul]
theorem atZero_congr {u u' : Party G → M} (h : ∀ i, u (S i) = u' (S i)) : atZero S u = atZero S u' :=
  sum_congr rfl fun i _ => by rw [h i]
theorem atZero_apply {ι : Type} (u : Party G → ι → M) (i : ι) : atZero S u i = atZero S fun l => u l i := by
  simp only [atZero, Finset.sum_apply, Pi.smul_apply]
theorem atZero_op (h : G.N ≤ 128) (c : Coins G) : atZero S (fun l => (c.share l).1) = c.op :=
  (atZero_map S (LinearMap.fst Fq Op (Vec 5 Fq)) c.share).trans (congrArg Prod.fst (decodes G h S c))
theorem atZero_vec (h : G.N ≤ 128) (c : Coins G) : atZero S (fun l => (c.share l).2) = modq c.x.1 :=
  (atZero_map S (LinearMap.snd Fq Op (Vec 5 Fq)) c.share).trans (congrArg Prod.snd (decodes G h S c))

/-! ## The premises -/
theorem met : Met := by
  intro N U L C pre w hw h1 h2 hC G
  refine ⟨?_, (Rows.rowsFit w hw L).1, ?_, (Rows.rowsFit w hw L).2.2.2⟩
  · obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hC (by rw [Fintype.card_fin]; omega)
    refine ⟨(T.orderEmbOfFin hc).toEmbedding, ⟨h1, h2⟩, fun j hj => ?_, fun pk terms pk' terms' e => ?_, ?_, fun k m => ?_,
      fun k m σ => ?_⟩
    · have : j ∈ Set.range (T.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hT hj
      exact this
    · have e : pre ++ pk.encode ++ terms = pre ++ pk'.encode ++ terms' := e
      rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
      exact (List.append_inj e (by rw [PK.length_encode, PK.length_encode])).1
    · exact fun _ _ => trivial
    · exact Prog.Calls.sign (k := 1) (fun x => Prog.Calls.call_one x) 55 1000 k.1 k.2 m
    · exact (Prog.Calls.accepts (k := 1) (fun x => Prog.Calls.call_one x) 55 _ m σ).mono (by norm_num)
  · have hΛ : G.Λ = 16 + G.ny + 48 := rfl
    refine ⟨⟨univ, fun _ _ => 0, fun _ => ⟨0, by omega⟩, fun _ n => ⟨16 + min n G.ny, by omega⟩⟩, ?_, fun i => ⟨?_, fun n => ?_, ?_⟩⟩
    · show (N - 1) / 3 + 1 ≤ #(univ : Finset (Fin N)); rw [card_univ, Fintype.card_fin]; omega
    · show 0 < 16; omega
    · show 16 ≤ 16 + _; omega
    · intro n hn n' hn' e
      have := congrArg Fin.val e
      simp only [Set.mem_Iio] at hn hn'
      simp only at this; omega

/-! ## Controls -/
theorem tooFew : TooFew := fun G h => ⟨(G.C.orderEmbOfFin h).toEmbedding, fun i => orderEmbOfFin_mem _ h i⟩
theorem lateOffset : LateOffset := fun G A target => ⟨fun x => target - x, fun x => by
  show steered G.R A (dec (target - x + x)) = _; rw [sub_add_cancel]⟩
theorem splits : Splits := by
  refine ⟨fun G hN hC κ d d' => ?_, fun G hN hC => ?_⟩
  · have h2 : 1 < #G.Cᶜ := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨l, hl, l', hl', ne⟩ := one_lt_card.1 h2
    let p (d : Deal G) : Process G := ⟨fun _ => none, some d, none, none, fun _ => none, fun _ => none⟩
    let s : State G := ⟨fun _ _ => False, fun _ j => if j = l then p d else p d', []⟩
    have one {P : Party G → Prop} {j} (hj : j ∈ G.Cᶜ) (hp : P j) : Quorum P := by
      have : 0 < #{i | i ∉ G.C ∧ P i} := card_pos.2 ⟨j, by simpa using ⟨mem_compl.1 hj, hp⟩⟩
      have hf : G.f = 1 := by rw [Setting.f, hN]
      unfold Quorum; omega
    have e : (s.proc κ l).deal = some d := by simp [s, p]
    have e' : (s.proc κ l').deal = some d' := by simp [s, p, ne.symm]
    exact ⟨s, l, l', mem_compl.1 hl, mem_compl.1 hl', ⟨e, one hl e⟩, e', one hl' e'⟩
  · have h1 : #G.Cᶜ = 2 * G.f + 1 := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := G.Cᶜ) (n := G.f) (by omega)
    refine ⟨A, G.Cᶜ \ A, disjoint_sdiff, hA, sdiff_subset, by omega, ?_⟩
    rw [card_sdiff_of_subset hA]; omega
theorem two_scale (v : Vec 5 Fq) : scale (Pi.single 0 2) v = (2 : Fq) • v := by
  have : (Pi.single 0 2 : Fin 256 → ℤ) = Pi.single 0 1 + Pi.single 0 1 := by rw [← Pi.single_add]; rfl
  rw [this, add_scale, one_scale, two_smul]
theorem mem_ball {c : Fin 256 → ℤ} (h1 : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) (h2 : ∀ i, c i ≠ 0 ↔ i.val < 49) : c ∈ Ball := by
  rw [Ball, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => by simpa using h1 i, ?_⟩
  rw [filter_congr fun i _ => h2 i, Fin.card_filter_val_lt]; rfl
attribute [local irreducible] Ball in
theorem leaks : Leaks := by
  refine ⟨fun G h S S' y k c c' => ?_, fun i => if i.val < 49 then 1 else 0, ?_,
    fun i => if i.val = 0 then -1 else if i.val < 49 then 1 else 0, ?_, ?_⟩
  · intro z
    have e (S : Fin G.D ↪ Party G) (c) : atZero S (z c) = modq y.x.1 + scale c (modq k.x.1) := by
      rw [atZero_add, atZero_scale, atZero_vec S h, atZero_vec S h]
    have e1 : atZero S (z c) - atZero S' (z c') = scale (c - c') (modq k.x.1) := by rw [e, e, sub_scale]; abel
    refine ⟨e1, fun hc => ?_, by rw [e]; abel⟩
    rw [e1, hc, two_scale, smul_smul, inv_mul_cancel₀ (by decide), one_smul]
  · apply mem_ball <;> intro i <;> split_ifs <;> omega
  · apply mem_ball <;> intro i <;> split_ifs <;> omega
  · funext i
    by_cases hi : i = 0
    · subst hi; rfl
    · simp [hi]
end RangeKeys.Witness

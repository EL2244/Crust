import Pingo.Ramp.Statement.Table
import Pingo.Game.Ramp.Proper
/-! Rests in integers, and the weights that they put on pieces and noises. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Finset Common JointTest Coin Game.Ramp
variable {N m : ℕ} {M : Type} [AddCommMonoid M]

theorem card_meet {S A : Finset (Fin N)} {i : Fin N} (hS : i ∈ S) (hA : i ∈ A) {a : ℕ} (h : a < m) :
    #{X ∈ powersetCard m S | i ∈ X ∧ #(X ∩ A) - 1 = a} = (#(S ∩ A) - 1).choose a * (#(S \ A)).choose (m - 1 - a) := by
  rw [← card_erase_of_mem (mem_inter.2 ⟨hS, hA⟩), ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun X => ((X ∩ A).erase i, X \ A)) (fun p => insert i (p.1 ∪ p.2)) (fun X hX => ?_) (fun p hp => ?_)
    (fun X hX => ?_) fun p hp => ?_
  · simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hX
    obtain ⟨⟨sub, card⟩, mem, meet⟩ := hX
    have := card_inter_add_card_sdiff X A
    have pos := card_pos.2 ⟨i, mem_inter.2 ⟨mem, hA⟩⟩
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨erase_subset_erase _ (inter_subset_inter_right sub), by rw [card_erase_of_mem (mem_inter.2 ⟨mem, hA⟩), meet]⟩,
      sdiff_subset_sdiff sub Subset.rfl, by omega⟩
  all_goals simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, coe_filter, Set.mem_setOf_eq] at *
  · obtain ⟨⟨s1, c1⟩, s2, c2⟩ := hp
    have n1 : i ∉ p.1 := fun e => by simpa using s1 e
    have n2 : i ∉ p.2 := fun e => (mem_sdiff.1 (s2 e)).2 hA
    have dis : Disjoint p.1 p.2 := disjoint_left.2 fun x a b => (mem_sdiff.1 (s2 b)).2 (mem_inter.1 (mem_of_mem_erase (s1 a))).2
    have meet : insert i (p.1 ∪ p.2) ∩ A = insert i p.1 := by
      ext x; have := @s1 x; have := @s2 x; simp only [mem_inter, mem_insert, mem_union, mem_erase, mem_sdiff] at *; grind
    refine ⟨⟨insert_subset hS (union_subset (s1.trans ((erase_subset ..).trans inter_subset_left)) (s2.trans sdiff_subset)), ?_⟩,
      mem_insert_self .., by rw [meet, card_insert_of_notMem n1, c1]; rfl⟩
    rw [card_insert_of_notMem (by simp [n1, n2]), card_union_of_disjoint dis]; omega
  · ext x; simp only [mem_inter, mem_insert, mem_union, mem_erase, mem_sdiff]; grind
  · obtain ⟨⟨s1, -⟩, s2, -⟩ := hp
    refine Prod.ext ?_ ?_ <;> ext x <;> have := @s1 x <;> have := @s2 x <;>
      simp only [mem_inter, mem_insert, mem_union, mem_erase, mem_sdiff] at * <;> grind
theorem sum_meet {S A : Finset (Fin N)} {i : Fin N} (hS : i ∈ S) (hA : i ∈ A) (f : ℕ → M) :
    ∑ X ∈ powersetCard m S with i ∈ X, f (#(X ∩ A) - 1) =
      ∑ a ∈ range m, ((#(S ∩ A) - 1).choose a * (#(S \ A)).choose (m - 1 - a)) • f a := by
  rw [← sum_fiberwise_of_maps_to (t := range m) (g := fun X => #(X ∩ A) - 1) fun X hX => ?_]
  · refine sum_congr rfl fun a ha => ?_
    rw [← card_meet hS hA (mem_range.1 ha), ← sum_const, filter_filter]
    exact sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2.2]
  · obtain ⟨h, mem⟩ := mem_filter.1 hX
    have := card_le_card (inter_subset_left (s₁ := X) (s₂ := A))
    have := card_pos.2 ⟨i, mem⟩
    rw [(mem_powersetCard.1 h).2] at *
    exact mem_range.2 (by omega)
theorem sum_sets (S : Finset (Fin N)) (P : Finset (Fin N) → Prop) [DecidablePred P] (Q : Sets N m → Prop) [DecidablePred Q]
    (h : ∀ X, Q X ↔ X.1 ⊆ S ∧ P X.1) (f : Finset (Fin N) → M) : ∑ X with Q X, f X.1 = ∑ X ∈ powersetCard m S with P X, f X :=
  sum_bij (fun X _ => X.1) (fun X hX => by
      have := (h X).1 (mem_filter.1 hX).2; exact mem_filter.2 ⟨mem_powersetCard.2 ⟨this.1, X.2⟩, this.2⟩)
    (fun _ _ _ _ e => Subtype.ext e) (fun X hX => by
      obtain ⟨a, b⟩ := mem_filter.1 hX
      exact ⟨⟨X, (mem_powersetCard.1 a).2⟩, mem_filter.2 ⟨mem_univ _, (h _).2 ⟨(mem_powersetCard.1 a).1, b⟩⟩, rfl⟩) fun _ _ => rfl

/-- One coefficient, as an additive map. -/
def at' (p : Fin 11) (k : Fin 256) : Pair →+ ℤ where
  toFun x := Pieces.coeff x p k
  map_zero' := coeff_zero p k
  map_add' x y := by unfold Pieces.coeff; split_ifs <;> rfl

variable {ρ : Row} {K : Pingo.Ramp} {i : Fin ρ.N} {A : Finset (Fin ρ.N)}
theorem sizes (row : ρ ∈ rows) : 0 < ρ.active ∧ ρ.active ≤ ρ.N ∧ ρ.active ≤ 17 := by
  have size := Coin.Proof.rowSizes.2 ρ row
  have := size.active; have := size.corrupt; omega
theorem card_lack (row : ρ ∈ rows) {V : Finset (Fin ρ.N)} (h : #V = ρ.active - 1) : #Vᶜ = holders ρ := by
  have := sizes row; rw [card_compl, h, Fintype.card_fin, holders]; omega
theorem dvd_scale (row : ρ ∈ rows) (hA : #A = ρ.active) {V : Finset (Fin ρ.N)} (h : #V = ρ.active - 1) : #(A \ V) ∣ scale ρ :=
  dvd_lcm (f := id) (mem_Icc.2 ⟨Nat.pos_of_ne_zero (left_pos hA (sizes row).1 ⟨V, h⟩), le_min
    ((card_le_card fun x hx => mem_compl.2 (mem_sdiff.1 hx).2).trans_eq (card_lack row h)) ((card_le_card sdiff_subset).trans_eq hA)⟩)
theorem scale_dvd (row : ρ ∈ rows) : scale ρ ∣ Nat.factorial 17 := Finset.lcm_dvd fun k hk =>
  Nat.dvd_factorial (mem_Icc.1 hk).1 (((mem_Icc.1 hk).2.trans (min_le_right ..)).trans (sizes row).2.2)
theorem scale_pos (row : ρ ∈ rows) : 0 < scale ρ := Nat.pos_of_dvd_of_pos (scale_dvd row) (Nat.factorial_pos _)
theorem cut_eq (row : ρ ∈ rows) (hi : i ∈ A) (d : K.Draw ρ) :
    ∑ G with i ∈ G.1, K.beta.getD (#(G.1 ∩ A) - 1) 0 • d.est G = d.acc i A := by
  have one (V : Sets ρ.N (ρ.active - 1)) : ∑ G : Sets ρ.N K.s with (i ∈ G.1 ∧ Disjoint V.1 G.1), K.beta.getD (#(G.1 ∩ A) - 1) 0 =
      if i ∉ V.1 then K.weight ρ #(A \ V.1) else 0 := by
    split_ifs with h
    · exact sum_eq_zero fun G hG => (disjoint_left.1 (mem_filter.1 hG).2.2 h (mem_filter.1 hG).2.1).elim
    · have e : V.1ᶜ ∩ A = A \ V.1 := by ext; simp [and_comm]
      have := card_inter_add_card_sdiff V.1ᶜ A
      rw [sum_sets V.1ᶜ (i ∈ ·) _ (fun X => by rw [subset_compl_iff_disjoint_left, and_comm]) fun X => K.beta.getD (#(X ∩ A) - 1) 0,
        sum_meet (mem_compl.2 h) hi (K.beta.getD · 0), weight, e, show #(V.1ᶜ \ A) = holders ρ - #(A \ V.1) by
          rw [← card_lack row V.2, ← e]; omega]
      exact sum_congr rfl fun a _ => by rw [smul_eq_mul]; ring
  have e (G : Sets ρ.N K.s) : d.est G = ∑ V with Disjoint V.1 G.1, d.piece V + d.noise G := (add_sub_cancel ..).symm
  simp only [e, smul_add, sum_add_distrib, Draw.acc, smul_sum]
  refine congrArg (· + _) ?_
  rw [sum_comm' (t' := univ) (s' := fun V => univ.filter fun G : Sets ρ.N K.s => i ∈ G.1 ∧ Disjoint V.1 G.1) (by simp), sum_filter]
  exact sum_congr rfl fun V _ => by rw [← sum_smul, one, ite_smul, zero_smul]

theorem rests : Rests := by
  intro ρ K shape d i A row s0 hA hi x β
  have L0 : (0 : ℝ) < scale ρ := Nat.cast_pos.2 (scale_pos row)
  obtain ⟨a0, aN, a17⟩ := sizes row
  refine ⟨funext fun c => ?_, fun p k => ?_, ?_, ?_⟩
  · have unit (n : ℕ) (h : n ∣ scale ρ) : (1024 * n : Fq) * (1024 * n : Fq)⁻¹ = 1 := by
      have := ZMod.coe_mul_inv_eq_one (n := q) (1024 * n)
        (Nat.Coprime.coprime_dvd_left (mul_dvd_mul_left 1024 (h.trans (scale_dvd row))) (by decide +kernel))
      rwa [Nat.cast_mul, Nat.cast_ofNat] at this
    simp only [x, Draw.part, Draw.share, Pi.smul_apply, modq, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Int.cast_sum, smul_eq_mul,
      mul_sum]
    refine sum_congr rfl fun V _ => ?_
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    obtain ⟨n, hn⟩ := dvd_scale row hA V.2
    have u1 := unit _ (dvd_scale row hA V.2); have u2 := unit _ dvd_rfl
    rw [hn, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_pos hA a0 V))]
    rw [hn, Nat.cast_mul] at u2; rw [Nat.cast_mul]
    linear_combination (1024 * (#(A \ V.1) * n) : Fq)⁻¹ * n * (d.piece V).1 c * u1 - (d.piece V).1 c * (1024 * #(A \ V.1) : Fq)⁻¹ * u2
  · have e1 : x.rest p k = (∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) -
        ((scale ρ * Pieces.coeff (d.acc i A) p k + 2 ^ 19) / 2 ^ 20 : ℤ) / scale ρ) / 1024 := by rw [← cut_eq row hi]; rfl
    have e2 : (Pieces.coeff (d.share i A) p k : ℝ) = scale ρ * ∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) := by
      rw [show Pieces.coeff (d.share i A) p k = _ from map_sum (at' p k) _ _, Int.cast_sum, mul_sum]
      refine sum_congr rfl fun V _ => ?_
      rw [map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_div (dvd_scale row hA V.2)
        (Nat.cast_ne_zero.2 (left_pos hA a0 V)), div_mul_eq_mul_div, mul_div_assoc]; rfl
    have e3 : (Pieces.coeff (d.acc i A) p k : ℝ) = ∑ V with i ∉ V.1, (K.weight ρ #(A \ V.1) : ℝ) * Pieces.coeff (d.piece V) p k +
        ∑ G with i ∈ G.1, (β G : ℝ) * Pieces.coeff (d.noise G) p k := by
      rw [show Pieces.coeff (d.acc i A) p k = _ from map_add (at' p k) _ _, map_sum, map_sum]
      simp only [map_nsmul]
      simp only [nsmul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; rfl
    refine ⟨by rw [e1, Draw.rest, Int.cast_sub, e2]; field_simp, ?_⟩
    have e4 : ∑ V with i ∉ V.1, (K.kept ρ #(A \ V.1) : ℝ) * Pieces.coeff (d.piece V) p k -
        ∑ G with i ∈ G.1, (β G / 2 ^ 20 : ℝ) * Pieces.coeff (d.noise G) p k =
        ∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) - Pieces.coeff (d.acc i A) p k / 2 ^ 20 := by
      rw [e3, add_div, sum_div, sum_div, ← sub_sub, ← sum_sub_distrib]
      refine congrArg₂ _ (sum_congr rfl fun V _ => ?_) (sum_congr rfl fun G _ => by ring)
      rw [kept]; push_cast; ring
    rw [e4, e1]
    generalize Pieces.coeff (d.acc i A) p k = c
    have l : 2 ^ 20 * ((scale ρ * c + 2 ^ 19) / 2 ^ 20) ≤ scale ρ * c + 2 ^ 19 ∧
        scale ρ * c + 2 ^ 19 ≤ 2 ^ 20 * ((scale ρ * c + 2 ^ 19) / 2 ^ 20) + 2 ^ 20 := by omega
    generalize (scale ρ * c + 2 ^ 19) / 2 ^ 20 = n at l
    have l1 := (Int.cast_le (R := ℝ)).2 l.1; have l2 := (Int.cast_le (R := ℝ)).2 l.2
    push_cast at l1 l2
    rw [show ∀ s : ℝ, 1024 * ((s - n / scale ρ) / 1024) - (s - c / 2 ^ 20) = (scale ρ * c / 2 ^ 20 - n) / scale ρ from fun s => by
      field_simp; ring, abs_div, abs_of_pos L0, div_le_div_iff₀ L0 (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [← le_div_iff₀ two_pos, abs_le]; constructor <;> linarith) L0.le
  · rw [sum_sets univ (i ∉ ·) _ (fun X => by simp) fun X => K.kept ρ #(A \ X) ^ 2,
      sum_nbij' (t := {X ∈ powersetCard (holders ρ) univ | i ∈ X}) (g := fun X => K.kept ρ (#(X ∩ A) - 1 + 1) ^ 2) compl compl
        (fun X hX => ?_) (fun X hX => ?_) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) fun X hX => ?_,
      sum_meet (mem_univ i) hi fun a => K.kept ρ (a + 1) ^ 2, onPieces, univ_inter, hA, ← compl_eq_univ_sdiff, card_compl, hA,
      Fintype.card_fin, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    · exact sum_congr rfl fun a _ => by
        rw [nsmul_eq_mul, Nat.cast_mul, add_comm 1 a, Nat.add_sub_cancel, Nat.sub_add_eq, Nat.sub_right_comm]; rfl
    all_goals simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hX ⊢
    · exact ⟨card_lack row hX.1, hX.2⟩
    · exact ⟨by rw [card_compl, hX.1, Fintype.card_fin, holders]; omega, not_not.2 hX.2⟩
    · rw [show Xᶜ ∩ A = A \ X by ext; simp [and_comm], Nat.sub_add_cancel (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, hX.2⟩⟩)]
  · rw [sum_sets univ (i ∈ ·) _ (fun X => by simp) fun X => (K.beta.getD (#(X ∩ A) - 1) 0 / 2 ^ 20 : ℚ) ^ 2,
      sum_meet (mem_univ i) hi fun a => (K.beta.getD a 0 / 2 ^ 20 : ℚ) ^ 2, onNoises, univ_inter, hA, ← compl_eq_univ_sdiff, card_compl,
      hA, Fintype.card_fin]
    exact sum_congr rfl fun a _ => by rw [nsmul_eq_mul, Nat.cast_mul]; rfl
end Pingo.Ramp.Proof

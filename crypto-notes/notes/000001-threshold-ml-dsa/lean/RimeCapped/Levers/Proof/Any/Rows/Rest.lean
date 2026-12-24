import RimeCapped.Levers.Proof.Any.Rows.Plan
/-! # The variance of a rest at the nine rows, and the widths -/
namespace RimeCapped.Levers.Any.Rows
open Finset Real
open RimeCapped.Any.Rows (count classes sum_split card_parts cast_classes restOf)

variable {G : Sharing}
theorem sum_groups {i : Party G} {S D : Finset (Party G)} (hS : i ∈ S) (hD : i ∈ D) (F : ℕ → ℕ → ℝ) (p : Group G → Prop) [DecidablePred p]
    (hp : ∀ X, p X ↔ i ∈ X.1 ∧ X.1 ⊆ D) : ∑ X : Group G with p X, F #X.1 #(X.1 ∩ S) = count G.sizes F (#(D ∩ S) - 1) #(D \ S) := by
  let g (X : Finset (Party G)) : ℝ := if i ∈ X ∧ X ⊆ D then F #X #(X ∩ S) else 0
  have dis : Disjoint ((D ∩ S).erase i) (D \ S) := disjoint_left.2 fun y a b => (mem_sdiff.1 b).2 (mem_inter.1 (mem_of_mem_erase a)).2
  have out : i ∉ (D ∩ S).erase i ∪ D \ S := by simp [hS]
  have eD : D = insert i ((D ∩ S).erase i ∪ D \ S) := by
    ext y; by_cases e : y = i <;> by_cases s : y ∈ S <;> simp [e, s, hD]
  calc _ = ∑ X : Group G, g X.1 := by rw [sum_filter]; exact sum_congr rfl fun X _ => if_congr (hp X) rfl rfl
    _ = ∑ X with #X ∈ G.sizes, g X := (sum_subtype _ (by simp) g).symm
    _ = ∑ X ∈ D.powerset, if #X ∈ G.sizes then g X else 0 := by
      rw [sum_filter]
      exact (sum_subset (subset_univ _) fun X _ hX => by simp [g, mem_powerset.not.1 hX]).symm
    _ = ∑ Y ∈ ((D ∩ S).erase i ∪ D \ S).powerset, if #(insert i Y) ∈ G.sizes then g (insert i Y) else 0 := by
      conv_lhs => rw [eD]
      rw [sum_powerset_insert out, sum_eq_zero fun Y hY => ?_, zero_add]
      have : i ∉ Y := fun m => out (mem_powerset.1 hY m)
      simp [g, this]
    _ = _ := by
      rw [count, ← card_erase_of_mem (mem_inter.2 ⟨hD, hS⟩), ← sum_split dis fun a b => if a + b + 1 ∈ G.sizes then F (a + b + 1) (a + 1) else 0]
      refine sum_congr rfl fun Y hY => ?_
      have hY := mem_powerset.1 hY
      have m : i ∉ Y := fun m => out (hY m)
      have e : insert i Y ∩ S = insert i (Y ∩ (D ∩ S).erase i) := by
        ext y; have := @hY y
        simp only [mem_inter, mem_insert, mem_erase, mem_union, mem_sdiff] at this ⊢
        by_cases c : y = i
        · simp [c, hS]
        · tauto
      have sub : insert i Y ⊆ D := by rw [eD]; exact insert_subset_insert _ hY
      simp only [g, mem_insert_self, sub, and_self, if_true, e]
      rw [card_insert_of_notMem m, card_insert_of_notMem fun x => m (mem_inter.1 x).1, ← card_parts dis hY]

/-- All rests have one variance. -/
theorem restVar_eq {i : Party G} {S : Signers G} (hS : i ∈ S.1) :
    restVar i S = classes G.ρ.T G.N G.γ G.sizes G.weight G.v := by
  classical
  have cS : #S.1ᶜ = G.N - G.ρ.T := by rw [card_compl, Fintype.card_fin, S.2]
  have dis : Disjoint (S.1.erase i) S.1ᶜ := disjoint_left.2 fun y a b => mem_compl.1 b (mem_of_mem_erase a)
  unfold restVar classes
  congr 1
  · congr 1
    let Φ (U : Finset (Party G)) : ℝ := ((if i ∉ U then (1 / #(S.1 \ U) : ℝ) else 0) -
      ∑ X : Group G with i ∈ X.1 ∧ Disjoint U X.1, G.weight #X.1 #(X.1 ∩ S.1)) ^ 2
    calc _ = ∑ U with #U = G.ρ.T - 1, Φ U := (sum_subtype _ (by simp) Φ).symm
      _ = ∑ U ∈ (S.1.erase i ∪ S.1ᶜ).powerset, if #U = G.ρ.T - 1 then Φ U else 0 := by
        rw [sum_filter]
        refine (sum_subset (subset_univ _) fun U _ hU => ?_).symm
        have m : i ∈ U := by
          by_contra m
          exact hU (mem_powerset.2 fun y hy => by by_cases s : y ∈ S.1 <;> simp [s, ne_of_mem_of_not_mem hy m])
        have z : Φ U = 0 := by
          simp only [Φ, m, not_true, if_false]
          rw [filter_false_of_mem fun X _ h => disjoint_left.1 h.2 m h.1]; simp
        rw [z, ite_self]
      _ = _ := by
        have k := sum_split dis fun a b => if a + b = G.ρ.T - 1 then
          (1 / ((G.ρ.T - a : ℕ) : ℝ) - count G.sizes G.weight (G.ρ.T - a - 1) (G.N - G.ρ.T - b)) ^ 2 else 0
        rw [card_erase_of_mem hS, S.2, cS] at k
        rw [← k]
        refine sum_congr rfl fun U hU => ?_
        have hU := mem_powerset.1 hU
        have m : i ∉ U := fun m => by simpa [hS] using hU m
        have e1 : #(S.1 \ U) = #S.1 - #(U ∩ S.1.erase i) := by
          rw [← card_sdiff_add_card_inter S.1 U, inter_erase, erase_eq_of_notMem fun x => m (mem_inter.1 x).1, inter_comm U, Nat.add_sub_cancel]
        have e2 : #(Uᶜ \ S.1) = #S.1ᶜ - #(U ∩ S.1ᶜ) := by
          rw [← card_sdiff_add_card_inter S.1ᶜ U, inter_comm U, Nat.add_sub_cancel]
          congr 1; ext y; simp [and_comm]
        have e3 : Uᶜ ∩ S.1 = S.1 \ U := by ext y; simp [and_comm]
        simp only [Φ, m, not_false_iff, if_true]
        rw [sum_groups hS (mem_compl.2 m) G.weight _ fun X => and_congr_right fun _ => by
          rw [disjoint_comm, ← subset_compl_iff_disjoint_right], e3, e1, e2, S.2, cS, ← card_parts dis hU]
  · rw [sum_groups hS (mem_univ i) (fun k k' => G.weight k k' ^ 2 * G.v k) _ fun X => by simp, univ_inter, S.2, ← compl_eq_univ_sdiff, cS]

theorem rest_ok : ∀ r ∈ rows, r.shape.gam ≠ 0 ∧ restOf r.T r.shape = r.shape.m0 := by decide +kernel
theorem rests : Rests := fun r hr t C i S hi => by
  rw [restVar_eq hi, ← (rest_ok r hr).2, restOf, if_neg (rest_ok r hr).1, cast_classes]
  push_cast [apply_ite ((↑) : ℚ → ℝ)]
  rfl

/-- R is the variance rounded up, and w lies under the width that g budgets leave. -/
def WidthOk (r : Ints) (X R : ℕ) (pool w : ℚ) : Prop := let x : ℚ := 2 ^ 20 * (r.shape.m0 * (X / 2 ^ 20))
  R ≠ 0 ∧ 0 ≤ r.shape.m0 ∧ (R - 1 : ℕ) < x ∧ x ≤ R ∧
    w ^ 2 ≤ (1 / (X / 2 ^ 20) + (r.shape.N - r.T + 1 : ℕ) * pool)⁻¹ - 1 / 2 ^ 18
instance (r : Ints) (X R : ℕ) (pool w : ℚ) : Decidable (WidthOk r X R pool w) := by unfold WidthOk; infer_instance
theorem width_ok : ∀ r ∈ rows, WidthOk r r.X1 r.R1 ((1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48) r.hat.1 ∧
    WidthOk r r.X2 r.R2 ((1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40) r.hat.2 := by decide +kernel
theorem WidthOk.sound {r : Ints} {X R : ℕ} {pool w : ℚ} (h : WidthOk r X R pool w) :
    ⌈(2 ^ 20 * √(r.shape.m0 * (X / 2 ^ 20)) ^ 2 : ℝ)⌉₊ = R ∧ (w : ℝ) ≤ √(kept √(X / 2 ^ 20) ((r.shape.N - r.T + 1 : ℕ) * pool) - 1 / 2 ^ 18) := by
  obtain ⟨h0, h1, h3, h4, h5⟩ := h
  have h1' : (0 : ℝ) ≤ r.shape.m0 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ X / 2 ^ 20 := by positivity
  refine ⟨?_, le_sqrt_of_sq_le ?_⟩
  · rw [sq_sqrt (mul_nonneg h1' h2'), Nat.ceil_eq_iff h0]
    have a := (Rat.cast_lt (K := ℝ)).2 h3; have b := (Rat.cast_le (K := ℝ)).2 h4
    simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at a b
    exact ⟨a, b⟩
  · have k := (Rat.cast_le (K := ℝ)).2 h5
    rw [kept, sq_sqrt h2']
    simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_inv, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_ofNat] using k
theorem widths : Widths := fun r hr t C => by
  obtain ⟨a, b⟩ := width_ok r hr
  have a' := a.sound.2; have b' := b.sound.2
  simp only [Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] at a' b'
  exact ⟨⟨a.sound.1, b.sound.1⟩, a', b'⟩

theorem parties_le : ∀ r ∈ rows, r.shape.N ≤ 10 := by decide +kernel
theorem card_small {r : Ints} (hr : r ∈ rows) (t : Programs r) (C) :
    Fintype.card (PieceSet (r.sharing t C)) + Fintype.card (Group (r.sharing t C)) ≤ 2 ^ 12 := by
  have k : Fintype.card (Finset (Fin r.shape.N)) ≤ 2 ^ 10 := by
    rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (parties_le r hr)
  exact (add_le_add ((Fintype.card_subtype_le _).trans k) ((Fintype.card_subtype_le _).trans k)).trans (by norm_num)
end RimeCapped.Levers.Any.Rows

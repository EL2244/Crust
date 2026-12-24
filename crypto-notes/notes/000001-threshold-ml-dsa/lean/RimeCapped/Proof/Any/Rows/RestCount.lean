import RimeCapped.Statement.Any.Bound
/-! # The variance of a rest, counted by classes of sets -/
namespace RimeCapped.Any.Rows
open Finset

/-- A sum over the subsets of two disjoint sets that reads only the sizes of both parts. -/
theorem sum_split {α : Type} [DecidableEq α] {P Q : Finset α} (h : Disjoint P Q) (f : ℕ → ℕ → ℝ) :
    ∑ X ∈ (P ∪ Q).powerset, f #(X ∩ P) #(X ∩ Q) =
      ∑ a ∈ range (#P + 1), ∑ b ∈ range (#Q + 1), (#P).choose a * (#Q).choose b * f a b := by
  have e : ∑ X ∈ (P ∪ Q).powerset, f #(X ∩ P) #(X ∩ Q) = ∑ x ∈ P.powerset ×ˢ Q.powerset, f #x.1 #x.2 := by
    refine sum_nbij' (fun X => (X ∩ P, X ∩ Q)) (fun x => x.1 ∪ x.2) (fun X _ => ?_) (fun x hx => ?_) (fun X hX => ?_) (fun x hx => ?_)
      fun _ _ => rfl
    · simp
    · simp only [mem_product, mem_powerset] at hx ⊢; exact union_subset_union hx.1 hx.2
    · rw [← inter_union_distrib_left]; exact inter_eq_left.2 (mem_powerset.1 hX)
    · simp only [mem_product, mem_powerset] at hx
      have d := disjoint_left.1 h
      refine Prod.ext ?_ ?_ <;> ext y <;> simp only [mem_inter, mem_union] <;> have := @hx.1 y <;> have := @hx.2 y <;> have := @d y <;> tauto
  rw [e, sum_product, sum_powerset_apply_card fun a => ∑ B ∈ Q.powerset, f a #B]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_powerset_apply_card (f a), nsmul_eq_mul, mul_sum]
  exact sum_congr rfl fun b _ => by rw [nsmul_eq_mul, mul_assoc]
theorem card_parts {α : Type} [DecidableEq α] {P Q Y : Finset α} (h : Disjoint P Q) (hY : Y ⊆ P ∪ Q) : #Y = #(Y ∩ P) + #(Y ∩ Q) := by
  rw [← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left, inter_eq_left.2 hY]

variable {K : Type} [Field K]
/-- The sum of F over the groups that hold one party, some of p other signers and some of q other parties. -/
def count (sizes : Finset ℕ) (F : ℕ → ℕ → K) (p q : ℕ) : K := ∑ a ∈ range (p + 1), ∑ b ∈ range (q + 1),
  p.choose a * q.choose b * if a + b + 1 ∈ sizes then F (a + b + 1) (a + 1) else 0
/-- The variance of a rest. A piece is missed by a signers and b other parties. -/
def classes (T N : ℕ) (γ : K) (sizes : Finset ℕ) (w : ℕ → ℕ → K) (v : ℕ → K) : K :=
  γ * (∑ a ∈ range (T - 1 + 1), ∑ b ∈ range (N - T + 1), (T - 1).choose a * (N - T).choose b *
    (if a + b = T - 1 then (1 / ((T - a : ℕ) : K) - count sizes w (T - a - 1) (N - T - b)) ^ 2 else 0 : K)) +
  count sizes (fun k k' => w k k' ^ 2 * v k) (T - 1) (N - T)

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
end RimeCapped.Any.Rows

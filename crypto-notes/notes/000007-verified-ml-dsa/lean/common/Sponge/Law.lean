import Sponge.Mid
/-! The law of the permutation. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under)

section
variable {α : Type}
def HoldsOn (L : List (α × α)) (π : α → α) : Prop := (∀ x y, π x = π y → x = y) ∧ ∀ e ∈ L, π e.1 = e.2
noncomputable def swapOf (a b z : α) : α := if z = a then b else if z = b then a else z
theorem swapOf_twice (a b z : α) : swapOf a b (swapOf a b z) = z := by
  unfold swapOf
  by_cases h1 : z = a
  · subst h1; by_cases h : b = z <;> simp [h]
  · by_cases h2 : z = b
    · subst h2; simp [h1]
    · simp [h1, h2]
variable [FinSum.FinT α] [Nonempty α]
theorem holds_step {L : List (α × α)} {x y : α} (hx : x ∉ L.map (·.1)) (hy : y ∉ L.map (·.2)) :
    FinSum.cnt (HoldsOn L) ≤ FinSum.cnt (HoldsOn ((x, y) :: L)) * FinSum.card α := by
  have a : FinSum.cnt (HoldsOn L) ≤ FinSum.cnt (fun z : α × (α → α) => HoldsOn ((x, y) :: L) z.2) := by
    refine FinSum.cnt_le_of_inj (fun π => (π x, fun z => swapOf y (π x) (π z))) (fun π h => ⟨fun u v e => h.1 _ _ ?_, ?_⟩) fun π σ _ _ e => ?_
    · have := congrArg (swapOf y (π x)) e
      rwa [swapOf_twice, swapOf_twice] at this
    · refine List.forall_mem_cons.2 ⟨?_, fun e he => ?_⟩
      · show swapOf y (π x) (π x) = y
        unfold swapOf; split
        · assumption
        · simp
      · show swapOf y (π x) (π e.1) = e.2
        have n1 : e.2 ≠ y := fun k => hy (List.mem_map.2 ⟨e, he, k⟩)
        have n2 : e.2 ≠ π x := fun k => hx (List.mem_map.2 ⟨e, he, h.1 _ _ ((h.2 e he).trans k)⟩)
        rw [h.2 e he, swapOf, if_neg n1, if_neg n2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      funext z
      have := congrArg (swapOf y (π x)) (congrFun e2 z)
      rwa [← e1, swapOf_twice, swapOf_twice] at this
  rw [FinSum.cnt_prod] at a
  exact Nat.le_trans a (FinSum.nsum_le fun _ => Nat.le_refl _)
theorem holds_many (P : List (α × α)) (h : (P.map (·.1)).Nodup) (h' : (P.map (·.2)).Nodup) :
    FinSum.cnt (HoldsOn ([] : List (α × α))) ≤ FinSum.cnt (HoldsOn P) * FinSum.card α ^ P.length := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [List.map_cons, List.nodup_cons] at h h'
    refine Nat.le_trans (ih h.2 h'.2) ?_
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (_ ^ _), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (holds_step h.1 h'.1)
theorem holds_pos : 0 < FinSum.cnt (HoldsOn ([] : List (α × α))) :=
  FinSum.le_cnt_of_list (l := [id]) (by simp) (List.forall_mem_cons.2 ⟨⟨fun _ _ e => e, nofun⟩, nofun⟩)
omit [Nonempty α] [FinSum.FinT α] in
theorem lsum_ind (u : List α) (p : α → Bool) : lsum u (fun x => ind (p x)) = (u.countP p : Nat) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [lsum_cons, ih, List.countP_cons, Rat.natCast_add, Rat.add_comm]
    cases p x <;> rfl
variable (α) in
noncomputable def law : Dist (α → α) := .unif ((FinSum.univ (α → α)).filter fun π => decide (HoldsOn [] π))
theorem law_ge {L : List (α × α)} (h : (L.map (·.1)).Nodup) (h' : (L.map (·.2)).Nodup) :
    1 ≤ (law α).Pr (fun π => decide (HoldsOn L π)) * ((FinSum.card α ^ L.length : Nat) : Rat) := by
  have a := holds_many L h h'
  have b := holds_pos (α := α)
  have c : ((FinSum.univ (α → α)).filter fun π => decide (HoldsOn [] π)).countP (fun π => decide (HoldsOn L π)) = FinSum.cnt (HoldsOn L) := by
    rw [List.countP_filter]
    refine List.countP_congr fun π _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun k => k.1, fun k => ⟨k, k.1, nofun⟩⟩
  rw [law, Pr, E_unif, lsum_ind, c, ← FinSum.cnt_eq_length, Rat.mul_assoc, ← Rat.natCast_mul]
  generalize FinSum.cnt (HoldsOn ([] : List (α × α))) = n at a b
  generalize FinSum.cnt (HoldsOn L) * FinSum.card α ^ L.length = m at a
  have n0 : (n : Rat) ≠ 0 := fun e => by have := Rat.natCast_eq_zero_iff.1 e; omega
  rw [← Rat.inv_mul_cancel _ n0]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
theorem law_mass : (law α).mass = 1 := by
  have := holds_pos (α := α)
  rw [FinSum.cnt_eq_length] at this
  exact mass_unif (List.ne_nil_of_length_pos this)
end

theorem perms_eq : perms = law St :=
  congrArg Dist.unif (List.filter_congr fun _ _ => decide_eq_decide.2 ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩)
theorem card_St : FinSum.card St = 256 ^ 200 := by rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
theorem answer_back {π : St → St} (h : ∀ x y, π x = π y → x = y) (x : St) : answer π (false, π x) = x :=
  h _ _ (epsilon_spec (p := fun z => π z = π x) ⟨x, rfl⟩)
theorem perms_mass : perms.mass = 1 := perms_eq ▸ law_mass
/-- Pairs with distinct inputs and outputs hold together with a chance of at least one in the number of states, for each pair. -/
theorem perms_ge {L : List (St × St)} (h : (L.map (·.1)).Nodup) (h' : (L.map (·.2)).Nodup) :
    1 ≤ perms.Pr (fun π => decide (Holds L π)) * 256 ^ (200 * L.length) := by
  have := law_ge h h'
  rw [card_St, ← Nat.pow_mul, Rat.natCast_pow] at this
  rw [perms_eq]
  exact this
end MlDsa.Sponge

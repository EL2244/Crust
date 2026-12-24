import Sponge.Mid
/-! The law of the permutation. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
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
variable [MM.FinT α] [Nonempty α]
theorem holds_step {L : List (α × α)} {x y : α} (hx : x ∉ L.map (·.1)) (hy : y ∉ L.map (·.2)) :
    MM.cnt (HoldsOn L) ≤ MM.cnt (HoldsOn ((x, y) :: L)) * MM.card α := by
  have a : MM.cnt (HoldsOn L) ≤ MM.cnt (fun z : α × (α → α) => HoldsOn ((x, y) :: L) z.2) := by
    refine MM.cnt_le_of_inj (fun π => (π x, fun z => swapOf y (π x) (π z))) (fun π h => ⟨fun u v e => h.1 _ _ ?_, ?_⟩) fun π σ _ _ e => ?_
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
  rw [MM.cnt_prod] at a
  exact Nat.le_trans a (MM.nsum_le fun _ => Nat.le_refl _)
theorem holds_many (P T : List (α × α)) (h : ((P ++ T).map (·.1)).Nodup) (h' : ((P ++ T).map (·.2)).Nodup) :
    MM.cnt (HoldsOn T) ≤ MM.cnt (HoldsOn (P ++ T)) * MM.card α ^ P.length := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at h h'
    refine Nat.le_trans (ih h.2 h'.2) ?_
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (_ ^ _), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (holds_step h.1 h'.1)
theorem holds_pos {T : List (α × α)} (h : (T.map (·.1)).Nodup) (h' : (T.map (·.2)).Nodup) : 0 < MM.cnt (HoldsOn T) := by
  have a := holds_many T [] (by rwa [List.append_nil]) (by rwa [List.append_nil])
  have b : 1 ≤ MM.cnt (HoldsOn ([] : List (α × α))) :=
    MM.le_cnt_of_list (l := [id]) (by simp) (List.forall_mem_cons.2 ⟨⟨fun _ _ e => e, nofun⟩, nofun⟩)
  rw [List.append_nil] at a
  exact Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at a; omega
omit [Nonempty α] [MM.FinT α] in
theorem lsum_ind (u : List α) (p : α → Bool) : lsum u (fun x => ind (p x)) = (u.countP p : Nat) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [lsum_cons, ih, List.countP_cons, Rat.natCast_add, Rat.add_comm]
    cases p x <;> rfl
noncomputable def lawOn (T : List (α × α)) : Dist (α → α) := .unif ((MM.univ (α → α)).filter fun π => decide (HoldsOn T π))
theorem lawOn_ge {T L : List (α × α)} (hT : T <:+ L) (h : (L.map (·.1)).Nodup) (h' : (L.map (·.2)).Nodup) :
    1 ≤ (lawOn T).Pr (fun π => decide (HoldsOn L π)) * ((MM.card α ^ (L.length - T.length) : Nat) : Rat) := by
  obtain ⟨P, rfl⟩ := hT
  have a := holds_many P T h h'
  have b : 0 < MM.cnt (HoldsOn T) := by
    rw [List.map_append] at h h'
    exact holds_pos (List.nodup_append.1 h).2.1 (List.nodup_append.1 h').2.1
  have c : ((MM.univ (α → α)).filter fun π => decide (HoldsOn T π)).countP (fun π => decide (HoldsOn (P ++ T) π)) =
      MM.cnt (HoldsOn (P ++ T)) := by
    rw [List.countP_filter]
    refine List.countP_congr fun π _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun k => k.1, fun k => ⟨k, k.1, fun e he => k.2 e (List.mem_append_right _ he)⟩⟩
  rw [lawOn, Pr, E_unif, lsum_ind, c, ← MM.cnt_eq_length, List.length_append, Nat.add_sub_cancel, Rat.mul_assoc, ← Rat.natCast_mul]
  generalize MM.cnt (HoldsOn T) = n at a b
  generalize MM.cnt (HoldsOn (P ++ T)) * MM.card α ^ P.length = m at a
  have n0 : (n : Rat) ≠ 0 := fun e => by have := Rat.natCast_eq_zero_iff.1 e; omega
  rw [← Rat.inv_mul_cancel _ n0]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
theorem lawOn_mass {T : List (α × α)} (h : (T.map (·.1)).Nodup) (h' : (T.map (·.2)).Nodup) : (lawOn T).mass = 1 := by
  have := holds_pos h h'
  rw [MM.cnt_eq_length] at this
  exact mass_unif (List.ne_nil_of_length_pos this)
theorem lawOn_supp {T : List (α × α)} {π} (h : (lawOn T).Supp π) : HoldsOn T π :=
  of_decide_eq_true (List.mem_filter.1 (Orc.unif_supp h)).2
end

theorem perms_eq (T : List (St × St)) : perms T = lawOn T :=
  congrArg Dist.unif (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)
theorem card_St : MM.card St = 256 ^ 200 := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
theorem perms_supp {T π} (h : (perms T).Supp π) : Holds T π := lawOn_supp (perms_eq T ▸ h)
theorem answer_back {π : St → St} (h : ∀ x y, π x = π y → x = y) (x : St) : answer π (false, π x) = x :=
  h _ _ (epsilon_spec (p := fun z => π z = π x) ⟨x, rfl⟩)
theorem perms_mass {T : List (St × St)} (h : (T.map (·.1)).Nodup) (h' : (T.map (·.2)).Nodup) : (perms T).mass = 1 :=
  perms_eq T ▸ lawOn_mass h h'
/-- Each further pair holds with a chance of at least one in the number of states. -/
theorem perms_ge {T L : List (St × St)} (hT : T <:+ L) (h : (L.map (·.1)).Nodup) (h' : (L.map (·.2)).Nodup) :
    1 ≤ (perms T).Pr (fun π => decide (Holds L π)) * 256 ^ (200 * (L.length - T.length)) := by
  have := lawOn_ge hT h h'
  rw [card_St, ← Nat.pow_mul, Rat.natCast_pow] at this
  rw [perms_eq]
  exact this
end Threshold.Sponge

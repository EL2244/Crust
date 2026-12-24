import Faest.Proof.SepDefs
import Faest.Proof.IdealPrp
/-! Growing the hidden part of a tree with the cipher gives the keys of the whole tree; uniform leaf keys are rarely weak. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal Tree
variable {C : Ctx} {δ : C.Chal} {iv : Block} {uh : BitVec (3 * C.P.lam)}

theorem keys_step (f : Fresh C) (it : Nat × Nat) (β : Nat) : (step C δ iv uh f it).keys.getD β 0 =
    if it.1 < C.D ∧ 0 < β ∧ (β - 1) / 2 = it.2 ∧ β < 2 * C.P.L - 1 then C.childKey iv β (f.keys.getD it.2 0)
    else f.keys.getD β 0 := by
  unfold step patch
  dsimp only
  by_cases h : it.1 < C.D
  · simp only [sr_vec_getD_set, levelSet, sr_join0, keyAt, childKey, h, true_and, ite_true]
    by_cases h2 : 2 * it.2 + 2 = β ∧ 2 * it.2 + 2 < 2 * C.P.L - 1
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right (by omega), show (β - 1) / 2 = it.2 by omega]
    · rw [ite_eq_right h2]
      by_cases h1 : 2 * it.2 + 1 = β ∧ 2 * it.2 + 1 < 2 * C.P.L - 1
      · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega), show (β - 1) / 2 = it.2 by omega]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (c := it.1 < C.D ∧ _) fun x => h x.1]
    split
    · rfl
    · split <;> rfl

theorem keys_fold (l : List (Nat × Nat)) (hl : ∀ a ∈ l, a ∈ items C δ) (hs : l.Pairwise fun a b => a.1 ≤ b.1)
    (f : Fresh C) (β : Nat) : (l.foldl (step C δ iv uh) f).keys.getD β 0 =
      if 0 < β ∧ β < 2 * C.P.L - 1 ∧ ∃ a ∈ l, a.1 < C.D ∧ a.2 = (β - 1) / 2 then
        C.childKey iv β ((l.foldl (step C δ iv uh) f).keys.getD ((β - 1) / 2) 0)
      else f.keys.getD β 0 := by
  induction l generalizing f β with
  | nil => simp
  | cons it l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    have ih := ih (fun a ha => hl a (.tail _ ha)) h2 (step C δ iv uh f it)
    rw [List.foldl_cons, ih β]
    by_cases c : 0 < β ∧ β < 2 * C.P.L - 1 ∧ ∃ a ∈ l, a.1 < C.D ∧ a.2 = (β - 1) / 2
    · obtain ⟨c1, c2, a, ha, c3⟩ := id c
      rw [ite_eq_left c, ite_eq_left ⟨c1, c2, a, .tail _ ha, c3⟩]
    rw [ite_eq_right c, keys_step]
    by_cases d : it.1 < C.D ∧ 0 < β ∧ (β - 1) / 2 = it.2 ∧ β < 2 * C.P.L - 1
    · obtain ⟨d1, d2, d3, d4⟩ := id d
      have dep := ((mem_level_lt d1).1 (Hid.mem_items.1 (hl it (.head _))).2).2.2
      rw [ite_eq_left d, ite_eq_left ⟨d2, d4, it, .head _, d1, d3.symm⟩, d3, ih it.2, ite_eq_right, keys_step, ite_eq_right]
      · rintro ⟨-, x, y, -⟩; omega
      · rintro ⟨x, -, a, ha, a1, a2⟩
        have := ((mem_level_lt a1).1 (Hid.mem_items.1 (hl a (.tail _ ha))).2).2.2
        have := depth_parent x
        have := h1 a ha
        rw [← a2] at *; omega
    · rw [ite_eq_right d, ite_eq_right]
      rintro ⟨x, y, a, ha, a1, a2⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact d ⟨a1, x, a2.symm, y⟩
      · exact c ⟨x, y, a, ha, a1, a2⟩

theorem keys_full (hP : ParamsOK C.P) (f : Fresh C) (β : Nat) (hβ : C.hidden δ β = true) :
    ((items C δ).foldl (step C δ iv uh) f).keys.getD β 0 = (C.fullKeys iv (f.keys.getD 0 0)).getD β 0 := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    rw [keys_fold _ (fun _ h => h) Hid.items_sorted]
    by_cases h0 : β = 0
    · subst h0; rw [ite_eq_right (by omega), fullKeys_zero hP]
    have hl := hidden_lt hP hβ
    have hp := hidden_parent hβ
    have hd : depth ((β - 1) / 2) < C.D := sr_depth_lt (by omega)
    rw [ite_eq_left ⟨by omega, hl, (depth ((β - 1) / 2), (β - 1) / 2), Hid.mem_items.2 ⟨Nat.lt_trans hd C.nh_gt,
      (mem_level_lt hd).2 ⟨by show (β - 1) / 2 < _; omega, hp, rfl⟩⟩, hd, rfl⟩, ih _ (by omega) hp,
      fullKeys_child iv _ (by omega) hl]

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases h : p
  · rw [ind_false (fun x => x h), ind_true h]; grind
  · rw [ind_true h, ind_false h]; grind

theorem avg_none {α : Type} [Enum α] [Nonempty α] (p : α → Prop) (m : Nat) :
    avg (fun v : Vector α m => ind (∀ x ∈ v.toList, ¬p x)) = (1 - avg fun x => ind (p x)) ^ m := by
  induction m with
  | zero => rw [avg_vec_zero]; simp [ind_true]
  | succ m ih =>
    rw [avg_vec_succ, Rat.pow_succ, ← ih, ← avg_mul_right]
    refine avg_congr fun v => ?_
    rw [← Prp.avg_not, ← avg_mul_left]
    refine avg_congr fun x => ?_
    rw [← ind_not, ← ind_and]
    exact ind_congr (by simp [Vector.toList_push, or_imp, forall_and])

/-- The test on an IV and the leaf keys of a state. -/
def flag (C : Ctx) (a : Nat) (δ : C.Chal) (iv : Block) (f : Fresh C) : Bool :=
  C.aligned iv && (List.range C.P.tau).any fun i => C.weak a (f.keys.getD (C.P.pos i (C.idx δ i)) 0)

theorem avg_flag (h : Good C) {a : Nat} (ha : a < C.P.lam) (δ : C.Chal) :
    avg (fun iv => avg fun f => ind (flag C a δ iv f = false)) = 1 - C.p1 a := by
  have hP := h.params
  let l := (List.range C.P.tau).map fun i => C.P.pos i (C.idx δ i)
  have hn : l.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun ha hb hne e => hne (Params.pos_inj hP (List.mem_range.1 ha) (idx_lt δ _)
      (List.mem_range.1 hb) (idx_lt δ _) e).1) List.nodup_range
  have hb : ∀ x ∈ l, x < 2 * C.P.L - 1 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact Params.pos_lt hP (List.mem_range.1 hi) (idx_lt δ i)
  have e1 := avg_select l hn hb (0 : C.Key) fun ks => ind (∀ x ∈ ks, ¬C.weak a x = true)
  rw [avg_none (fun x => C.weak a x = true), show l.length = C.P.tau by simp [l]] at e1
  have e2 : avg (fun x : C.Key => ind (C.weak a x = true)) = 1 / 2 ^ a := avg_low (Nat.le_of_lt ha)
  have e3 : avg (fun x : Block => ind (C.aligned x = true)) = 1 / 2 ^ C.g := avg_low (g_le h)
  rw [e2] at e1
  have e4 (iv) : avg (fun f => ind (flag C a δ iv f = false)) =
      1 - ind (C.aligned iv = true) * (1 - (1 - 1 / 2 ^ a) ^ C.P.tau) := by
    by_cases c : C.aligned iv = true
    · rw [ind_true c, ← e1, avg_fresh]
      simp only [flag, avg_const, c, Bool.true_and]
      rw [Rat.one_mul, show ∀ x : Rat, 1 - (1 - x) = x by grind]
      refine avg_congr fun T => ind_congr ?_
      simp [l, Vector.getD]
    · rw [ind_false c, Rat.zero_mul, show (1 : Rat) - 0 = 1 by grind, ← avg_const (α := Fresh C) 1]
      exact avg_congr fun f => ind_true (by simp [flag, c])
  simp only [e4]
  rw [Prp.avg_not, avg_mul_right, e3, p1]
  simp only [Rat.div_def]; grind

end Faest.Sep

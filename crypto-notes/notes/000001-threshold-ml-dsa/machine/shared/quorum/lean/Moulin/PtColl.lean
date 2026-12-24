import Moulin.PtCollA
import Moulin.JSim
/-! Answers of H that start alike. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog E2E E2E.RO Fields MM Classical

def SameHead (x : Bytes × Bytes) (a b : Y) : Prop := x.1 ≠ x.2 ∧ (bytesOf a).take 64 = (bytesOf b).take 64
noncomputable def clash : List (Bytes × Bytes) → PP Bool
  | [] => .ret false
  | x :: l => .ask (.h x.1) fun a => .ask (.h x.2) fun b => (clash l).map (decide (SameHead x a.y b.y) || ·)
theorem clash_gives (Ω : Pt → Big) (l : List (Bytes × Bytes)) :
    Gives Ω (clash l) (decide (∃ x ∈ l, SameHead x (Ω (.h x.1)).y (Ω (.h x.2)).y)) := by
  induction l with
  | nil => exact decide_eq_false fun ⟨_, m, _⟩ => nomatch m
  | cons x l ih =>
    have e : decide (∃ y ∈ x :: l, SameHead y (Ω (.h y.1)).y (Ω (.h y.2)).y) =
        (decide (SameHead x (Ω (.h x.1)).y (Ω (.h x.2)).y) || decide (∃ y ∈ l, SameHead y (Ω (.h y.1)).y (Ω (.h y.2)).y)) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    rw [e]
    exact ih.map _
theorem clash_fst {α : Type} (T : PP α) (pts : α → List (Bytes × Bytes)) (g : α → Rat) (h : ∀ a, 0 ≤ g a) :
    runP (T.bind fun a => (clash (pts a)).map (a, ·)) (fun r => g r.1) ≤ runP T g := by
  unfold runP
  rw [E_run_bind]
  refine E_mono _ fun r => ?_
  rw [E_run_map]
  exact E_le_const _ (h _) fun _ _ => Rat.le_refl
theorem clash_meet (l : List (Bytes × Bytes)) (h : ∀ x ∈ l, cls x.1 = 1 ∧ cls x.2 = 1) (v : Bool) (τ : Table Pt Big) (k : v = true → Meet τ) :
    ((clash l).run (lazy (univ Big)) τ).E (fun r => ind (v || r.1)) ≤ ((clash l).run (lazy (univ Big)) τ).E fun r => SB.I (Meet r.2) := by
  induction l generalizing v τ with
  | nil =>
    simp only [clash, run, E_pure]
    cases v with
    | false => exact SB.I_nonneg _
    | true => rw [SB.I_pos (k rfl)]; exact ind_le_one _
  | cons x l ih =>
    simp only [clash, run, E_bind]
    refine lazy_le τ _ fun a τ₁ a1 g1 => lazy_le τ₁ _ fun b τ₂ a2 g2 => ?_
    dsimp only
    rw [E_run_map, E_run_map]
    simp only [← Bool.or_assoc]
    refine ih (fun y m => h y (List.mem_cons_of_mem _ m)) _ τ₂ fun e => ?_
    rcases Bool.or_eq_true_iff.1 e with e | e
    · obtain ⟨c, c', d, d', k1, k2, k3, k4, k5⟩ := k e
      exact ⟨c, c', d, d', k1, k2, g2 _ _ (g1 _ _ k3), g2 _ _ (g1 _ _ k4), k5⟩
    · obtain ⟨n, e⟩ := of_decide_eq_true e
      have t : ∀ z : Big, (bytesOf z.y).take 64 = z.take 64 := fun z => by
        rw [SB.bytesOf_y, Big.take, tab, ← List.map_take]; rfl
      exact ⟨.h x.1, .h x.2, a, b, (h x List.mem_cons_self).1, (h x List.mem_cons_self).2, g2 _ _ a1, a2, fun z => n (Pt.h.inj z),
        by rw [← t, ← t, e]⟩
theorem clash_budget : ∀ l : List (Bytes × Bytes), (clash l).Budget isC (2 * l.length)
  | [] => trivial
  | x :: l => by
    have a := isC_01 (.h x.1); have b := isC_01 (.h x.2)
    rw [List.length_cons]
    exact ⟨by omega, fun _ => ⟨by omega, fun _ => (Orc.budget_map (clash_budget l) _).mono (by omega)⟩⟩
theorem cls_part {j : Nat} {u : List FP} (hj : j = 1 ∨ j = 2) (hu : u.length = 10) : cls (partPt j u 0) = 1 := by
  have e : (six u).length = 50 := by
    rw [six, length_flat (n := 5) fun _ _ => by simp only [tab, List.length_map, List.length_range], hu]
  refine if_pos ⟨by simp only [partPt, List.length_cons, List.length_append, List.length_nil, e], ?_⟩
  rcases hj with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
/-- The points are those of first blocks of parts 1 and 2. -/
theorem clash_le (L : Lim) (U : Setup) (E : Env) {α : Type} (B : RC α) {qH qM : Nat} (h1 : B.Budget RCmd.isHash qH) (h2 : B.Budget RCmd.isMsg qM)
    (pts : (α × RWorld K) × BK → List (Bytes × Bytes)) (h3 : ∀ a, (pts a).length ≤ 128 ∧ ∀ x ∈ pts a, ∃ j u v, (j = 1 ∨ j = 2) ∧ u.length = 10 ∧
      v.length = 10 ∧ x = (partPt j u 0, partPt j v 0)) :
    runP ((playR codec L U E B {} ({}, {})).bind fun a => (clash (pts a)).map (a, ·)) (fun r => ind r.2) ≤
      ((qH + 2 ^ 12 * qM + 256 : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b : (playR codec L U E B {} ({}, {})).Budget isC (qH + 2 ^ 12 * qM) :=
    Budget.via (cls_box codec L.k L.r) (Budget.via (cls_ctrl U L.cap E L.n false) (h1.add (h2.scale _)) _) _
  generalize playR codec L U E B {} ({}, {}) = T at b ⊢
  refine Rat.le_trans ?_ (meet_le (T.bind fun a => (clash (pts a)).map (a, ·)) _ (b.bind fun a =>
    Orc.budget_map ((clash_budget _).mono (by have := (h3 a).1; omega)) _))
  unfold runP
  rw [E_run_bind, E_run_bind]
  refine E_mono _ fun r => ?_
  rw [E_run_map, E_run_map]
  refine clash_meet _ (fun x m => ?_) false _ nofun
  obtain ⟨j, u, v, a1, a2, a3, rfl⟩ := (h3 r.1).2 x m
  exact ⟨cls_part a1 a2, cls_part a1 a3⟩
end Threshold.Moulin

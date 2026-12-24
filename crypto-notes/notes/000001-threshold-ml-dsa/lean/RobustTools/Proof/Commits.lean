import RobustTools.Proof.CommitsJoin
/-! Commit and reveal: the chances of all acts add up. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Committing
open scoped ENNReal

namespace Commit
variable {H : Type} [Fintype H] {S : Committing H}
/-- What is left to lose with the counts `n`, if at most `A` digests are ever seen. -/
def budget (S : Committing H) (A : ℕ) (n : Counts) : ℝ≥0∞ := n.roots / S.least + S.tries n / Fintype.card S.Salt +
  (S.tries n + n.commits + n.tops + n.lists : ℕ) * (A / Fintype.card S.Dg)

theorem lose_small {α : Type} (B : Caller S α) {n : Counts} (hB : n.Bound B) {A : ℕ} {p : Pub S} {T : Tb S} (inv : p.Inv) (clean : p.Clean T)
    (size : (p.Seen T).encard + S.all n ≤ A) :
    p.Small (p.Good T) (fun w => lose (eager w) Wrong B (p.state w, p.table T w)) (budget S A n) := by
  induction B generalizing n p T with
  | ret a => simp [Pub.Small, lose]
  | draw l k ih =>
    exact (Pub.Small.draw l (Bad := fun _ => False) (ε := 0) (fun _ _ => lose_le_one ..) (fun b _ _ =>
      ih b ⟨hB.1 b, hB.2.1 b, hB.2.2.1 b, hB.2.2.2.1 b, hB.2.2.2.2 b⟩ inv clean size) (by simp)).mono (add_zero _).le fun w _ x => ⟨x, le_rfl⟩
  | ask x k ih =>
    have after {n' : Counts} (h : ∀ y, n'.Bound (k y)) :
        Pub.After (fun y w => lose (eager w) Wrong (k y.1) y.2) (S.all n') A (budget S A n') :=
      ⟨fun _ _ => lose_le_one .., fun y _ _ => ih y (h y)⟩
    obtain ⟨a, b, c, d, e⟩ := n
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, e₁, e₂⟩ := hB
    have next := after (n' := ⟨_, _, _, _, _⟩) fun y => ⟨a₂ y, b₂ y, c₂ y, d₂ y, e₂ y⟩
    cases x with
    | hash z =>
      cases z with
      | commit κ j m σ =>
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' a₁
        refine (Pub.step_hash inv clean _ next (le_of_eq_of_le ?_ size)).mono (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
        · simp only [isLeaf, isTop, Committing.all, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero]; congr 2; ring
        · simp only [isLeaf, isTop, budget, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero, div_eq_mul_inv]; push_cast; ring
      | root κ hs =>
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' b₁
        refine (Pub.step_hash inv clean _ next (le_of_eq_of_le ?_ size)).mono (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
        · simp only [isLeaf, isTop, Committing.all, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero]; congr 2; ring
        · simp only [isLeaf, isTop, budget, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero, div_eq_mul_inv]; push_cast; ring
    | commit κ j fr y =>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' c₁
      refine (Pub.step_commit inv clean next (le_of_eq_of_le ?_ size)).mono (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
      · simp only [Committing.all, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero]; congr 2; ring
      · simp only [budget, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero, div_eq_mul_inv]; push_cast; ring
    | root κ j ρ =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' d₁
      refine (Pub.step_root inv clean ρ next (le_of_eq_of_le ?_ size)).mono (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
      · simp only [Committing.all, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero]; congr 2; ring
      · simp only [budget, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero, div_eq_mul_inv]; push_cast; ring
    | list κ j E =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' e₁
      refine (Pub.step_list inv clean E next (le_of_eq_of_le ?_ size)).mono (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
      · simp only [Committing.all, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero]; congr 2; ring
      · simp only [budget, tries, Bool.toNat, cond, Nat.add_sub_cancel, Nat.sub_zero, div_eq_mul_inv]; push_cast; ring
    | free b => exact Pub.step_free inv clean b next size
    | give κ j => exact Pub.step_give inv clean next size

/-- The public part of the first state. -/
def first (S : Committing H) : Pub S := ⟨fun _ _ => none, fun _ => False, fun _ => False, fun _ => none, fun _ _ => none, fun _ => none⟩

theorem lose_le {α : Type} (B : Caller S α) {n : Counts} (hB : n.Bound B) :
    lose (host False) Wrong B (.start S, fun _ => none) ≤ S.bound n := by
  have h := lose_small B hB (A := S.all n) (p := first S) (T := fun _ => none) ⟨nofun, nofun, nofun, nofun, fun _ h => absurd rfl h, nofun⟩
    ⟨nofun, nofun⟩ (by simp [Pub.Seen, first])
  have k (w) : (first S).Knows w := fun _ => ⟨nofun, nofun⟩
  have g (w) : (first S).Good (fun _ => none) w := ⟨nofun, fun ⟨_, _, _, h, _⟩ => h rfl⟩
  have t (w) : (first S).table (fun _ => none) w = fun _ => none := funext fun z => by cases z <;> simp [Pub.table, Pub.laid, first]
  simp only [Pub.Small, k, g, t, and_self, ind_true, one_mul, mean_const, mul_one] at h
  rw [lose_eager]
  refine h.trans ?_
  rw [budget, bound, sq, mul_div_assoc]
  gcongr
  simp only [Committing.all]
  nlinarith [Nat.zero_le (Fintype.card H * (n.tops + n.lists))]
end Commit

theorem commits : Commits := fun _ _ S _ A n hA F hF => by
  simp only [oracle, Env.mean_law, Env.random, mean_pure, mean_lawWith_serve]
  exact (Commit.le_lose Commit.host_split hF A _).trans (add_le_add_right (Commit.lose_le A hA) _)

theorem sameVerdict : SameVerdict := fun _ _ S s κ j x ρ E hx hr a b e => by
  rw [Commit.test_yes hx hr ⟨a, b⟩, ← e, update_eq_self, Functor.map_map]
  simp

theorem revealOpens : RevealOpens := fun _ _ S h s κ j a m ρ r hr => by
  obtain ⟨salt, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨salt, by rw [Commit.reveal_yes ((Commit.put_seat ..).trans (if_pos rfl)) ⟨rfl, id⟩], rfl⟩

end RobustTools.Proof

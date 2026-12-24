import SeedEngine.Statement.Join
import SeedEngine.Proof.PadsTable

/-! # Join: a test that lacks an honest sender holds with chance one over the number of MACs -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

namespace Join
/-- A bound on each fibre of `φ` gives the bound on the whole. -/
theorem fibres_le {W Y : Type} (μ : PMF W) (K : W → Prop) (φ : W → Y) (f g : Y → W → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ y, mean μ (fun w => ind (K w ∧ φ w = y) * f y w) ≤
      mean μ (fun w => ind (K w ∧ φ w = y) * g y w) + c * mean μ fun w => ind (K w ∧ φ w = y)) :
    mean μ (fun w => ind (K w) * f (φ w) w) ≤ mean μ (fun w => ind (K w) * g (φ w) w) + c * mean μ fun w => ind (K w) := by
  rw [Hidden.mean_fibres μ φ fun y w => ind (K w) * f y w, Hidden.mean_fibres μ φ fun y w => ind (K w) * g y w,
    Hidden.mean_fibres μ φ fun _ w => ind (K w), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  simpa only [← mul_assoc, ← ind_and, and_comm (b := K _)] using h y

variable {H : Type} [Fintype H] {S : Joining H}

/-- The MACs by name, sender and receiver. -/
abbrev Table (S : Joining H) : Type := S.Name → H → H → S.M

/-- The chance of a true result on a given table. -/
def val (b : Prop) (A : Prog S.Act S.Ans Prop) (w : Table S) (J : Set (S.Name × H)) : ℝ≥0∞ :=
  mean (lawWith (S.game b).answer A (w, J)) fun r => ind r.1

theorem val_le_one (b : Prop) (A : Prog S.Act S.Ans Prop) (w J) : val b A w J ≤ 1 := mean_ind_le_one ..

theorem val_join (b : Prop) (x j) (k : (H → S.M) → Prog S.Act S.Ans Prop) (w J) :
    val b (.ask (.join x j) k) w J = val b (k (w x j)) w (insert (x, j) J) :=
  congrArg (mean · _) (PMF.pure_bind _ _)

theorem val_test (b : Prop) (x v y) (k : Prop → Prog S.Act S.Ans Prop) (w J) :
    val b (.ask (.test x v y) k) w J =
      val b (k (y = ∑ j ∈ (S.targets x).erase v, w x j v ∧ (b → ∀ j ∈ (S.targets x).erase v, (x, j) ∈ J))) w J :=
  congrArg (mean · _) (PMF.pure_bind _ _)

/-- The table that moves the MACs of `j` on the name `x` by `d`. -/
def move (x : S.Name) (j : H) (d : H → S.M) : Table S := Pi.single x (Pi.single j d)

omit [Fintype H] in
theorem move_other {x x' : S.Name} {j j' : H} (h : (x', j') ≠ (x, j)) (d : H → S.M) (w : Table S) :
    (w + move x j d) x' j' = w x' j' := by
  by_cases a : x' = x
  · subst a
    have : j' ≠ j := fun e => h (e ▸ rfl)
    simp [move, this]
  · simp [move, a]

/-- The test `K` reads no MAC of a holder that has not joined. -/
def Blind (J : Set (S.Name × H)) (K : Table S → Prop) : Prop := ∀ x j, (x, j) ∉ J → ∀ d w, K (w + move x j d) ↔ K w

/-- A sum that holds the MAC of a holder that has not joined meets a reply with chance `1 / |M|`. -/
theorem guess {J : Set (S.Name × H)} {K : Table S → Prop} (hK : Blind J K) {x : S.Name} {v j : H} (T : Finset H) (hj : j ∈ T)
    (no : (x, j) ∉ J) (y : S.M) : mean (unif (Table S)) (fun w => ind (K w) * ind (y = ∑ l ∈ T, w x l v)) =
      1 / Fintype.card S.M * mean (unif (Table S)) fun w => ind (K w) := by
  have := Hidden.shows_shift (K := K) (φ := fun w : Table S => ∑ l ∈ T, w x l v) (fun δ => move x j (Pi.single v δ))
    (fun δ w => hK x j no _ w) (fun δ w => by
      rw [← add_sum_erase T _ hj, ← add_sum_erase T _ hj, add_right_comm]
      congr 1
      · simp [move]
      · exact sum_congr rfl fun l hl => congrFun (move_other (by simpa using (mem_erase.1 hl).1) _ w) v) fun m => ind (y = m)
  rw [this, mul_comm, one_div, ← unif_apply y, ← mean_ind_eq]
  simp only [eq_comm]

/-- Two games, one of which is strict, differ by at most `1 / |M|` for each test. -/
theorem run {b b' : Prop} (hb : b ∨ b') (A : Prog S.Act S.Ans Prop) {m : ℕ} (hA : A.Calls S.tests m) {J : Set (S.Name × H)}
    {K : Table S → Prop} (hK : Blind J K) : mean (unif (Table S)) (fun w => ind (K w) * val b A w J) ≤
      mean (unif (Table S)) (fun w => ind (K w) * val b' A w J) + m / Fintype.card S.M * mean (unif (Table S)) fun w => ind (K w) := by
  induction A generalizing m J K with
  | ret a => exact le_self_add
  | draw p k ih =>
    have e (b : Prop) : mean (unif (Table S)) (fun w => ind (K w) * val b (.draw p k) w J) =
        mean p fun a => mean (unif (Table S)) fun w => ind (K w) * val b (k a) w J := by
      rw [mean_comm]
      exact mean_congr _ fun w _ => by rw [mean_mul]; exact congrArg _ (mean_bind _ _ _)
    rw [e, e, ← mean_add_const]
    exact mean_mono _ fun a _ => ih a (hA a) hK
  | ask c k ih =>
    cases c with
    | join x j =>
      simp only [val_join]
      refine fibres_le _ K (fun w => w x j) (fun a w => val b (k a) w _) (fun a w => val b' (k a) w _) _ fun a =>
        ih a (hA.2 a) fun x' j' no d w => ?_
      rw [hK x' j' (fun h => no (.inr h)), move_other fun e => no (.inl e.symm)]
    | test x v y =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hA.1; simp [Joining.tests] at this; omega⟩
      have split : ((m + 1 : ℕ) : ℝ≥0∞) / Fintype.card S.M = m / Fintype.card S.M + 1 / Fintype.card S.M := by
        rw [Nat.cast_succ, ENNReal.add_div]
      simp only [val_test]
      by_cases all : ∀ j ∈ (S.targets x).erase v, (x, j) ∈ J
      · simp only [eq_true all, implies_true, and_true]
        refine fibres_le _ K (fun w => y = ∑ j ∈ (S.targets x).erase v, w x j v) (fun a w => val b (k a) w J)
          (fun a w => val b' (k a) w J) _ fun a => (ih a (m := m) (hA.2 a) fun x' j' no d w => ?_).trans (by gcongr; omega)
        rw [hK x' j' no, sum_congr rfl fun l hl => congrFun (move_other (fun e => no (e ▸ all l hl)) d w) v]
      · obtain ⟨j, hj, no⟩ : ∃ j ∈ (S.targets x).erase v, (x, j) ∉ J := by simpa only [not_forall, exists_prop] using all
        have base := ih False (m := m) (hA.2 False) hK
        have bad := guess hK (v := v) _ hj no y
        have near (b : Prop) (f : Prop → Table S → ℝ≥0∞) (hf : ∀ p w, f p w ≤ 1) (p p' : Table S → Prop)
            (e : ∀ w, y ≠ ∑ j ∈ (S.targets x).erase v, w x j v → p w = p' w) :
            mean (unif (Table S)) (fun w => ind (K w) * f (p w) w) ≤ mean (unif (Table S)) (fun w => ind (K w) * f (p' w) w) +
              1 / Fintype.card S.M * mean (unif (Table S)) fun w => ind (K w) := by
          rw [← bad, ← mean_add]
          refine mean_mono _ fun w _ => ?_
          rw [← mul_add]
          gcongr
          by_cases h : y = ∑ j ∈ (S.targets x).erase v, w x j v
          · rw [ind_pos h]; exact (hf _ _).trans le_add_self
          · rw [e w h]; exact le_self_add
        rw [split, add_mul, ← add_assoc]
        rcases hb with hb | hb
        · simp only [eq_true hb, eq_false all, true_implies, and_false] at base ⊢
          refine base.trans ?_
          rw [add_right_comm]
          exact add_le_add_left (near b' (fun p w => val b' (k p) w J) (fun _ _ => val_le_one ..) _ _ fun w h => by simp [h]) _
        · simp only [eq_true hb, eq_false all, true_implies, and_false] at base ⊢
          exact (near b (fun p w => val b (k p) w J) (fun _ _ => val_le_one ..) _ (fun _ => False) fun w h => by simp [h]).trans
            (add_le_add_left base _)

theorem law_le {b b' : Prop} (hb : b ∨ b') (A : Prog S.Act S.Ans Prop) {m : ℕ} (hA : A.Calls S.tests m) :
    (S.game b).law A True ≤ (S.game b').law A True + m / Fintype.card S.M := by
  have := run hb A hA (J := ∅) (K := fun _ => True) fun _ _ _ _ _ => Iff.rfl
  simp only [ind_true, one_mul, mean_const, mul_one] at this
  rw [Env.law_true, Env.law_true]
  exact (mean_map _ _ _).trans_le (this.trans (le_trans (by exact le_rfl) (add_le_add_left (mean_map _ _ _).ge _)))
end Join

theorem joinTests : JoinTests := fun _ _ _ A _ hA => ⟨Join.law_le (.inr trivial) A hA, Join.law_le (.inl trivial) A hA⟩

end SeedEngine.Proof

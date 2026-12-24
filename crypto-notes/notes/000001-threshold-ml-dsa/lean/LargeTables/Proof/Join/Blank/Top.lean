import LargeTables.Proof.Join.Blank.Step
import LargeTables.Proof.Join.Blank.Fails
import Common.Threshold.Proof.AverageFrom

/-! # The comparison for one key under fixed oracles -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open scoped ENNReal

theorem fixed_served {Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (P : Prog Q R α) (s : σ) :
    fixed g (P.serve h s) = lawWith (fun x s => fixed g (h x s)) P s := by
  induction P generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (KeyOnly.fixed_bind _ _ _).trans (by simp only [lawWith, ih])
/-- A factor at each fixed function holds under random oracles. -/
theorem lazy_le_mul {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (a b : Prog Z V Prop) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (T)
    (h : ∀ g, fixed g a True ≤ κ * fixed g b True) : lazy ν a T True ≤ κ * lazy ν b T True := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  simp only [Threshold.Witness.lazy_eq_lintegral]
  rw [← MeasureTheory.lintegral_const_mul' _ _ hκ]
  exact MeasureTheory.lintegral_mono fun g => h _

namespace Case
variable (c : Case)
def answers (M : Mode c.F) : (x : Bytes ⊕ Move' c.F) → Right c.F → PMF (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) x × Right c.F)
  | .inl z, u => .pure (c.g (.inl (.inl (.inl (.inr z)))), u)
  | .inr x, u => c.turn M x u
theorem fixed_whole {α : Type} (M : Mode c.F) (P : Acts c.F α) (u : Right c.F) :
    fixed c.g (whole P (Over.right c.C c.C' c.N c.X c.ν c.key c.dealer M) u) = lawWith (c.answers M) P u := by
  rw [whole, fixed_served]; congr 1; funext x u
  cases x with
  | inl z => exact (KeyOnly.fixed_map _ _ _).trans (PMF.pure_map _ _)
  | inr x => rfl
/-- The weight of the first state. -/
def weight : ℝ≥0∞ := if c.dealer then 1 else rateSums * ∏ j, rate c.F c.C' j
theorem alike_first (μ b : Sums) : Alike c.C' c.key.2 μ b (({}, {}) : c.F.Home × c.F.setting.Func) ({}, {}) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ h => (by cases h), fun _ ⟨_, _, _, h, _⟩ => (by cases h), fun _ _ _ ⟨_, _, _, h, _⟩ => (by cases h), fun _ _ _ ⟨_, _, _, h, _⟩ => (by cases h)⟩
theorem fam_first (w) : c.Fam (fun _ => (({}, {}), w)) (fun _ => (({}, {}), w)) c.weight := by
  unfold weight
  cases hd : c.dealer
  · refine .inl ⟨hd, fun _ _ => ⟨c.alike_first _ _, rfl⟩, fun _ => ⟨id, fun _ => ⟨fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩⟩,
      fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, le_of_eq ?_⟩
    rw [filter_true_of_mem fun _ _ _ => rfl]; rfl
  · exact .inr ⟨0, 0, _, _, rfl, rfl, c.alike_first _ _, rfl, fun _ _ _ ⟨_, _, _, h, _⟩ => (by cases h), .inl hd, le_rfl⟩
theorem one_key (H : c.Facts) (P : c.F.Runner) : fixed c.g (gameS c.C c.C' c.N c.X c.ν c.key c.dealer P) True ≤ c.weight *
    fixed c.g (runR c.C c.C' c.N c.X c.ν c.key c.dealer c.B P >>= fun r => winsR c.key r.1 r.2.2) True := by
  simp only [gameS, runR, bind_assoc, KeyOnly.fixed_bind, fixed_whole, ← mean_ind_true, mean_bind]
  rw [← mean_mul]
  refine mean_mono _ fun w _ => ?_
  have := (run (h := c.answers c.S) (h' := c.answers c.B) (D := unif Narrow) (D' := unif Wide) (I := c.Reached c.S) (I' := c.Held) (Dead := fun u => ¬ c.Live u)
    (Fam := c.Fam) (G := fun r => mean (fixed c.g ((· ∧ Sound c.key c.dealer r.2.1.2 r.2.1.1) <$> winsR c.key r.1 r.2.2)) ind)
    (G' := fun r => mean (fixed c.g (winsR c.key r.1 r.2.2)) ind) (fun x s t k f i i' G G' cmp => ?_) (fun x u h r hr => ?_)
    ⟨fun _ => mean_le_one _ ind_le_one, fun a u _ d => ?_, fun a s t k f _ _ => ?_⟩ P).2.2 () _ _ _ (c.fam_first w) (fun _ => reach_first) fun _ => ⟨reach_first, keyed_first⟩
  · simpa only [mean_const] using this
  · cases x with
    | inl z => simpa only [answers, mean_pure] using cmp.2.2 _ s t k f i i'
    | inr x => exact step_turn H f i i' cmp
  · cases x with
    | inl z => obtain rfl : r = (_, u) := by simpa [answers] using hr
               exact ⟨h, id⟩
    | inr x => exact c.keepsS h hr
  · beta_reduce
    rw [KeyOnly.fixed_map, mean_map]
    exact le_antisymm (mean_le _ fun _ _ => (ind_neg fun e => d e.2).le) zero_le
  · have key {w} (e : ∀ μ, (s μ).2 = w) (e' : ∀ b, (t b).2 = w) (hk : 1 ≤ k) : mean (unif Narrow) (fun μ => mean (fixed c.g ((· ∧ Sound c.key c.dealer
        (s μ).1.2 (s μ).1.1) <$> winsR c.key a (s μ).2)) ind) ≤ k * mean (unif Wide) fun b => mean (fixed c.g (winsR c.key a (t b).2)) ind := by
      simp only [e, e', mean_const]
      refine (mean_le _ fun μ _ => ?_).trans (le_mul_of_one_le_left' hk)
      rw [KeyOnly.fixed_map, mean_map]; exact mean_mono _ fun _ _ => ind_mono And.left
    rcases f with ⟨-, al, -, -, wt⟩ | ⟨_, _, u, v, rfl, rfl, -, st, -, -, wt⟩
    · refine key (fun μ => (al μ 0).2) (fun b => (al 0 b).2.symm.trans (al 0 0).2) (le_trans ?_ wt)
      exact one_le_mul H.sums (one_le_prod' fun j _ => H.rate j)
    · exact key (fun _ => st) (fun _ => rfl) wt
end Case

end LargeTables.Run.Blank

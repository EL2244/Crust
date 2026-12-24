-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyTable`.
import MoulinMajority.Adaptive.Static.Proof.EarlyLate
import MoulinMajority.Adaptive.Static.Proof.FlowMove
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G}

def Mode.fixT (μ : Mode G (Laws U)) (k : ℕ) (T : Table G) : Mode G (Laws U) :=
  { μ with table := fun w => if w.tables.length = k then pure T else μ.table w }

theorem mem_pure {β : Type} {x y : β} (h : y ∈ (PMF.pure x).support) : y = x := (PMF.mem_support_pure_iff _ _).1 h
theorem pass_tables (μ : Mode G (Laws U)) (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : U.σ) :
    ∀ y ∈ (w.commit μ a κ s).support, y.1.2.tables = w.tables := by
  intro y hy
  cases h : a.transcript.sid with
  | none => rw [pass_none (μ := μ) (w := w) h, early_run_pure] at hy; rw [mem_pure hy]
  | some I =>
    rw [pass_eq (μ := μ) (w := w) h, early_run_bind] at hy
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [early_run_map] at hy
    obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [mem_pure hy]
    unfold World.firstAt at hz
    split_ifs at hz
    · rw [early_run_pure] at hz; rw [mem_pure hz]
    · rw [early_run_map] at hz
      obtain ⟨v, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      rw [mem_pure hz]
theorem settle_tables (μ : Mode G (Laws U)) (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : U.σ) :
    ∀ y ∈ (w.settle μ c a p s).support, y.1.2.tables = w.tables := by
  intro y hy
  cases p with
  | send f k => rw [settle_fly, early_run_pure] at hy; rw [mem_pure hy]; rfl
  | fail => rw [settle_fail, early_run_pure] at hy; rw [mem_pure hy]
  | done κ => rw [settle_done] at hy; have := pass_tables μ _ _ κ s y hy; exact this
  | ask x k => exact x.elim
def replyRest {m : Type → Type} [Monad m] (μ : Mode G m) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G)
    (f : PreCommit G (PrepResult G)) (w₁ : World G) : m (Response G × World G) :=
  (if Draws a then μ.dither w₁ (took a r) else pure a.own.2) >>= fun v => w₁.settle μ c (heard a r p v) f
theorem rest_tables (μ : Mode G (Laws U)) (c a r p f) (w₁ : World G) (s : U.σ) :
    ∀ y ∈ (replyRest μ c a r p f w₁ s).support, y.1.2.tables = w₁.tables := by
  intro y hy
  rw [replyRest, early_run_bind] at hy
  obtain ⟨z, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  exact settle_tables μ w₁ c _ f _ y hy
theorem hears_run {w : World G} {c r p y} (h : w.hears c r p = some y) : ∃ a, w.runs[c]? = some a := by
  rcases e : w.runs[c]? with _ | a
  · simp [World.hears, e] at h
  · exact ⟨a, rfl⟩

theorem mix_drawn (μ : Mode G (Laws U)) (hμ : ∀ w, μ.table w = U.pick (unif (Table G))) (k : ℕ) (w : World G) (d : Transcript G)
    {β : Type} (R : World G → Laws U (β × World G)) (hR : ∀ w₁ s, ∀ y ∈ (R w₁ s).support, y.1.2.tables = w₁.tables)
    (s : U.σ) : Mix (unif (Table G)) (fun y : (β × World G) × U.σ => ¬ k < w.tables.length ∧ k < y.1.2.tables.length)
      ((w.drawn μ d >>= R) s) fun T => (w.drawn (μ.fixT k T) d >>= R) s := by
  unfold World.drawn
  rcases d.sid with _ | I
  · exact .same _
  · dsimp only
    by_cases q : (w.tables.lookup I).isSome
    · simp only [if_pos q]; exact .same _
    simp only [if_neg q]
    by_cases n : w.tables.length = k
    · have e : ((fun T => { w with tables := (I, T) :: w.tables }) <$> μ.table w >>= R) s =
          (unif (Table G)).bind fun T => R { w with tables := (I, T) :: w.tables } s := by
        rw [bind_map_left, hμ, pick_bind]
      have e' (T : Table G) : ((fun T => { w with tables := (I, T) :: w.tables }) <$> (μ.fixT k T).table w >>= R) s =
          R { w with tables := (I, T) :: w.tables } s := by
        simp only [Mode.fixT, if_pos n, map_pure, pure_bind]
      simp only [e, e']
      refine Mix.all fun T y hy => ⟨by omega, ?_⟩
      rw [hR _ s y hy, List.length_cons]; omega
    · simp only [Mode.fixT, if_neg n]; exact .same _
end MoulinMajority.Adaptive

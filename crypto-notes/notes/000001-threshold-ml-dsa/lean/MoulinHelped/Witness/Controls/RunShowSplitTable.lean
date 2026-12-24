import MoulinHelped.Proof.EarlyFix
import MoulinHelped.Witness.Controls.GameSpec
open Common.Hop
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G}

theorem answerC_reply (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (w : World G) (c : ℕ)
    (r : Broadcast G) (p : Private G) : answerC mem lock ρ μ (.reply c r p) w = answer ρ μ (.reply c r p) w := rfl

theorem mixC_table (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U))
    (hμ : ∀ w, μ.table w = U.pick (unif (Table G))) (x : Move G) (w : World G) (s : U.σ) :
    Mix (unif (Table G)) (fun y : (x.Reply × World G) × U.σ => ¬ 0 < w.tables.length ∧ 0 < y.1.2.tables.length)
      (answerC mem lock ρ μ x w s) fun T => answerC mem lock ρ (μ.fixT 0 T) x w s := by
  cases x with
  | reply c r p =>
    simp only [answerC_reply]
    rcases hh : w.hears c r p with _ | (z | f)
    · have e (μ : Mode G (Laws U)) := answer_reply_none ρ μ w hh
      simp only [e]; exact .same _
    · obtain ⟨a, ha⟩ := hears_run hh
      have e (μ : Mode G (Laws U)) := answer_reply_word ρ μ w ha hh
      simp only [e]; exact .same _
    · obtain ⟨a, ha⟩ := hears_run hh
      have e (μ : Mode G (Laws U)) : answer ρ μ (.reply c r p) w =
          w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f := answer_reply ρ μ w ha hh
      simp only [e, replyRest_fixT]
      exact mix_drawn μ hμ 0 w _ _ (rest_tables μ c a r p f) s
  | _ => exact .same _

theorem answerC_tables (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (x : Move G)
    (w : World G) (s : U.σ) : ∀ y ∈ (answerC mem lock ρ μ x w s).support, w.tables.length ≤ y.1.2.tables.length := by
  intro y hy
  cases x with
  | reply c r p =>
    rw [answerC_reply] at hy
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none ρ μ w hh, early_run_pure] at hy; rw [mem_pure hy]
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply_word ρ μ w ha hh, early_run_pure] at hy; rw [mem_pure hy]
    · obtain ⟨a, ha⟩ := hears_run hh
      have e : answer ρ μ (.reply c r p) w = w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f :=
        answer_reply ρ μ w ha hh
      rw [e, early_run_bind] at hy
      obtain ⟨w₁, hw₁, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      rw [rest_tables μ c a r p f w₁.1 w₁.2 y hy]
      unfold World.drawn at hw₁
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · simp only [hI, early_run_pure] at hw₁; rw [mem_pure hw₁]
      · simp only [hI] at hw₁
        split_ifs at hw₁
        · rw [early_run_pure] at hw₁; rw [mem_pure hw₁]
        · rw [early_run_map] at hw₁
          obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw₁
          rw [mem_pure hu]; simp
  | start j t =>
    simp only [answerC, early_run_bind] at hy
    obtain ⟨b, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    split_ifs at hy
    · rw [settle_tables μ _ _ _ _ _ y hy]
    · rw [early_run_pure] at hy; rw [mem_pure hy]
  | abort c =>
    simp only [answerC] at hy
    rcases h : w.runs[c]? with _ | a <;> simp only [h, early_run_pure] at hy <;> rw [mem_pure hy]
  | look => simp only [answerC, early_run_pure] at hy; rw [mem_pure hy]
  | online x =>
    simp only [answerC, early_run_map] at hy
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [mem_pure hu]
theorem table_split' (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U))
    (hμ : ∀ w, μ.table w = U.pick (unif (Table G))) {α : Type} (fin : α → World G × U.σ → ℝ≥0∞)
    (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) :
    Hop.val (stepC mem lock ρ μ) fin A z = avg (unif (Table G)) fun T => Hop.val (stepC mem lock ρ (μ.fixT 0 T)) fin A z := by
  have mixS (x : Move G) (z : World G × U.σ) : Mix (unif (Table G))
      (fun r : x.Reply × World G × U.σ => ¬ 0 < z.1.tables.length ∧ 0 < r.2.1.tables.length)
      (stepC mem lock ρ μ x z) fun T => stepC mem lock ρ (μ.fixT 0 T) x z :=
    (mixC_table mem lock ρ μ hμ x z.1 z.2).map _ fun _ h => h
  refine MoulinMajority.Check.val_mix (unif (Table G)) fin (fun _ => True) (fun z => 0 < z.1.tables.length)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) ?_ ?_ ?_ ?_ A z trivial
  · intro x z _ m r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lt_of_lt_of_le m (answerC_tables mem lock ρ μ x z.1 z.2 y hy)
  · intro T x z _ m
    exact (mixS x z).eq (fun r h => h.1 m) T
  · intro x z _ _
    exact (mixS x z).1
  · intro x z _ _ T T' r nr
    exact (mixS x z).2 T T' r fun h => nr h.2
end MoulinHelped.Ablation.Game

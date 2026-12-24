import MoulinMajority.Witness.Controls.RunShowDefs
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {m : Type → Type} [Monad m]

theorem stop_shows (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G m) {w : World G} {c : ℕ}
    {a : PrepRun G} (ha : w.runs[c]? = some a) (hw : a.wait.isSome) (ht : a.transcript.task.attempts ≠ 0) (hp : a.transcript.past ≠ [])
    (hl : lock → ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) :
    answerC mem lock ρ μ (.abort c) w =
      pure (.disclosed (w.own a).streams a.own.2, { w with runs := w.runs.set c { a with wait := none } }) := by
  simp only [answerC, ha]
  rw [if_pos ⟨hw, ht, hp, hl⟩]

def s0 : Party G3 := ⟨0, by decide⟩
def s1' : Party G3 := ⟨1, by decide⟩
def s2 : Party G3 := ⟨2, by decide⟩

def guess (k0 k2 : Party G3 → PairStreams × PairStreams) : Moulin.Fp := (nth ((k2 s1').2 .online) 0).1 - (nth ((k0 s1').1 .online) 0).1

theorem pad_guess (T : Table G3) :
    (padOver s1' univ (fun j => (T s1' j, T j s1')) .online 0).1 =
      guess (fun j => (T s0 j, T j s0)) (fun j => (T s2 j, T j s2)) := by
  have hs : (univ : Finset (Party G3)).erase s1' = {s0, s2} := by decide
  simp only [padOver, if_pos (mem_univ _), hs, guess]
  rw [Finset.sum_pair (by decide)]
  simp only [show ¬ (s1' < s0) from by decide, show s1' < s2 from by decide, if_false, if_true]
  simp only [Pi.add_apply, Pi.neg_apply, Prod.fst_add, Prod.fst_neg]
  ring
end MoulinMajority.Ablation.Game

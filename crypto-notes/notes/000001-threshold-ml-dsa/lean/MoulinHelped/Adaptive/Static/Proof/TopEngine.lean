-- Counterpart under static corruption: `MoulinHelped.Proof.TopEngine`.
import MoulinHelped.Adaptive.Static.Model.Steps
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {m : Type → Type} [Monad m]

theorem mode'_zero (ρ : Task G → Plan) (U : Above G) (aim aim' : Aim G) : mode' ρ U false aim 0 = mode' ρ U false aim' 0 := by
  unfold mode'
  congr 1
  funext w a κ
  simp

def PassGood (w : World G) (a : PrepRun G) (κ : PrepResult G) : Prop :=
  w.Seen ∧ (∃ c, w.runs[c]? = some a ∧ w.Fine Task.plan c a) ∧ a.result = some κ

theorem first_eq (programs : ProgramLaws) (hG : G.Ok) (U : Above G) (k : ℕ) {w : World G} {a : PrepRun G} {κ : PrepResult G}
    (h : PassGood w a κ) : (mode' Task.plan U true (·.redraw Task.plan) k).firstCommit w a κ =
      (mode' Task.plan U true World.ideal k).firstCommit w a κ := by
  obtain ⟨hs, ⟨c, hc, hf⟩, hk⟩ := h
  simp only [mode']
  by_cases hd : w.Sound Task.plan a.transcript
  · simp only [hd, not_true_eq_false, and_false, if_false, programs G w hG hs c a κ hc hf hk hd]
  · simp only [hd, not_false_eq_true, and_self, if_true]

def junkReply : (x : OnlineMove G) → x.Reply
  | .ora (.h _) => default | .ora (.a _) => default | .ora (.tie ..) => default | .look => ([], [], []) | .next .. => .quiet
  | .sign .. => .quiet | .fastSign .. => .quiet | .fastNext .. => .quiet | .peek .. => .other
def passIdMode (T : Table G) (v : ℕ → Pair) (b : Bool) : Mode G Id :=
  ⟨fun _ => T, fun _ _ => v, fun _ _ => b, fun _ _ _ => (0 : Party G → OutputShares), fun _ => .quiet, junkReply⟩

theorem pass_in_id (μ : Mode G Id) (w : World G) (a : PrepRun G) (κ : PrepResult G) :
    ∃ X, (World.commit w μ a κ).2 = { w with committed := X } := by
  unfold World.commit
  cases h : a.transcript.sid with
  | none => exact ⟨w.committed, rfl⟩
  | some I =>
    dsimp only [Option.elim]
    by_cases e : (w.committed.lookup I).isSome
    · rw [if_pos e]; exact ⟨w.committed, rfl⟩
    · rw [if_neg e]; exact ⟨_, rfl⟩

theorem good_of {w : World G} {X} (hs : ({ w with committed := X } : World G).Sane Task.plan) {c : ℕ} {a : PrepRun G}
    {κ : PrepResult G} (hc : w.runs[c]? = some a) (hk : a.result = some κ) : PassGood w a κ := by
  have f := hs.runs c a hc
  exact ⟨hs.seen, ⟨c, hc, ⟨f.task, f.nonce, f.mate, f.sent, f.wait, f.kept, f.length, f.tested, f.early⟩⟩, hk⟩

def PassOk (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) : Prop :=
  ∀ κ, p = .done κ → PassGood { w with runs := w.runs.set c { a with result := κ } } { a with result := κ } κ

theorem settle_eq (μ : Mode G m) (f : World G → PrepRun G → PrepResult G → m (Party G → OutputShares))
    (hf : ∀ w a κ, PassGood w a κ → f w a κ = μ.firstCommit w a κ) {w : World G} {c : ℕ} {a : PrepRun G} {p : PreCommit G (PrepResult G)}
    (h : PassOk w c a p) : World.settle w { μ with firstCommit := f } c a p = World.settle w μ c a p := by
  cases p with
  | done κ => simp only [World.settle, World.commit, hf _ _ _ (h κ rfl)]
  | _ => rfl
end MoulinHelped.Adaptive

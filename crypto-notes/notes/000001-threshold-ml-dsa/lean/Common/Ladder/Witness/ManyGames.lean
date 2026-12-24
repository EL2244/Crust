import Common.Ladder.Proof.ManyKeys
import Common.Ladder.Proof.Forgery
import Common.Ladder.Statement.Plant
/-! # The games with many keys count a win under each key

A game with many keys stands on the left of its bound, so a narrower win would pass each proof. -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Function

/-- A scheme that signs with the bit false and accepts both bits. -/
abbrev both : SigScheme Empty fun _ => Unit :=
  ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure (some false), fun _ _ _ => pure True⟩
/-- A request excuses its message under its own key alone, and in the strong form its own signature alone. An opened key
excuses itself alone. -/
def ManyExcuses : Prop := ∀ (i g : Fin 2) (m : Bytes) (b : Bool),
  eufMany both .closed (G := 2) (fun _ => .ask (.inr (i, [])) fun _ => pure (g, m, b)) = (if g = i ∧ m = [] then 0 else 1) ∧
  (∀ strong, openMany both .closed strong (G := 2) (fun _ => .ask (.inl (.inr (i, []))) fun _ => pure (g, m, b)) =
    if g = i ∧ m = [] ∧ (strong → b = false) then 0 else 1) ∧
  ∀ strong, openMany both .closed strong (G := 2) (fun _ => .ask (.inr i) fun _ => pure (g, m, b)) = if g = i then 0 else 1
/-- The forger that attacks the key at place i alone. -/
def atPlace {W : World} {N : ℕ} (i : Fin N) (B : KeyOnly W) : ManyOnly W N := fun a t => (i, ·) <$> B (a, t i)
/-- On one matrix, a forger that attacks one place wins as often as against one key. -/
def EachPlace : Prop := ∀ (W : World) (N ω : ℕ) (i : Fin N) (B : KeyOnly W),
  (∀ χ, drawnKeys χ ω (atPlace i B) = W.nma true χ ω B) ∧
  uniformKeys ω (atPlace i B) = W.Pr do let a ← W.matrix; toMlwe W true ω B a (← sample (unif _))

theorem pr_ret (a : Prop) : Env.closed.Pr (pure a) = if a then 1 else 0 := by
  rw [pr_eq]; simp only [win_pure, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; split_ifs <;> simp
theorem manyExcuses : ManyExcuses := fun i g m b => by
  refine ⟨(pr_ret _).trans ?_, fun strong => (pr_ret _).trans ?_, fun strong => (pr_ret _).trans ?_⟩
  · by_cases g = i <;> by_cases m = [] <;> simp [*]
  · by_cases g = i <;> by_cases m = [] <;> cases strong <;> cases b <;> simp [*]
  · by_cases g = i <;> cases strong <;> simp [*]
theorem one_place {Q α β : Type} {R : Q → Type} {N : ℕ} (κ : PMF β) (i : Fin N) (f : β → Prog Q R α) :
    Same (sample (each N fun _ => κ) >>= fun v => f (v i)) (sample κ >>= f) :=
  (keys_at i _).trans (Same.right _ fun x => by simp only [update_self]; exact Same.sample_const _ _)
theorem eachPlace : EachPlace := fun W N ω i B => by
  have e (a t) : forgesAny (fun _ => True) ω (atPlace i B) a t = toMlwe W true ω B a (t i) := by
    simp only [forgesAny, atPlace, toMlwe, shown, bind_map_left, and_true, bind_pure, if_true]
  refine ⟨fun χ => ?_, ?_⟩
  · simp only [nma_eq, drawnKeys, e]
    exact (Same.right _ fun a => one_place χ i fun s => toMlwe W true ω B a (image a.2 s)).pr _
  · simp only [uniformKeys, e]
    exact (Same.right _ fun a => one_place _ i (toMlwe W true ω B a)).pr _
end Common.Ladder.Witness

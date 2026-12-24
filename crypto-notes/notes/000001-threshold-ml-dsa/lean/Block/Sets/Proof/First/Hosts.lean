import Block.Proof.First.Hosts
import Block.Sets.Statement
import Block.Sets.Proof.First.Gaps
import Common.Tools.Prog
import Common.Tools.Law
import Common.Tools.Hybrid
/-! # What answers a party's calls in the two games, at a fixed table -/
noncomputable section
namespace Block.Sets.Middle
open Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

variable (g : Table) (Q : Caps) (bad : ℕ → Prop) (i : ℕ)
def realDraw (sid : ℕ) (t : Task) (N : Named) (s : Pair) : Prog Oracle Oracle.Answer ((ℕ → Fetched) × Pair) := do
  pure (deliver bad t N (← sample (totals sid s t)) (← sample (extraLaw sid)), s)
def midAct : (y : Act rounds Val F) → Mid → y.Ans × Board rounds
  | .passes a, ((b, u), B) => if B.leave i = some a ∧ ∃ x ∈ check g bad u b B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0 then
      (True, { B with heads := B.heads ++ [.passes a] }) else (False, B)
  | y, z => z.2.act bad i y
def real : (c : PCall) → Block.Middle.Real → PMF (PAns c × Block.Middle.Real)
  | .inl (.inl z), s => .pure (g z, s)
  | .inl (.inr y), s => (fixed g (prepare Q bad (realDraw bad) toss (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr y, s => .pure ((s.2.act bad i y).1, s.1, (s.2.act bad i y).2)
def mid : (c : PCall) → Mid → PMF (PAns c × Mid)
  | .inl (.inl z), s => .pure (g z, s)
  | .inl (.inr y), s => (fixed g (prepare Q bad (draw bad) toss (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr y, s => .pure ((midAct g bad i y s).1, s.1, (midAct g bad i y s).2)
variable {bad i}
theorem real_step (hon : ¬ bad i) (n x m z) :
    fixed g (((scheme Q).step i n x () m).serve ((scheme Q).link bad i) z) = lawWith (real g Q bad i) (Sets.step i n m x) z := by
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
def liftCall : (y : Oracle ⊕ (scheme Q).Ask) → Prog (Oracle ⊕ (middle g Q).Ask) (Two Oracle.Answer (middle g Q).Ans) (Two Oracle.Answer (scheme Q).Ans y)
  | .inl z => .ask (.inl z) .ret
  | .inr y => .ask (.inr (.inl y)) .ret
theorem mid_step (hon : ¬ bad i) (n x m z) : fixed g (((middle g Q).step i n x () m).serve ((middle g Q).link bad i) z) =
    (lawWith (mid g Q bad i) (Sets.step i n m x) z).map fun r => (((mend g bad i r.2 r.1.1.1, r.1.1.2), r.1.2), r.2) := by
  have e : fixed g ((((scheme Q).step i n x () m).via (liftCall g Q)).serve ((middle g Q).link bad i) z) =
      lawWith (mid g Q bad i) (Sets.step i n m x) z := by
    refine (congrArg (fixed g) ((serve_via ..).trans (serve_via ..))).trans ((fixed_serve ..).trans ?_)
    congr 1; funext c s
    have all : ¬ ∀ j ∈ some i, bad j := fun h => hon (h i rfl)
    obtain ⟨⟨b, u⟩, B⟩ := s
    rcases c with (y | y) | y
    · rfl
    · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans ((fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))))
    · cases y
      case passes a =>
        show PMF.pure (if ¬ (∀ j ∈ some i, bad j) ∧ _ then _ else _) = PMF.pure _
        simp only [midAct, all, not_false_eq_true, true_and, Option.getD_some]
        split_ifs <;> rfl
      all_goals
        show PMF.pure (if ∀ j ∈ some i, bad j then _ else _) = _
        rw [if_neg all]; rfl
  rw [← e]
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans ?_)
  refine congrArg₂ PMF.bind (congrArg (fun f => fixed g (Prog.serve _ (Prog.via f _) _)) (funext fun y => by cases y <;> rfl))
    (funext fun r => ?_)
  obtain ⟨⟨⟨_ | ⟨sid, sd, l⟩, notes⟩, m⟩, ⟨b, u⟩, B⟩ := r <;> rfl

/-! ## Running a party's program -/
section
variable {σ α β : Type} {H : (c : PCall) → σ → PMF (PAns c × σ)} {g}
variable (ho : ∀ z s, H (.inl (.inl z)) s = .pure (g z, s))
include ho
attribute [local irreducible] BlockSigner.ranked BlockSigner.point firstPassing in
theorem law_pick (sid A mu w s) : lawWith H (pick sid (ora <| .hash ·) A mu w) s =
    .pure (Hop.eval g (pick sid (call <| Oracle.hash ·) A mu w), s) := by
  have m {γ : Type} (f : Out → γ) (y) : lawWith H (f <$> ora (.hash y)) s = .pure (f (g (.hash y)), s) := by
    rw [map_eq_pure_bind, law_then (law_ora ho _ _)]; rfl
  unfold pick BlockSigner.pick
  generalize BlockSigner.moved U.D U.R (fileOf sid) A w = p
  split_ifs
  · exact lawWith_ret ..
  rw [law_then (law_each fun _ => m _ _), law_then (law_each fun _ => m _ _), Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each,
    Hop.eval_each]
  simp only [Hop.eval_map, Hop.eval_call]
  have key (ct c c' : Fin 16 → Bytes) (h : c = c') :
      (firstPassing fun j => sampleInBall (g (.hash (c j)))).map (fun j => (⟨BlockSigner.ranked p j, ct j, sampleInBall (g (.hash (c j)))⟩ : Pick)) =
      (firstPassing fun j => sampleInBall (g (.hash (c' j)))).map fun j => ⟨BlockSigner.ranked p j, ct j, sampleInBall (g (.hash (c' j)))⟩ := by
    rw [h]
  rw [key _ (fun j => Hop.eval g (take 48 <$> call (Oracle.hash (BlockSigner.point p mu j)))) _ (funext fun j => Hop.eval_map ..)]
  exact lawWith_ret ..
end
end Block.Sets.Middle

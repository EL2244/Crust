import Gyre.Engine.Proof.Steps
import Common.Tools.Prog
import Common.Tools.Calls
/-! # A move reads the hook at most once, and all else that it does is the same under every hook -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Q Q' σ σ' τ α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two programs that call the engine's oracles alone, in the same way. -/
inductive Both : Act p Q R α → Act p Q' R' α → Prop
  | ret (a : α) : Both (.ret a) (.ret a)
  | ask (x : Ask p) {k : x.Reply → Act p Q R α} {k' : x.Reply → Act p Q' R' α} :
      (∀ r, Both (k r) (k' r)) → Both (.ask (.inr x) k) (.ask (.inr x) k')
theorem Both.bind {c : Act p Q R α} {c' : Act p Q' R' α} (h : Both c c') {f : α → Act p Q R β} {f' : α → Act p Q' R' β}
    (hf : ∀ a, Both (f a) (f' a)) : Both (c >>= f) (c' >>= f') := by
  induction h with
  | ret a => exact hf a
  | ask x _ ih => exact .ask x ih
theorem Both.map {c : Act p Q R α} {c' : Act p Q' R' α} (h : Both c c') (f : α → β) : Both (f <$> c) (f <$> c') :=
  h.bind fun a => .ret (f a)
theorem both_hash (x : HashIn p) : Both (hashG x : Act p Q R _) (hashG x : Act p Q' R' _) := .ask (.inl x) fun r => .ret r
theorem both_pad (x : PadIn p) : Both (padOf x : Act p Q R _) (padOf x : Act p Q' R' _) := .ask (.inr x) fun r => .ret r
theorem both_each {n : ℕ} {f : Fin n → Act p Q R α} {f' : Fin n → Act p Q' R' α} (h : ∀ i, Both (f i) (f' i)) :
    Both (each n f) (each n f') := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .ret _
theorem both_foldlM {ι : Type} {f : α → ι → Act p Q R α} {f' : α → ι → Act p Q' R' α} (h : ∀ a i, Both (f a i) (f' a i))
    (l : List ι) (a : α) : Both (l.foldlM f a) (l.foldlM f' a) := by
  induction l generalizing a with
  | nil => exact .ret _
  | cons i l ih => simp only [List.foldlM_cons]; exact (h a i).bind ih
theorem both_mapM {ι : Type} {f : ι → Act p Q R α} {f' : ι → Act p Q' R' α} (h : ∀ i, Both (f i) (f' i)) (l : List ι) :
    Both (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .ret _
  | cons i l ih => simp only [List.mapM_cons]; exact (h i).bind fun a => ih.bind fun v => .ret _
theorem both_part (sid : Sid p) (V G j v x) : Both (part sid V G j v x : Act p Q R _) (part sid V G j v x : Act p Q' R' _) :=
  both_foldlM (fun _ _ => (both_pad _).map _) _ _

/-- The answers to one move under two hooks. -/
inductive Same (hook : Hook p Q R σ) (hook' : Hook p Q' R' σ') (z : σ) (z' : σ') :
    Act p Q R (List Fq × State p × σ) → Act p Q' R' (List Fq × State p × σ') → Prop
  | ret (v s) : Same hook hook' z z' (.ret (v, s, z)) (.ret (v, s, z'))
  | ask (x : Ask p) {k : x.Reply → _} {k' : x.Reply → _} :
      (∀ r, Same hook hook' z z' (k r) (k' r)) → Same hook hook' z z' (.ask (.inr x) k) (.ask (.inr x) k')
  | give (s sid j V note v) (post : List Fq → State p) : Same hook hook' z z'
      ((fun y => (y.1, post y.1, y.2)) <$> (hook s sid j V note v z).via fun a => call (R := Two R Ask.Reply) (.inl a))
      ((fun y => (y.1, post y.1, y.2)) <$> (hook' s sid j V note v z').via fun a => call (R := Two R' Ask.Reply) (.inl a))
variable {hook : Hook p Q R σ} {hook' : Hook p Q' R' σ'} {z : σ} {z' : σ'}
theorem Both.same {c : Act p Q R α} {c' : Act p Q' R' α} (h : Both c c') (v : α → List Fq) (s : α → State p) :
    Same hook hook' z z' (c >>= fun a => pure (v a, s a, z)) (c' >>= fun a => pure (v a, s a, z')) := by
  induction h with
  | ret a => exact .ret _ _
  | ask x _ ih => exact .ask x ih
theorem same_pure_ite (c : Prop) [Decidable c] (v v' : List Fq) (s s' : State p) :
    Same hook hook' z z' (pure (if c then (v, s, z) else (v', s', z))) (pure (if c then (v, s, z') else (v', s', z'))) := by
  split <;> exact .ret _ _
theorem same_ite (c : Prop) [Decidable c] {a b a' b'} (h : Same hook hook' z z' a a') (h' : Same hook hook' z z' b b') :
    Same hook hook' z z' (if c then a else b) (if c then a' else b') := by split <;> assumption
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
theorem step_same (n x sid mv s) :
    Same hook hook' z z' (step Γ H E hook ω n x sid mv s z) (step Γ H E hook' ω n x sid mv s z') := by
  obtain ⟨j, tk, ms, V, hl, ow⟩ := x
  unfold step
  dsimp only
  generalize node Γ H E ω s sid j V = y
  obtain ⟨c, locked⟩ := y
  cases mv
  case vote => exact .ret _ _
  case disclose => exact same_pure_ite _ _ _ _ _
  case test => exact same_ite _ (.ret _ _) ((both_each fun _ => both_hash _).same _ _)
  case parts n g =>
    refine same_ite _ (.ret _ _) ?_
    cases c <;> try exact .ret _ _
    rcases V with _ | ⟨e, V⟩
    · exact .ret _ _
    cases e <;> try exact .ret _ _
    refine same_ite _ ((both_mapM (fun i => ?_) _).same _ _) (.ret _ _)
    cases g i
    · exact .ret _
    · dsimp only; split
      · exact both_part ..
      · exact .ret _
  case coin =>
    refine same_ite _ (.ret _ _) ?_
    cases c <;> first | exact .ret _ _ | exact (both_hash _).same _ _
  case release =>
    refine same_ite _ (.ret _ _) ?_
    cases c <;> first | exact .ret _ _ | exact same_ite _ (.give s sid j V _ _ fun o => ⟨_, (j, sid, .shares V o) :: s.said, _, _, _⟩) (.ret _ _)
  all_goals
    refine same_ite _ (.ret _ _) ?_
    cases c <;> exact .ret _ _
theorem answer_same (mv s) :
    Same hook hook' z z' (answer Γ H E hook ω mv (s, z)) (answer Γ H E hook' ω mv (s, z')) := by
  cases mv
  case hash => exact (both_hash _).same _ _
  case pad => exact same_ite _ ((both_pad _).same _ _) (.ret _ _)
  case start => exact .ret _ _
  case deal n M =>
    unfold answer
    dsimp only
    generalize s.procs[(Move.deal n M).proc]? = o
    cases o
    · exact .ret _ _
    · exact same_ite _ ((both_hash _).same _ _) (.ret _ _)
  all_goals
    unfold answer
    dsimp only
    generalize s.procs[Move.proc _]? = o
    rcases o with _ | x
    · exact .ret _ _
    · dsimp only
      cases x.members
      · exact .ret _ _
      · rw [Option.elim_some, Option.elim_some]; exact step_same ..
end Gyre.Engine

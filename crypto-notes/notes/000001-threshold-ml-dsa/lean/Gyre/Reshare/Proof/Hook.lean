import Gyre.Reshare.Proof.Defs
import Gyre.Engine.Proof.Join
import Common.Tools.Prog
import Common.Tools.Calls
/-! # A move reads the hook at most once, and all else that it does is the same under every hook -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext gyre opensOf Valid liftHost up_lift
  aside_serve aside_map Within via_mapM within_mapM ahead padded ahead_law askOnline run run_bind run_map run_pure run_sample
  run_serve_abs accepts_eq Opens ask_law)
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
section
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
  case test => exact same_ite _ (.ret _ _) ((both_each fun _ => by split; exacts [both_hash _, .ret _]).same _ _)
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
    cases c <;> try exact .ret _ _
    · exact same_ite _ (.give s sid j V _ _ fun o => ⟨_, (j, sid, .shares V o) :: s.said, _, _, _⟩) (.ret _ _)
    · dsimp only
      split
      · exact .ret _ _
      · exact same_ite _ (.give s sid j V _ _ fun o => ⟨_, (j, sid, .shares V o) :: s.said, _, _, _⟩) (.ret _ _)
  all_goals
    refine same_ite _ (.ret _ _) ?_
    cases c <;> exact .ret _ _
theorem answer_same (mv s) :
    Same hook hook' z z' (answer Γ H E hook ω mv (s, z)) (answer Γ H E hook' ω mv (s, z')) := by
  cases mv
  case hash => exact (both_hash _).same _ _
  case pad => exact same_ite _ ((both_pad _).same _ _) (.ret _ _)
  case start => exact .ret _ _
  case receive j sid V J v =>
    unfold answer
    dsimp only
    cases sid.1.kind <;> try exact .ret _ _
    dsimp only
    split
    · generalize pick _ _ _ = o
      cases o <;> exact .ret _ _
    · exact .ret _ _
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
end
variable (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (mk : σ → τ → σ')
theorem Same.serve {t : τ} (hh : ∀ s sid j V note v,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook s sid j V note v z).serve k t = hook' s sid j V note v (mk z t))
    {a a'} (h : Same hook hook' z (mk z t) a a') :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> a.serve (liftHost k) t = a' := by
  induction h with
  | ret v s => rfl
  | ask x _ ih => exact congrArg (Prog.ask (R := Two R' Ask.Reply) (Sum.inr x)) (funext ih)
  | give s sid j V note v post => rw [serve_map, up_lift, ← hh]; simp only [via_map, Functor.map_map]
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
/-- The game under a hook whose calls `k` serves is the game under the joined hook. -/
theorem game_serve (hh : ∀ s sid j V note v z t,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook s sid j V note v z).serve k t = hook' s sid j V note v (mk z t))
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s z t) :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).serve k t =
      aside Ask.law (𝒜.serve (answer Γ H E hook' ω) (s, mk z t)) := by
  rw [aside_serve, ← aside_map, serve_serve_pair, Functor.map_map]
  refine congrArg _ (serve_abs (fun u : (State p × σ) × τ => (u.1.1, mk u.1.2 u.2)) (fun x u => ?_) 𝒜 ((s, z), t))
  rw [Functor.map_map]
  exact (answer_same Γ H E ω x u.1.1).serve k mk fun _ _ _ _ _ _ => hh ..

/-! ## Counting the hook's calls -/
theorem Same.within {I : σ → ℕ → Prop} {m} (hz : I z m)
    (hh : ∀ s sid j V note v, Within (fun _ => true) (hook s sid j V note v z) m fun y n => I y.2 n) {a a'}
    (h : Same hook hook z z a a') : Within Sum.isLeft a m fun y n => I y.2.2 n := by
  induction h with
  | ret v s => exact hz
  | ask x _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give s sid j V note v post => exact (hh s sid j V note v).up.bind fun _ _ h => h
theorem game_calls {I : σ → ℕ → Prop}
    (hh : ∀ s sid j V note v z m, I z m → Within (fun _ => true) (hook s sid j V note v z) m fun y n => I y.2 n)
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).Calls (fun _ => true) m := by
  have h := (Within.serve (o := Sum.isLeft) (h := answer Γ H E hook ω) (I := fun u n => I u.2 n)
    (fun x u m hu => (answer_same Γ H E ω x u.1).within hu fun _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ hu) 𝒜 (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := fun _ => true) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
end Gyre.Reshare

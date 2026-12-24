import Gyre.Adaptive.Proof.Defs
import Gyre.Engine.Proof.Join
/-! # The middle game is the online game of the reduction -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {Q Q' σ σ' τ α T : Type} {R : Q → Type} {R' : Q' → Type}

/-- The answers to one move under two hooks. -/
inductive Same (hook : Inner p → Hook p Q R σ) (hook' : Inner p → Hook p Q' R' σ') (z : σ) (z' : σ') :
    Act p Q R (List Fq × T × σ) → Act p Q' R' (List Fq × T × σ') → Prop
  | ret (v s) : Same hook hook' z z' (.ret (v, s, z)) (.ret (v, s, z'))
  | ask (x : Ask p) {k : x.Reply → _} {k' : x.Reply → _} :
      (∀ r, Same hook hook' z z' (k r) (k' r)) → Same hook hook' z z' (.ask (.inr x) k) (.ask (.inr x) k')
  | give (u s sid j V note v) (post : List Fq → T) : Same hook hook' z z'
      ((fun y => (y.1, post y.1, y.2)) <$> (hook u s sid j V note v z).via fun a => call (R := Two R Ask.Reply) (.inl a))
      ((fun y => (y.1, post y.1, y.2)) <$> (hook' u s sid j V note v z').via fun a => call (R := Two R' Ask.Reply) (.inl a))
variable {hook : Inner p → Hook p Q R σ} {hook' : Inner p → Hook p Q' R' σ'} {z : σ} {z' : σ'}
theorem both_same {c : Act p Q R α} {c' : Act p Q' R' α} (h : Both c c') (v : α → List Fq) (s : α → T) :
    Same hook hook' z z' ((fun a => (v a, s a, z)) <$> c) ((fun a => (v a, s a, z')) <$> c') := by
  induction h with
  | ret a => exact .ret _ _
  | ask x _ ih => exact .ask x ih
theorem extra_up (e : PadIn p → Fq) (c : Prog Q R α) :
    withExtra e (c.via fun a => call (R := Two R Ask.Reply) (.inl a)) = c.via fun a => call (R := Two R Ask.Reply) (.inl a) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Two R Ask.Reply) (.inl x)) (funext ih)
theorem same_run {u : Inner p} {a a'} (h : Engine.Same (hook u) (hook' u) z z' a a') :
    Same hook hook' z z' ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra a)
      ((fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra a') := by
  induction h with
  | ret v s => exact .ret _ _
  | ask x _ ih => rcases x with x | x; exacts [.ask (.inl x) ih, .ask (.inr x) fun r => ih _]
  | give s sid j V note v post =>
    have e {Q σ : Type} {R : Q → Type} (c : Prog Q R (List Fq × σ)) : (fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra
        ((fun y => (y.1, post y.1, y.2)) <$> c.via fun a => call (R := Two R Ask.Reply) (.inl a)) =
        (fun y => (y.1, (post y.1, u), y.2)) <$> c.via fun a => call (R := Two R Ask.Reply) (.inl a) := by
      rw [withExtra, via_map, ← withExtra, extra_up, Functor.map_map]
    rw [e, e]
    exact .give u s sid j V note v fun o => (post o, u)
theorem both_ite (c : Prop) [Decidable c] {a b : Act p Q R α} {a' b' : Act p Q' R' α} (h : Both a a') (h' : Both b b') :
    Both (if c then a else b) (if c then a' else b') := by split <;> assumption
theorem both_deal (u n x M) (s : State p) : Both (deal u n x M s : Act p Q R _) (deal u n x M s : Act p Q' R' _) :=
  both_ite _ ((both_hash _).bind fun _ => .ret _) (.ret _)
theorem both_test (u n x D h) (s : State p) : Both (test u n x D h s : Act p Q R _) (test u n x D h s : Act p Q' R' _) := by
  unfold test
  cases x.members
  · exact .ret _
  · exact both_ite _ (.ret _) ((both_each fun _ => both_hash _).bind fun _ => .ret _)
theorem same_ite' (c : Prop) [Decidable c] {a b : Act p Q R (List Fq × T × σ)} {a' b'} (h : Same hook hook' z z' a a')
    (h' : Same hook hook' z z' b b') : Same hook hook' z z' (if c then a else b) (if c then a' else b') := by split <;> assumption
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) {fix : Party p → State p → Inner p → σ → State p × Inner p}
  {fix' : Party p → State p → Inner p → σ' → State p × Inner p}
theorem answer_same (hf : ∀ j s u, fix j s u z = fix' j s u z') (mv) (y : State p × Inner p) :
    Same hook hook' z z' (answer Γ H E hook fix mv (y, z)) (answer Γ H E hook' fix' mv (y, z')) := by
  obtain ⟨s, u⟩ := y
  have run (mv) := same_run (hook := hook) (hook' := hook') (z := z) (z' := z') (u := u) (Engine.answer_same Γ H E u.coins mv s)
  cases mv with
  | fall j => simp only [answer, hf]; split <;> exact .ret _ _
  | say j sid y => exact .ret _ _
  | old mv =>
    cases mv
    case hash => exact run _
    case pad => exact same_ite' _ (both_same (both_pad _) _ _) (run _)
    case start => exact same_ite' _ (.ret _ _) (run _)
    all_goals
      simp only [answer]
      generalize s.procs[Engine.Move.proc _]? = o
      rcases o with _ | x
      · exact .ret _ _
      · exact same_ite' _ (.ret _ _) (by first | exact both_same (both_deal ..) _ _ | exact both_same (both_test ..) _ _ | exact run _)
variable (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (mk : σ → τ → σ')
omit Γ H E in
theorem Same.serve {z : σ} {t : τ} (hh : ∀ u s sid j V note v,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook u s sid j V note v z).serve k t = hook' u s sid j V note v (mk z t))
    {a : Act p Q R (List Fq × T × σ)} {a'} (h : Same hook hook' z (mk z t) a a') :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> a.serve (liftHost k) t = a' := by
  induction h with
  | ret v s => rfl
  | ask x _ ih => exact congrArg (Prog.ask (R := Two R' Ask.Reply) (Sum.inr x)) (funext ih)
  | give u s sid j V note v post => rw [serve_map, up_lift, ← hh]; simp only [via_map, Functor.map_map]
/-- The game under a hook whose calls `k` serves is the game under the joined hook. -/
theorem game_serve (hh : ∀ u s sid j V note v z t,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook u s sid j V note v z).serve k t = hook' u s sid j V note v (mk z t))
    (hf : ∀ j s u z t, fix j s u z = fix' j s u (mk z t)) (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s z t) :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> (aside Ask.law (𝒜.serve (answer Γ H E hook fix) (s, z))).serve k t =
      aside Ask.law (𝒜.serve (answer Γ H E hook' fix') (s, mk z t)) := by
  rw [aside_serve, ← aside_map, serve_serve_pair, Functor.map_map]
  refine congrArg _ (serve_abs (fun u : ((State p × Inner p) × σ) × τ => (u.1.1, mk u.1.2 u.2)) (fun x u => ?_) 𝒜 ((s, z), t))
  rw [Functor.map_map]
  exact (answer_same Γ H E (fun _ _ _ => hf ..) x u.1.1).serve k mk fun _ _ _ _ _ _ _ => hh ..
omit Γ H E in
theorem Same.within {I : σ → ℕ → Prop} {z m} (hz : I z m)
    (hh : ∀ u s sid j V note v, Within (fun _ => true) (hook u s sid j V note v z) m fun y n => I y.2 n)
    {a a' : Act p Q R (List Fq × T × σ)} (h : Same hook hook z z a a') : Within Sum.isLeft a m fun y n => I y.2.2 n := by
  induction h with
  | ret v s => exact hz
  | ask x _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give u s sid j V note v post => exact (hh u s sid j V note v).up.bind fun _ _ h => h
theorem game_calls {I : σ → ℕ → Prop}
    (hh : ∀ u s sid j V note v z m, I z m → Within (fun _ => true) (hook u s sid j V note v z) m fun y n => I y.2 n)
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒜.serve (answer Γ H E hook fix) (s, z))).Calls (fun _ => true) m := by
  have h := (Within.serve (o := Sum.isLeft) (h := answer Γ H E hook fix) (I := fun u n => I u.2 n)
    (fun x u m hu => (answer_same Γ H E (fun _ _ _ => rfl) x u.1).within hu fun _ _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ _ hu) 𝒜
    (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := fun _ => true) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial

variable (g N : ℕ)
/-- The engine under the planted hook, with each attempt as an open call. -/
def core (𝒜 : Adversary p) (rho : Rho) (t : Vec 6 Fq) (ω : Coins p) : Prog (List Fq × Bytes) (fun _ => List (List Fq))
    ((Name p × Bytes × Sig) × (State p × Inner p) × Cache p × ℕ) :=
  aside Ask.law (𝒜.serve (answer Γ H E (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call)
    (mend Γ H E g rho t)) ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), [], 0))
theorem planted_via (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (u : Inner p) (s sid j V note v z) :
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call u s sid j V note v z).via f =
      planted Γ H E g N rho t f u s sid j V note v z := by
  simp only [planted, via_ite, via_bind, via_pure, via_map, via_mapM]
theorem core_via (𝒜 : Adversary p) (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    (core Γ H E g N 𝒜 rho t ω).via f = aside Ask.law (𝒜.serve (answer Γ H E (planted Γ H E g N rho t f) (mend Γ H E g rho t))
      ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), [], 0)) := by
  rw [← game_serve Γ H E (fun x (u : Unit) => (·, u) <$> f x) (fun z _ => z) (fun u s sid j V note v z _ => by
    rw [serve_still, Functor.map_map, planted_via]; exact id_map _) (fun _ _ _ _ _ => rfl) 𝒜 _ _ (), serve_still, Functor.map_map]
  exact (id_map _).symm
theorem core_calls (𝒜 : Adversary p) (rho t) (ω : Coins p) : (core Γ H E g N 𝒜 rho t ω).Calls (fun _ => true) N := by
  refine game_calls Γ H E (I := fun z m => N ≤ z.2 + m) (fun u s sid j V note v z m hz => ?_) 𝒜 _ (by simp)
  simp only [planted]
  split
  · exact hz
  · split
    · exact hz
    · rename_i h
      have h' : note.length ≤ m := by have := not_lt.1 fun x => h (.inr (.inr x)); omega
      rw [bind_map_left]
      refine (within_mapM note h').bind fun a n hn => ?_
      show N ≤ z.2 + note.length + n
      omega
variable {Γ}
theorem middle_eq (G : Γ.Good) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) :
    middle G H E g N 𝒜 ω k δ = (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)) <$>
      (core Γ H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).serve
        (ahead (fun x d => opensOf G H E k x d) Prod.snd (padded G.inh.some δ)) (0, []) :=
  (game_serve Γ H E _ Prod.mk (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) 𝒜 _ _ _).symm
theorem toOnline_eq (𝒜 : Adversary p) (pk : Online.Key) : toOnline H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> (core gyre H E g N 𝒜 pk.1.1 pk.2 ω).via askOnline := by
  simp only [core_via]
  rfl
theorem starts (𝒜 : Adversary p) : Online.Starts (.plain H E) (toOnline H E g N 𝒜) N := fun pk => by
  rw [toOnline_eq]
  intro ω
  refine Prog.Calls.map ?_
  rw [← one_mul N]
  exact Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call _).map) (by rw [one_mul]; exact core_calls ..)

/-- With one key and one set of coins. -/
theorem keyed (G : gyre.Good) (hG : Opens G) (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    letI := G.fin; letI := G.inh
    ((unif (Fin N → G.Draw)).bind fun δ => run (middle G H E g N 𝒜 ω k δ >>= fun y =>
      pure (Forged H E k y.1 y.2.2))) =
    run (((·.1.2) <$> (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).via askOnline).serve
      (Reduce.host H (k.2.2, E k.2.2) k.key) [] >>= fun r =>
        Reduce.last H false (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) r.1 r.2) := by
  let _ := G.fin; let _ := G.inh
  have h1 := ahead_law (fun x d => opensOf G H E k x d) Prod.snd G.inh.some
    (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) [] (core_calls gyre H E g N ..) (j := 0) (N := N) (by omega)
  have h2 := run_serve_abs (List.map Prod.fst) (ask_law H E G hG k) (core gyre H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) []
  have h3 := congrArg (PMF.bind · fun y => PMF.pure
    (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1.2.1 y.1.1.2.2 ∧ y.1.1.2.1 ∉ y.2)) (h1.trans h2.symm)
  simp only [run_map, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h3
  simp only [middle_eq, Forged, serve_map, serve_via, Engine.run_bind, run_map, Engine.run_pure, PMF.bind_map, Function.comp_def, Reduce.last,
    accepts_eq, PMF.pure_bind, Bool.false_eq_true, if_false]
  exact h3
theorem middle_online (G : gyre.Good) (hG : Opens G) (𝒜 : Adversary p) :
    middleWins G H E g N 𝒜 = (World.plain H E).Pr (Online.game _ false (toOnline H E g N 𝒜)) := by
  let _ := G.fin; let _ := G.inh
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [Reduce.online_eq, Engine.run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Reduce.unif_key, Engine.run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [Engine.run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toOnline_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, Engine.run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N G hG 𝒜 (a, b, rho) ω)
end Gyre.Adaptive

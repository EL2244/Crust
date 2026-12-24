import Gyre.Engine.Proof.Ahead
import Gyre.Circuit.Proof.Reduce
/-! # The middle game is the online game of the reduction -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Q : Type} {R : Q → Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)

/-- The engine under the planted hook, with each attempt as an open call. -/
def core (𝒜 : Adversary p) (rho : Rho) (t : Vec 6 Fq) (ω : Coins p) : Prog (List Fq × Bytes) (fun _ => List (List Fq))
    ((Name p × Bytes × Sig) × State p × List (Sid p × View p × List Fq) × ℕ) :=
  aside Ask.law (𝒜.serve (answer Γ H E (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call ω) ω)
    (⟨[], [], [], [], []⟩, [], 0))
theorem via_mapM {X Y : Type} (f : X → Prog Q R Y) (l : List X) :
    (l.mapM (call (R := fun _ => Y))).via f = l.mapM f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, via_bind, via_call, via_pure, ih]
theorem planted_via (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) (s sid j V note v z) :
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N rho t call ω s sid j V note v z).via f =
      planted Γ H E g N rho t f ω s sid j V note v z := by
  obtain ⟨task, M⟩ := sid
  cases task
  · rfl
  · simp only [planted, via_ite, via_bind, via_pure, via_map, via_mapM]
theorem core_via (𝒜 : Adversary p) (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    (core Γ H E g N 𝒜 rho t ω).via f =
      aside Ask.law (𝒜.serve (answer Γ H E (planted Γ H E g N rho t f ω) ω) (⟨[], [], [], [], []⟩, [], 0)) := by
  rw [← game_serve (fun x (u : Unit) => (·, u) <$> f x) (fun z _ => z) Γ H E ω (fun s sid j V note v z u => by
    rw [serve_still, Functor.map_map, planted_via]; exact id_map _) 𝒜 _ _ (), serve_still, Functor.map_map]
  exact (id_map _).symm
theorem within_mapM {X Y : Type} (l : List X) {m : ℕ} (h : l.length ≤ m) :
    Within (fun _ => true) (l.mapM (call (R := fun _ => Y))) m fun _ n => n + l.length = m := by
  induction l generalizing m with
  | nil => exact rfl
  | cons x l ih =>
    simp only [List.mapM_cons, List.length_cons] at h ⊢
    refine ⟨show 1 ≤ m by omega, fun r => (ih (m := m - 1) (by omega)).bind fun a n hn => ?_⟩
    show n + (l.length + 1) = m
    omega
theorem core_calls (𝒜 : Adversary p) (rho t) (ω : Coins p) : (core Γ H E g N 𝒜 rho t ω).Calls (fun _ => true) N := by
  refine game_calls Γ H E ω (I := fun z m => N ≤ z.2 + m) (fun s sid j V note v z m hz => ?_) 𝒜 _ (by simp)
  obtain ⟨task, M⟩ := sid
  cases task
  · exact hz
  · simp only [planted]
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
  (game_serve _ Prod.mk Γ H E ω (fun _ _ _ _ _ _ _ _ => rfl) 𝒜 _ _ _).symm

/-- How the reduction asks for an attempt. -/
def askOnline (x : List Fq × Bytes) : Prog (Empty ⊕ Online.Ask) (Two (fun _ : Empty => Unit) fun _ => Online.Shown) (List (List Fq)) :=
  let d : Vec 6 Fq := fun k => x.1.getD k 0
  openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))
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

theorem run_serve_abs {X Y α σ τ : Type} (abs : σ → τ) {h : X → σ → Prog Empty (fun _ => Unit) (Y × σ)}
    {h' : X → τ → Prog Empty (fun _ => Unit) (Y × τ)}
    (e : ∀ x s, (run (h x s)).map (fun r => (r.1, abs r.2)) = run (h' x (abs s))) (c : Prog X (fun _ => Y) α) (s : σ) :
    (run (c.serve h s)).map (fun r => (r.1, abs r.2)) = run (c.serve h' (abs s)) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => simp only [serve_pure, run_pure, PMF.pure_map]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, run_bind, PMF.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, run_bind, PMF.map_bind, ih, ← e, PMF.bind_map, Function.comp_def]
theorem accepts_eq (a : Rho × Mat) (t m s) :
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) m s = pure (Valid H a t m s) := by
  obtain ⟨V, e⟩ : ∃ V, accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) m s = pure V := ⟨_, rfl⟩
  have e' : Valid H a t m s ↔ Env.closed.Pr (pure V : Prog Empty (fun _ => Unit) Prop) = 1 := by rw [← e]; rfl
  rw [e, e', Env.Pr, Env.law_pure]
  by_cases h : V <;> simp [h, PMF.pure_apply]
/-- The draws of `G` open what the draws of the Gyre circuit open. -/
def Opens (G : gyre.Good) : Prop := letI := G.fin; letI := G.inh; ∀ H E (k : KeyDraw) (x : List Fq × Bytes),
  (unif G.Draw).map (opensOf G H E k x) = (unif Draw).map fun δ => openings (fun i => x.1.getD i 0)
    (outcome H (E k.2.2) k.key (fun i => x.1.getD i 0)
      (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) δ).1
theorem ask_law (G : gyre.Good) (hG : Opens G) (k : KeyDraw) (x : List Fq × Bytes) (log : Online.Log) :
    letI := G.fin; letI := G.inh
    (run ((askOnline x).serve (Reduce.host H (k.2.2, E k.2.2) k.key) log)).map (fun r => (r.1, r.2.map Prod.fst)) =
      run (atCall (fun x d => opensOf G H E k x d) Prod.snd (unif G.Draw) x (log.map Prod.fst)) := by
  let _ := G.fin; let _ := G.inh
  have e : (askOnline x).serve (Reduce.host H (k.2.2, E k.2.2) k.key) log =
      (Online.attempt (LowerBounds.Exact.fixedHash H) (E k.2.2) k.key (fun i => x.1.getD i 0)
        (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) >>= fun y =>
        pure (y.1, (x.2, y.2) :: log)) >>= fun y => pure (openings (fun i => x.1.getD i 0) y.1, y.2) := rfl
  have h := congrArg (PMF.map fun o => (o, x.2 :: log.map Prod.fst)) (hG H E k x)
  rw [e, run_bind, run_bind, atCall, run_map, run_sample, show run (Online.attempt _ _ _ _ _) = _ from attempt_law ..]
  rw [PMF.map_comp, PMF.map_comp] at h
  refine Eq.trans ?_ h.symm
  simp only [run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, List.map_cons]
  rfl
/-- With one key and one set of coins. -/
theorem keyed (G : gyre.Good) (hG : Opens G) (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    letI := G.fin; letI := G.inh
    ((unif (Fin N → G.Draw)).bind fun δ => run (middle G H E g N 𝒜 ω k δ >>= fun y =>
      pure (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2))) =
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
  simp only [middle_eq, serve_map, serve_via, run_bind, run_map, run_pure, PMF.bind_map, Function.comp_def, Reduce.last,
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
  rw [Reduce.online_eq, run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Reduce.unif_key, run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toOnline_eq, serve_seq, serve_sample, bind_map_left, bind_assoc, run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N G hG 𝒜 (a, b, rho) ω)
end Gyre.Engine

import Gyre.Engine.Proof.SchemeWatch
/-! # The watched middle game is the online game, and the chance of luck -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Gyre.Circuit Classical Finset Luck
open scoped ENNReal
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

section Serve
variable {Q Q' σ σ' τ α : Type} {R : Q → Type} {R' : Q' → Type} {hook : Hook p Q R σ} {hook' : Hook p Q' R' σ'}
theorem watch_serve (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (mk : σ → τ → σ') (ω : Coins p) (hh : ∀ s sid j V note v z t,
      (fun y => (y.1.1, mk y.1.2 y.2)) <$> (hook s sid j V note v z).serve k t = hook' s sid j V note v (mk z t))
    (𝒲 : Prog (Option (Move p)) (fun _ => Seen p) α) (s z t) :
    (fun y => (y.1.1, y.1.2.1, mk y.1.2.2 y.2)) <$> (aside Ask.law (𝒲.serve (watch E H hook ω) (s, z))).serve k t =
      aside Ask.law (𝒲.serve (watch E H hook' ω) (s, mk z t)) := by
  rw [aside_serve, ← aside_map, serve_serve_pair, Functor.map_map]
  refine congrArg _ (serve_abs (fun u : (State p × σ) × τ => (u.1.1, mk u.1.2 u.2)) (fun x u => ?_) 𝒲 ((s, z), t))
  rw [Functor.map_map]
  cases x with
  | none => rfl
  | some x =>
    have := (answer_same gyre H E ω (hook := hook) (hook' := hook') (z := u.1.2) (z' := mk u.1.2 u.2) x u.1.1).serve k mk
      fun _ _ _ _ _ _ => hh ..
    simp only [watch, serve_map, Functor.map_map]
    rw [← this, Functor.map_map]
theorem watch_calls (ω : Coins p) {I : σ → ℕ → Prop}
    (hh : ∀ s sid j V note v z m, I z m → Within (fun _ => true) (hook s sid j V note v z) m fun y n => I y.2 n)
    (𝒲 : Prog (Option (Move p)) (fun _ => Seen p) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒲.serve (watch E H hook ω) (s, z))).Calls (fun _ => true) m := by
  have h := (Within.serve (o := Sum.isLeft) (h := watch E H hook ω) (I := fun u n => I u.2 n)
    (fun x u m hu => by
      cases x with
      | none => exact hu
      | some x => exact ((answer_same gyre H E ω x u.1).within hu fun _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ hu).bind fun _ _ h => h)
    𝒲 (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := fun _ => true) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
end Serve

variable (g N : ℕ)
def coreW (𝒲 : Watcher p) (rho : Rho) (t : Vec 6 Fq) (ω : Coins p) : Prog (List Fq × Bytes) (fun _ => List (List Fq))
    ((Bytes × Sig) × State p × List (Sid p × View p × List Fq) × ℕ) :=
  aside Ask.law (𝒲.serve (watch E H (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) gyre H E g N rho t call ω) ω)
    (start, [], 0))
theorem coreW_via {Q : Type} {R : Q → Type} (𝒲 : Watcher p) (rho t) (f : List Fq × Bytes → Prog Q R (List (List Fq))) (ω : Coins p) :
    (coreW H E g N 𝒲 rho t ω).via f = aside Ask.law (𝒲.serve (watch E H (planted gyre H E g N rho t f ω) ω) (start, [], 0)) := by
  rw [← watch_serve H E (fun x (u : Unit) => (·, u) <$> f x) (fun z _ => z) ω (fun s sid j V note v z u => by
    rw [serve_still, Functor.map_map, planted_via]; exact id_map _) 𝒲 _ _ (), serve_still, Functor.map_map]
  exact (id_map _).symm
theorem coreW_calls (𝒲 : Watcher p) (rho t) (ω : Coins p) : (coreW H E g N 𝒲 rho t ω).Calls (fun _ => true) N := by
  refine watch_calls H E ω (I := fun z m => N ≤ z.2 + m) (fun s sid j V note v z m hz => ?_) 𝒲 _ (by simp)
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
theorem middleW_eq (𝒲 : Watcher p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → gyreGood.Draw) :
    middleW H E g N 𝒲 ω k δ = (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)) <$>
      (coreW H E g N 𝒲 k.2.2 (image (E k.2.2) k.key) ω).serve
        (ahead (fun x d => opensOf gyreGood H E k x d) Prod.snd (padded gyreGood.inh.some δ)) (0, []) :=
  (watch_serve H E _ Prod.mk ω (fun _ _ _ _ _ _ _ _ => rfl) 𝒲 _ _ _).symm
/-- The forger of the online game around a watcher. -/
def onlineW (𝒲 : Watcher p) : Online.Forger (.plain H E) := fun pk =>
  sample (unif (Coins p)) >>= fun ω => (·.1) <$> (coreW H E g N 𝒲 pk.1.1 pk.2 ω).via askOnline
theorem onlineW_eq (𝒲 : Watcher p) (pk : Online.Key) : onlineW H E g N 𝒲 pk = (sample (unif (Coins p)) >>= fun ω =>
    (·.1) <$> (coreW H E g N 𝒲 pk.1.1 pk.2 ω).via askOnline :
      Prog (Empty ⊕ Online.Ask) (Two (fun _ : Empty => Unit) fun _ => Online.Shown) (Bytes × Sig)) := rfl
theorem startsW (𝒲 : Watcher p) : Online.Starts (.plain H E) (onlineW H E g N 𝒲) N := fun pk ω => by
  refine Prog.Calls.map ?_
  rw [← one_mul N]
  exact Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call _).map) (by rw [one_mul]; exact coreW_calls ..)
theorem opens_gyre : Opens gyreGood := opens_of gyreGood (.refl _) fun _ _ _ => rfl
theorem keyedW (𝒲 : Watcher p) (k : KeyDraw) (ω : Coins p) :
    letI := gyreGood.fin; letI := gyreGood.inh
    ((unif (Fin N → gyreGood.Draw)).bind fun δ => run (middleW H E g N 𝒲 ω k δ >>= fun y =>
      pure (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1 y.1.2 ∧ y.1.1 ∉ y.2.2.2.2))) =
    run (((·.1) <$> (coreW H E g N 𝒲 k.2.2 (image (E k.2.2) k.key) ω).via askOnline).serve
      (Reduce.host H (k.2.2, E k.2.2) k.key) [] >>= fun r =>
        Reduce.last H false (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) r.1 r.2) := by
  let _ := gyreGood.fin; let _ := gyreGood.inh
  have h1 := ahead_law (fun x d => opensOf gyreGood H E k x d) Prod.snd gyreGood.inh.some
    (coreW H E g N 𝒲 k.2.2 (image (E k.2.2) k.key) ω) [] (coreW_calls H E g N ..) (j := 0) (N := N) (by omega)
  have h2 := run_serve_abs (List.map Prod.fst) (ask_law H E gyreGood opens_gyre k) (coreW H E g N 𝒲 k.2.2 (image (E k.2.2) k.key) ω) []
  have h3 := congrArg (PMF.bind · fun y => PMF.pure
    (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1.1 y.1.1.2 ∧ y.1.1.1 ∉ y.2)) (h1.trans h2.symm)
  simp only [run_map, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h3
  simp only [middleW_eq, serve_map, serve_via, Engine.run_bind, run_map, Engine.run_pure, PMF.bind_map, Function.comp_def, Reduce.last,
    accepts_eq, PMF.pure_bind, Bool.false_eq_true, if_false]
  exact h3
theorem middleW_online (𝒲 : Watcher p) :
    middleWinsW H E g N 𝒲 = .ofReal ((World.plain H E).Pr (Online.game _ false (onlineW H E g N 𝒲))) := by
  let _ := gyreGood.fin; let _ := gyreGood.inh
  have e : middleWinsW H E g N 𝒲 = run (do
      let x ← sample (unif (Coins p × KeyDraw × (Fin N → gyreGood.Draw)))
      let y ← middleW H E g N 𝒲 x.1 x.2.1 x.2.2
      pure (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.1 y.1.2 ∧ y.1.1 ∉ y.2.2.2.2)) True := by
    rw [← mean_ind_true, Engine.run_bind, run_sample, mean_bind, middleWinsW]
    refine mean_congr _ fun x _ => ?_
    rw [Engine.run_bind, mean_bind]
    exact mean_congr _ fun y _ => by rw [Engine.run_pure, mean_pure]
  rw [e]
  refine Eq.trans (congrArg (fun l : PMF Prop => l True) (?_ : run _ = run (Online.game (.plain H E) false (onlineW H E g N 𝒲))))
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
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
  rw [onlineW_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, Engine.run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyedW H E g N 𝒲 (a, b, rho) ω)

/-! ## Luck -/
abbrev isHashW : Option (Move p) → Bool | some x => isHash x | none => false
abbrev drivesW : Option (Move p) → Bool | some x => drives x | none => false
abbrev hostW (ω : Coins p) : Option (Move p) → State p × Unit → Code (HashIn p) (PadIn p) (Ext Fq) Fq (Seen p × State p × Unit) :=
  watch E H plainHook ω
theorem luckW (hp : p.Ok) {α : Type} (𝒲 : Prog (Option (Move p)) (fun _ => Seen p) α) {qG a : ℕ} (hq : 𝒲.Calls isHashW qG)
    (ha : 𝒲.Calls drivesW a) (ω : Coins p) :
    mean (Env.closed.law (realW H E 𝒲 ω)) (fun y => Common.ind (Lucky gyre H E ω y.2.1)) ≤ .ofReal ((qG + p.N * a) * luck p) := by
  have rule := (counted.2.1 _ _ _ isHashW 𝒲 qG 1 (p.N * a) (luck p) hq.law).2.2.1
  have logged : ∀ x s l, Logged s l → Paths (isHashW x) (hostW H E ω x s) l fun r l' => Logged r.2 l' := by
    rintro (_ | x) s l hs
    · exact hs
    · exact paths_map.2 (host_logged gyre H E ω x s l hs)
  have fits {b c : Search.Call (PadIn p) (HashIn p) → Bool} (hb : ∀ x, b (.ask x) = true) (hc : ∀ z, c (.other z) = false) :
      (Luck.relay isHashW (hostW H E ω) (start, ())).Fits isHashW b c 𝒲 1 (p.N * a) := by
    refine fits_of_own _ (fun x s hx => ?_) (own_of (d := drivesW) (fun x s hx => ?_) 𝒲 _ a _ ha.law le_rfl)
    · obtain ⟨x, rfl⟩ : ∃ y, x = some (.hash y) := by
        rcases x with _ | x
        · cases hx
        · cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inl (.ask x)) fun r => .ret (List.ofFn r, blank s.1), ⟨hb x, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · show ((hostW H E ω x s).via (carry (isHashW x))).Calls _ _
      rw [hx, ← one_mul (p.N * _)]
      refine Prog.Calls.via (o := toHash) ?_ ?_
      · rintro (e | y | z)
        exacts [e.elim, ⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨(congrArg Bool.toNat (hc z)).le, fun _ => trivial⟩]
      · rcases x with _ | x
        · trivial
        · exact (host_calls gyre H E ω x s hx).map
  have := (bad_le Ask.law isHashW (hostW H E ω) (start, ()) (rare gyre H E ω) (Inv := Logged) (bad := fun s => Lucky gyre H E ω s.1)
    logged (lucky_logged gyre H E ω) (fun _ h => by cases h) 𝒲).trans
    (rule Unit _ _ _ _ (target Ask.law (rare gyre H E ω)) (fun _ => .ofReal (luck p)) (fun _ => Luck.relay isHashW (hostW H E ω) _)
      (fun _ x => ⟨trivial, rare_le gyre H E coinFew hp ω x⟩) (by simp [target]) fun _ => fits (fun _ => rfl) fun _ => rfl)
  rw [Env.law_map, ← mean_ind_true, mean_map] at this
  simpa [realW] using this
/-- The bound for a watcher. -/
theorem watched (hp : p.Ok) (𝒲 : Watcher p) (NG N : ℕ) {qG a : ℕ} (hq : 𝒲.Calls isHashW qG) (ha : 𝒲.Calls drivesW a) :
    (mean (unif (Coins p)) fun ω => mean (Env.closed.law (realW H E 𝒲 ω)) fun y => Common.ind (Beaten H E NG N y)) ≤
      .ofReal (∑ g ∈ range NG, (World.plain H E).Pr (Online.game _ false (onlineW H E g N 𝒲)) + (qG + p.N * a) * luck p) := by
  have h0 : 0 ≤ ((qG : ℝ) + p.N * a) * luck p := mul_nonneg (by positivity) (luck_nonneg p)
  have hm : ∀ g, 0 ≤ (World.plain H E).Pr (Online.game _ false (onlineW H E g N 𝒲)) := fun g => Env.pr_nonneg _ _
  rw [ENNReal.ofReal_add (sum_nonneg fun g _ => hm g) h0, ENNReal.ofReal_sum_of_nonneg fun g _ => hm g]
  refine (beaten_le hp 𝒲 NG N).trans (add_le_add (le_of_eq (sum_congr rfl fun g _ => middleW_online H E g N 𝒲)) ?_)
  exact mean_le _ fun ω _ => luckW H E hp 𝒲 hq ha ω
end Gyre.Engine.Scheme

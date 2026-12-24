import ExactSeeds.SlotBatch.Proof.Joined.SignsRunKept
/-! # Through the reduction, the honest run is the honest run on shares -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.TheRun
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Proof (Trial)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_map leaves_mono leaves_all challenges_eq)
open scoped ENNReal

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_each {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {φ : β → α} {w : σ} : ∀ (n : ℕ) (f : Fin n → Prog Q R α)
    (f' : Fin n → Prog Q' R' β), (∀ i, (f i).serve g w = (fun a => (φ a, w)) <$> f' i) →
      (each n f).serve g w = (fun v => (φ ∘ v, w)) <$> each n f'
  | 0, _, _, _ => congrArg (fun v : Fin 0 → α => (pure (v, w) : Prog Q' R' _)) (funext fun i => i.elim0)
  | n + 1, f, f', e => by
    simp only [each_succ, serve_seq, e, serve_each n _ _ fun i => e i.succ, serve_pure, map_bind, bind_map_left, map_pure,
      Fin.comp_cons]
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {k k' : α → Prog Q R β} (hp : Leaves P p) (e : ∀ a, P a → k a = k' a) :
    p >>= k = p >>= k' := by
  induction p with
  | ret a => exact e a hp
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask c f ih => exact congrArg (Prog.ask c) (funext fun b => ih b (hp b))
theorem leaves_each : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (P : Fin n → α → Prop), (∀ i, Leaves (P i) (f i)) →
    Leaves (fun v => ∀ i, P i (v i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, _, P, h => leaves_bind (h 0) fun _ a => leaves_bind (leaves_each n _ (fun i => P i.succ) fun i => h i.succ)
      fun _ b i => Fin.cases a b i
/-- A private oracle over no calls is the oracle. -/
theorem law_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (t : Tab V × Env.closed.σ) :
    (lawWith (under Env.closed.answer (keeps (Z := Empty) (V := fun _ => Unit) ν))
      (p.via fun z => call (R := Two (fun _ : Empty => Unit) V) (Sum.inr z)) t).map (fun r => (r.1, r.2.1)) = lawWith (ro ν) p t.1 := by
  refine (congrArg _ (lawWith_via _ p t)).trans (lawWith_abs Prod.fst (fun z u => ?_) p t)
  obtain ⟨T, _⟩ := u
  erw [lawWith_call]
  rcases e : T z with _ | v
  · simp only [under, keeps, e, ro_none _ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, keeps, e, ro_some _ e, lawWith_pure, PMF.pure_map]
end Tools

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires} {k : Clerk J h a.2}
variable (J h H E cap a s hid known points) in
/-- The game with ideal batches, with what a coordinator would name for corrupt parties. -/
abbrev trial (f : G.Fits C k') : Trial := ⟨⟨H, Γ, G, rule J h, C, cap, k', a, s, f⟩, E, hid, known, points⟩

theorem mean_below (f : G.Fits C k') {α : Type} (P : G.Caller (rule J h) (.plain H E) α) (x : Ideal J h) (T : Tape G)
    (φ : α × Ideal J h × Tape G × Unit → ℝ≥0∞) : mean (lawWith (below J h H E C cap a s hid) P (x, T, ())) φ =
      mean (lawWith (trial J h H E cap a s hid known points f).play P (x, T)) fun r => φ (r.1, r.2.1, r.2.2, ()) := by
  let Y := trial J h H E cap a s hid known points f
  let g (z : G.Hash) := call (R := Two (World.plain H E).R Engine.Hash.Ans) (Sum.inr z)
  have e (c u) : Engine.front (fun y : (World.plain H E).Q => call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl y)) g
      (fun x => ((World.plain H E).hash x).via fun y => call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl y))
      (a, image a.2 s) (Engine.parties (rule J h) C cap (fun x => ((World.plain H E).hash x).via fun y =>
        call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl y)) a s hid) c u = (Y.acts c u).via g := by
    rw [Trial.acts, SlotRuns.Proof.Hop.via_front]
    congr 1
    · exact funext fun y => Empty.elim y
    · unfold SlotRuns.Proof.Hop.sideVia Trial.side Engine.parties
      dsimp only
      congr 1
      funext y x
      exact (SlotRuns.Proof.Hop.via_memory g C cap (fun y => pure (H y)) a s y x).symm
  rw [← lawWith_abs (h := below J h H E C cap a s hid) (h' := Y.play) (fun u => (u.1, u.2.1)) (fun c u => ?_) P (x, T, ()), mean_map]
  refine (congrArg (fun p => ((lawWith _ p u.2).map _).map _) (e c u.1)).trans ?_
  refine .trans ?_ (congrArg (PMF.map _) (law_keeps G.uniform (Y.acts c u.1) u.2))
  refine (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans ?_))
  rfl

theorem serve_toAll {P : Finset G.H} (apart : Disjoint P C) {y : G.H → (J a.2).Ask} {y' : G.H → G.Ask (rule J h)}
    (e : ∀ j ∈ P, clerk (.plain H E) (.inr (y j)) k = (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (y' j)) :
    (toAll P y).serve (clerk (.plain H E)) k = (fun v => (Answer.of (J a.2) ∘ v, k)) <$> Engine.toAll H E C P y' :=
  serve_each _ _ _ fun j => by
    by_cases c : j ∈ P
    · rw [if_pos c, if_pos (mem_sdiff.2 ⟨c, disjoint_left.1 apart c⟩)]
      exact (serve_call _ _ _).trans (e j c)
    · rw [if_neg c, if_neg fun d => c (mem_sdiff.1 d).1]
      rfl
theorem leaves_toAll {ρ : Rule} (P : Finset G.H) (y : G.H → G.Ask ρ) :
    Leaves (fun v => ∀ j, j ∉ P → v j = .refused) (Engine.toAll H E C P y) :=
  leaves_each _ _ (fun j (o : G.Answer ρ) => j ∉ P → o = .refused) fun j => by
    split_ifs with c
    · exact leaves_all (fun _ d => absurd (mem_sdiff.1 c).1 d) _
    · exact fun _ => rfl
theorem gather_eq {J : Setup Γ G} {ρ : Rule} {pk} {u : G.Sight} (apart : Disjoint u.req.O C) (v : G.H → G.Answer ρ) :
    gather pk u (Answer.of J ∘ v) = Engine.gather C pk known points u v := by
  have one j (c : j ∈ u.req.O) : (match (Answer.of J ∘ v) j with | .sent y => y | _ => 0 : G.Sent) =
      Engine.heard C pk known points u v j := by
    rw [Engine.heard, if_neg (disjoint_left.1 apart c), comp]
    rcases v j with _ | _ | x | _ | _ | _
    case plain => cases x <;> rfl
    all_goals rfl
  have sum := sum_congr rfl one
  refine Prod.ext (funext₂ fun b y => ?_) (congrArg (·.2.1) sum)
  cases y with
  | plain c y =>
    exact if_congr Iff.rfl (congrArg _ (sum_congr rfl fun j c => congrArg _ (congrFun₂ (congrArg (·.2.2) (one j c)) _ _)))
      (congrFun (congrArg (·.1 b) sum) _)
  | _ => exact congrFun (congrArg (·.1 b) sum) _
theorem serve_steps (pk : Online.Key) : ∀ (left : ℕ) (u : G.Sight) y, Disjoint u.req.O C →
    (steps (J := J a.2) H pk left u y).serve (clerk (.plain H E)) k =
      (fun p => (p.1, k)) <$> Engine.rounds (ρ := rule J h) H E C pk known points 0 left u y
  | 0, _, _, _ => rfl
  | left + 1, u, y, apart => by
    rw [steps, Engine.rounds]
    cases e : u.step pk.2
    case stop => rfl
    case release => rfl
    all_goals
      dsimp only
      rw [serve_seq, serve_toAll (y' := fun v => .reply v 0 y.1 (if u.check pk.2 = none then none else some (y.2 v))) apart
        fun _ _ => rfl, bind_map_left, map_bind]
      refine bind_congr_leaves (leaves_toAll _ _) fun o out => ?_
      rw [challenges_eq Γ pk (fun _ => rfl), challenges_eq Γ pk (fun _ => rfl), pure_bind, pure_bind, serve_seq, map_bind]
      erw [serve_call]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      rw [gather_eq (pk := pk) (known := known) (points := points) (u := u.next pk.2 y.1 _ z) apart]
      exact serve_steps pk left _ _ apart

/-- The run through the reduction, for a memory `d` that names the batch by the digest `g` and holds its attempts. -/
theorem serve_run (f : G.Fits C k') (x : (J a.2).Session) (g) (apart : Disjoint x.O C) (sub : x.S ⊆ x.O) {d : G.Mem (rule J h)}
    (tag : ∀ i, d.tag (0, i) = ((J a.2).digest g, (i : ZMod (2 ^ 16))))
    (reqs : ∀ i : ℕ, (d.reqs[0]?).bind (·.attempts[i]?) = x.y.r.attempts[i]?)
    (mine : ∀ j ∈ x.O, own (k.books j) (d.naming (x.part na ng) x.plan) = some (x.part na ng) ∧ k.number j 0 = 0 ∧
      Admits (k.local j) (x.part na ng) x.plan) :
    (x.runPart H (a, image a.2 s) na ng g).serve (clerk (.plain H E)) k = (·, k) <$> (Engine.toAll H E C x.O (.start · (x.part na ng) x.plan) >>= fun o =>
      if ∃ j ∈ x.O, Answer.of (J a.2) (o j) = .refused then pure none else
        Prod.fst <$> rest (trial J h H E cap a s hid known points f) (x.part na ng) 0 d x.plan o) := by
  let m : G.Mem noRule := { Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some ((J a.2).digest g) }
  have named : m.naming (x.part na ng) x.plan = d.naming (x.part na ng) x.plan := by
    simp only [Engine.Mem.naming, Session.part, List.map_map, comp_def, tag]; rfl
  have first (z) : m.first (x.part na ng) x.plan z = d.first (x.part na ng) x.plan z := by
    unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : (x.part na ng).attempts[b]? with _ | y
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, tag, reqs]; rfl
  unfold Session.runPart
  dsimp only
  rw [serve_seq, named, serve_toAll (y' := (.start · (x.part na ng) x.plan)) apart fun j hj => ?_, bind_map_left, map_bind]
  · refine bind_congr_leaves (leaves_toAll _ _) fun o out => ?_
    dsimp only [comp]
    split_ifs with c ap
    · rfl
    all_goals
      rw [serve_seq, rest, map_bind, map_bind]
      erw [serve_call]
      refine (bind_map_left _ _ _).trans (congrArg _ (funext fun z => ?_))
      dsimp only
      rw [first]
    · rw [if_pos ⟨ap, rfl⟩, serve_seq, serve_toAll (y' := fun v => .approved v 0 (∑ j ∈ x.S.erase v, if j ∈ C then
        known.mac (d.first (x.part na ng) x.plan z).g j v else macOf (o j) v)) apart fun v _ => ?_, bind_map_left, map_bind, map_bind]
      · refine bind_congr_leaves (leaves_toAll _ _) fun o' out' => ?_
        rw [gather_eq (pk := (a, image a.2 s)) (known := known) (points := points) (u := d.first (x.part na ng) x.plan z) apart,
          serve_steps (known := known) (points := points) _ _ _ _ apart, Functor.map_map]
      · refine congrArg (fun y => (fun o => (Answer.of (J a.2) o, k)) <$> ask J h (.plain H E) (.approved v 0 y))
          (sum_congr rfl fun j hj => ?_)
        rw [if_neg (disjoint_left.1 apart (sub (mem_of_mem_erase hj)))]
        rcases o j with _ | _ | y | _ | _ | _
        case plain => cases y <;> rfl
        all_goals rfl
    · rw [if_neg fun c => ap c.1, pure_bind, pure_bind]
      erw [gather_eq (pk := (a, image a.2 s)) (known := known) (points := points) (u := d.first (x.part na ng) x.plan z) apart]
      rw [serve_steps (known := known) (points := points) _ _ _ _ apart, Functor.map_map]
  · simp only [clerk, (mine j hj).1, Option.elim_some]
    rw [if_pos (show Admits (k.local j) (x.part na ng) (d.naming (x.part na ng) x.plan).plan from (mine j hj).2.2)]
    simp only [Session.part, List.map_map, comp_def, (mine j hj).2.1]
    rfl
end ExactSeeds.SlotBatch.Joined.Proof.TheRun

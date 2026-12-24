import Sylvanite.Proof.Math.Uc.QMixTwoDefs
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Quantum.Local
import Sylvanite.Proof.Math.Final.Basic
/-! The wrapper is its bookkeeping around the programs that it runs. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model Inside
open Sylvanite.Comp hiding pure
variable {Q Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {S : Scheme Q R Leak} (st : Start S)

/-- The wrapper's state from the books and the programmed entries. -/
def shJoin (b : ShBooks S) (P : Log Q R) : (Inside.mk' S st).State :=
  ⟨b.live, b.labels, b.held, b.sessions, b.loads, b.starts, b.valid, b.rejected, P, [], b.early, b.asked⟩

abbrev ShParts (S : Scheme Q R Leak) := S.Servers × S.Clients

/-- A program of the wrapper and one of the shell that do the same. -/
def ShTwin (P : Log Q R)
    (c : Comp ((Op R M ⊕ Q) ⊕ Call (None Q)) (SumR (SumR OpR R) (Call.Ans R Leak)) (β × (Inside.mk' S st).State))
    (d : Shell S M (β × ShBooks S)) : Prop :=
  ∀ σ : ShParts S, c.sim (serveStep (parties S ⊤)) σ =
    (fun o => ((o.1.1, shJoin st o.1.2 o.2.1), o.2.2)) <$> d.sim (patched Job.isOut (work S st)) (P, σ)

theorem sim_look (made) (P : Log Q R) (c : Comp Q R β) :
    c.sim ((Inside.mk' S st).look made P) [] = (·, []) <$> onPatch P c := by
  have e : ∀ q, (Inside.mk' S st).look made P q [] = (·, []) <$> (P.get q).elim (ask q) pure := fun q => by
    unfold Inside.look; cases P.get q <;> rfl
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih =>
    simp only [onPatch] at ih
    simp only [sim_query, e, onPatch, subst_query, map_def, bind_assoc', pure_bind', ih]

theorem sim_alone (c : Comp Q R β) (σ : ShParts S) :
    Comp.sim (serveStep (M := M) (parties (free := None Q) S ⊤))
      (alone (M := qrom R M) (RG := Call.Ans R Leak) (hon c)) σ = (·, σ) <$> liftR c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih => exact congrArg (Comp.query _) (funext ih)

theorem sim_run (made) (c : Comp Q R β) (b : ShBooks S) (P σ) :
    Comp.sim (serveStep (M := M) (parties (free := None Q) S ⊤))
      ((Inside.mk' S st).run (M := M) made c (shJoin st b P)) σ =
      (fun a => ((a, shJoin st b P), σ)) <$> liftR (onPatch P c) := by
  unfold Inside.run
  erw [sim_map, sim_alone, sim_look]
  simp only [liftR, subst_map, Functor.map_map]
  rfl

theorem sim_out (q : Call (None Q)) (σ : ShParts S) :
    Comp.sim (serveStep (M := M) (parties S ⊤)) (Inside.out (M := M) (Leak := Leak) q) σ =
      liftR (parties S ⊤ q σ) := sim_ask ..

theorem sim_job (g : Job Q S.CK S.St) (s) :
    (job (M := M) g).sim (patched Job.isOut (work S st)) s = patched Job.isOut (work S st) (.inr g) s :=
  sim_ask ..

theorem onPatch_map {γ} (P : Log Q R) (f : β → γ) (c : Comp Q R β) :
    onPatch P (f <$> c) = f <$> onPatch P c := subst_map ..

theorem job_out (q : Call (None Q)) (P σ) :
    (job (M := M) (.out q)).sim (patched Job.isOut (work S st)) (P, σ) =
      (fun o => (o.1, P, o.2)) <$> liftR (parties S ⊤ q σ) := by
  rw [sim_job]
  simp only [patched, Job.isOut, work, if_true, liftR, subst_map, Functor.map_map]
  rfl

variable {st} {P : Log Q R}

theorem ShTwin.out (q : Call (None Q)) {f' : q.Ans R Leak → β × (Inside.mk' S st).State}
    {f : q.Ans R Leak → β × ShBooks S} (h : ∀ r, f' r = ((f r).1, shJoin st (f r).2 P)) :
    ShTwin (M := M) st P (f' <$> Inside.out (M := M) q) (f <$> job (.out q)) := fun σ => by
  erw [sim_map, sim_map, sim_out, job_out]
  simp only [Functor.map_map, h]

theorem ShTwin.run {γ} (made) (c : Comp Q R γ) (g : Job Q S.CK S.St) (φ : γ → g.Ans R Leak)
    (ψ : γ → Log Q R) (hg : g.isOut = false)
    (e : ∀ σ, work S st g σ = (fun a => ((φ a, σ), ψ a)) <$> c) (b : ShBooks S) {k k'}
    (h : ∀ a, ShTwin (β := β) (M := M) st (ψ a ++ P) (k (a, shJoin st b P)) (k' (φ a))) :
    ShTwin (M := M) st P (Comp.bind ((Inside.mk' S st).run (M := M) made c (shJoin st b P)) k)
      (Comp.bind (job g) k') := fun σ => by
  refine (sim_bind ..).trans ((congrArg (· >>= _) (sim_run st made c b P σ)).trans ?_)
  refine Eq.trans ?_ (congrArg _ (sim_bind ..)).symm
  rw [sim_job]
  simp only [patched, hg, e, onPatch_map, liftR, subst_map, Functor.map_map,
    Bool.false_eq_true, if_false, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext fun a => h a σ)

theorem ShTwin.map {γ} {c d} (h : ShTwin (β := β) (M := M) st P c d) {f' f}
    (e : ∀ a b P, f' (a, shJoin st b P) = (((f (a, b)).1 : γ), shJoin st (f (a, b)).2 P)) :
    ShTwin st P (f' <$> c) (f <$> d) := fun σ => by
  rw [sim_map, sim_map, h σ]
  simp only [Functor.map_map, e]

theorem twin_pass (l b) : ShTwin (M := M) st P ((Inside.mk' S st).pass l (shJoin st b P)) (shPass l b) :=
  ShTwin.out _ fun _ => rfl

theorem twin_live (b i q d) :
    ShTwin (M := M) st P ((Inside.mk' S st).onLive (shJoin st b P) i q d) (shLive b i q d) := by
  unfold Inside.onLive shLive
  by_cases h : (b.live.getD i none).isSome
  · rw [if_pos h, if_pos (by exact h)]; exact ShTwin.out q fun _ => rfl
  · rw [if_neg h, if_neg (by exact h)]; exact fun _ => rfl

theorem twin_sort (made pk o b) :
    ShTwin (M := M) st P ((Inside.mk' S st).sort made pk o (shJoin st b P)) (shSort made pk o b) := by
  unfold Inside.sort shSort
  rcases o with ⟨l, _ | ck⟩
  · exact fun _ => rfl
  dsimp only
  by_cases h : S.cref ck ∉ refs made
  · rw [if_pos h, if_pos h]; exact fun _ => rfl
  rw [if_neg h, if_neg h]
  by_cases h' : b.live.any (·.any (·.2 = S.cref ck))
  · rw [if_pos h', if_pos (by exact h')]; exact twin_pass _ _
  · rw [if_neg h', if_neg (by exact h')]; exact fun _ => rfl

theorem twin_answer (made lim q b) : ShTwin (M := M) st P
    ((Inside.mk' S st).answer made lim q (shJoin st b P)) (shAnswer made lim q b) := by
  rcases q with ⟨_, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ |
    ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, resp⟩)
  · exact h.elim
  · exact fun _ => rfl
  iterate 5 exact twin_live _ _ _ _
  · exact ShTwin.run made _ (.validate pk ref) id (fun _ => []) rfl (fun _ => rfl) b
      fun o => twin_sort made pk o b
  · simp only [Inside.answer, shAnswer]
    by_cases h : ref ∈ refs made
    · rw [if_pos h, if_pos h]; exact twin_pass _ _
    rw [if_neg h, if_neg h]
    by_cases h' : ref ∉ b.valid
    · rw [if_pos h', if_pos (by exact h')]; exact fun _ => rfl
    rw [if_neg h', if_neg (by exact h')]
    exact ShTwin.run made _ (.stored sh ref) id (fun _ => []) rfl (fun _ => rfl) b fun _ _ => rfl
  · simp only [Inside.answer, shAnswer, show (shJoin st b P).held = b.held from rfl]
    rcases b.held[k]?.join with _ | k' | ck
    · exact fun _ => rfl
    · exact ShTwin.out _ fun _ => rfl
    exact ShTwin.run made _ (.start ck t xs) Prod.fst Prod.snd rfl (fun _ => rfl) b fun _ _ => rfl
  · rcases e : b.sessions[j]?.join with _ | a
    · have e' : (shJoin st b P).sessions[j]?.join = none := e
      simp only [Inside.answer, shAnswer, e, e']
      exact fun _ => rfl
    have e' : (shJoin st b P).sessions[j]?.join = some a := e
    simp only [Inside.answer, shAnswer, e, e', show (shJoin st b P).rejected = b.rejected from rfl]
    split_ifs
    · exact fun _ => rfl
    refine ShTwin.map ?_ (by intros; rfl)
    rcases a with j' | x
    · exact ShTwin.out _ fun _ => rfl
    · exact ShTwin.run made _ (.finish x resp) id (fun _ => []) rfl (fun _ => rfl) b fun _ _ => rfl

/-- The same law against every oracle. -/
def ShEqv {Y γ : Type} {RY : Y → Type} (c c' : Comp Y RY γ) : Prop :=
  ∀ (τ : Type) (g : ∀ y, τ → PMF (RY y × τ)) t, c.run g t = c'.run g t

theorem eqv_step (made lim q b) (σ : ShParts S) :
    ShEqv (((Inside.mk' S st).step (M := M) made lim q (shJoin st b P)).sim (serveStep (parties S ⊤)) σ)
      ((fun o => ((o.1.1, shJoin st o.1.2 o.2.1), o.2.2)) <$>
        (shStep made lim q b).sim (patched Job.isOut (work S st)) (P, σ)) := by
  intro τ g t
  rcases q with ((J | q) | q) | q
  · rfl
  · have e : M.D.toList.filter ((Inside.mk' S st).foreign (refs made)) = [] := by
      simp [Inside.mk']
    simp only [Inside.step, e, readAll]
    erw [sim_bind, run_bind, sim_coin, run_map, run_coin]
    simp only [pure_def, run_pure, PMF.pure_map, PMF.pure_bind, shJoin]
    erw [List.append_nil]
    rfl
  · have := ShTwin.run (M := M) (st := st) (P := P) made (ask q) (.hash q) id (fun _ => []) rfl
      (fun _ => rfl) b (k := Comp.pure) (k' := fun r => .pure (r, b)) (fun _ _ => rfl) σ
    exact congrArg (Comp.run g · t) ((congrArg (Comp.sim _ · σ) (bind_pure' _).symm).trans this)
  · exact congrArg (Comp.run g · t) (twin_answer made lim q b σ)

theorem eqv_sim (made lim)
    (Z : Comp ((Op R M ⊕ Q) ⊕ Call (None Q)) (SumR (SumR OpR R) (Call.Ans R Leak)) α) (b P)
    (σ : ShParts S) :
    ShEqv ((Z.sim ((Inside.mk' S st).step (M := M) made lim) (shJoin st b P)).sim (serveStep (parties S ⊤)) σ)
      ((fun o => ((o.1.1, shJoin st o.1.2 o.2.1), o.2.2)) <$>
        (Z.sim (shStep made lim) b).sim (patched Job.isOut (work S st)) (P, σ)) := by
  intro τ g t
  induction Z generalizing b P σ t with
  | pure a => rfl
  | sample p k ih =>
    simp only [sim_sample, run_map, run_sample, PMF.map_bind] at ih ⊢
    exact congrArg _ (funext fun a => ih a ..)
  | query x k ih =>
    erw [sim_query, sim_query, sim_bind, sim_bind, run_bind, eqv_step]
    simp only [run_map, run_bind, PMF.map_bind, PMF.bind_map, Function.comp_def] at ih ⊢
    exact congrArg _ (funext fun o => ih ..)

variable (st) in
theorem sim_keys (u) (σ : ShParts S) :
    Comp.sim (serveStep (M := M) (parties S ⊤)) (Inside.keys (M := M) (free := None Q) (Leak := Leak) u) σ =
      (fun o => (o.1, o.2.2)) <$> (shKeys u).sim (patched Job.isOut (work S st)) ([], σ) ∧
    (shKeys (M := M) u).sim (patched Job.isOut (work S st)) ([], σ) =
      (fun o => (o.1, [], o.2.2)) <$> (shKeys u).sim (patched Job.isOut (work S st)) ([], σ) := by
  induction u with
  | zero => exact ⟨rfl, rfl⟩
  | succ u ih =>
    simp only [Inside.keys, shKeys]
    constructor
    · erw [sim_bind, sim_bind, ih.1]
      conv_rhs => rw [ih.2]
      simp only [bind_map_left, _root_.map_bind]
      congr 1; funext o
      erw [sim_map, sim_map, sim_out, job_out]
      simp only [Functor.map_map]
    · rw [sim_bind, ih.2]
      simp only [bind_map_left, _root_.map_bind, sim_map, Functor.map_map]
      congr 1; funext o
      erw [job_out]
      simp only [Functor.map_map]

theorem eqv_env (u lim)
    (Z : Comp ((Op R M ⊕ Q) ⊕ Call (None Q)) (SumR (SumR OpR R) (Call.Ans R Leak)) α) (σ : ShParts S) :
    ShEqv ((fun o => (o.1.1, o.1.2.early)) <$>
        Comp.sim (serveStep (M := M) (parties S ⊤)) ((Inside.mk' S st).env (M := M) u lim Z) σ)
      (Prod.fst <$> (shell S u lim Z).sim (patched Job.isOut (work S st)) ([], σ)) := by
  intro τ g t
  have e : Comp.sim (serveStep (M := M) (parties S ⊤)) ((Inside.mk' S st).env (M := M) u lim Z) σ = _ :=
    (sim_bind ..).trans (congrArg (· >>= _) (sim_keys st u σ).1)
  rw [e]
  unfold shell
  rw [sim_bind]
  conv_rhs => rw [(sim_keys st u σ).2]
  simp only [run_map, run_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, sim_map]
  congr 1; funext o
  erw [eqv_sim o.1.1 lim Z {} [] o.1.2.2, run_map]
  simp only [PMF.map_comp]
  rfl

variable (S) in
theorem env_eq_shell (st : Start S) (u lim) (Z : Env (qrom R M) (None Q) Leak α) :
    (real S ⊤ ((Inside.mk' S st).env u lim Z)).map (Prod.map id (·.early)) =
      patchedLaw Job.isOut (work S st) (shell S u lim Z) ({}, {}) := by
  rw [real, Local.serve_eq, patchedLaw, ← Model.run_map']
  erw [Functor.map_map]
  exact congrArg (PMF.bind _) (funext fun t => congrArg _ (eqv_env u lim Z _ _ _ t))

/-! ### Costs -/
section
variable {w : Op R M ⊕ Job Q S.CK S.St → ℕ}
omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem cost_job (g : Job Q S.CK S.St) : (job (M := M) g).Cost w (w (.inr g)) := Cost.ask _

theorem cost_shKeys (u) : (shKeys (S := S) (M := M) u).Cost w (u * w (.inr (.out (.key none)))) := by
  induction u with
  | zero => exact .pure _ _
  | succ u ih => exact (ih.bind fun _ => (cost_job _).map _).mono (by rw [Nat.succ_mul])

theorem cost_shStep (v : (Op R M ⊕ Q) ⊕ Call (None Q) → ℕ) (ho : ∀ o, w (.inl o) ≤ v (.inl (.inl o)))
    (hh : ∀ q, w (.inr (.hash q)) ≤ v (.inl (.inr q)))
    (hg : ∀ q, (∀ src, q ≠ .key src) → w (.inr (.out q)) ≤ v (.inr q))
    (hl : ∀ pk r r', w (.inr (.validate pk r)) + w (.inr (.out (.cli (.load (.full pk r'))))) ≤
      v (.inr (.cli (.load (.full pk r)))))
    (hs : ∀ sh r, w (.inr (.stored sh r)) ≤ v (.inr (.cli (.load (.short sh r)))))
    (ht : ∀ k t xs, (∀ ck, w (.inr (.start ck t xs)) ≤ v (.inr (.cli (.start k t xs)))) ∧
      ∀ k', w (.inr (.out (.cli (.start k' t xs)))) ≤ v (.inr (.cli (.start k t xs))))
    (hf : ∀ j r, (∀ x, w (.inr (.finish x r)) ≤ v (.inr (.cli (.finish j r)))) ∧
      ∀ j', w (.inr (.out (.cli (.finish j' r)))) ≤ v (.inr (.cli (.finish j r))))
    (made lim x) (b : ShBooks S) : (shStep made lim x b).Cost w (v x) := by
  have live : ∀ i q d, (∀ src, q ≠ .key src) → (shLive (M := M) b i q d).Cost w (v (.inr q)) := fun i q d h => by
    unfold shLive; split_ifs
    exacts [((cost_job _).map _).mono (hg q h), .pure _ _]
  rcases x with (o | q) | q
  · exact ((Cost.ask _).map _).mono (ho o)
  · exact ((cost_job _).map _).mono (hh q)
  rcases q with ⟨_, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ |
    ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, resp⟩)
  · exact h.elim
  · exact .pure _ _
  iterate 5 (simp only [shStep, shAnswer]; apply live; rintro _ ⟨⟩)
  · simp only [shStep, shAnswer]
    refine (cost_job _).bind' (m := v (.inr (.cli (.load (.full pk ref)))) - w (.inr (.validate pk ref)))
      (fun o => ?_) (by have := hl pk ref none; omega)
    unfold shSort
    split
    · exact .pure _ _
    split_ifs
    · exact ((cost_job _).map _).mono (Nat.le_sub_of_add_le' (hl ..))
    all_goals exact .pure _ _
  · simp only [shStep, shAnswer]
    split_ifs
    · exact ((cost_job _).map _).mono (hg _ (by rintro _ ⟨⟩))
    · exact ((cost_job _).map _).mono (hs ..)
    · exact .pure _ _
  · simp only [shStep, shAnswer]
    split
    · exact .pure _ _
    · exact ((cost_job _).map _).mono ((ht ..).2 _)
    · exact ((cost_job _).map _).mono ((ht ..).1 _)
  · simp only [shStep, shAnswer]
    split
    · exact .pure _ _
    split_ifs
    · exact .pure _ _
    refine Cost.map ?_ _
    split
    · exact ((cost_job _).map _).mono ((hf ..).2 _)
    · exact ((cost_job _).map _).mono ((hf ..).1 _)
end

variable (S) in
theorem shell_cost {Z : Env (qrom R M) (None Q) Leak α} {qH u' qU qE qV qL qS qF}
    (hZ : Bound Z qH u' qU qE qV qL qS qF) (u lim) (cKey cLoad cBlind cEval cFin cVal : ℕ) :
    (shell S u lim Z).Cost (weight 1 (Job.cost cKey cLoad cBlind cEval cFin cVal))
      (tTwo cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) ∧
    (shell S u lim Z).Cost (weight 0 Job.wStart) qS := by
  constructor
  · have h := Cost.add hZ.hash (Cost.add (Cost.smul cKey hZ.upkeep) (Cost.add (Cost.smul cEval hZ.eval)
      (Cost.add (Cost.smul cVal hZ.value) (Cost.add (Cost.smul (2 * cLoad) hZ.load)
      (Cost.add (Cost.smul cBlind hZ.start) (Cost.smul cFin hZ.finish))))))
    refine ((cost_shKeys u).bind fun made => (Cost.sim (cost_shStep _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ made lim) h _).map _).mono ?_
    · rintro (_ | _) <;> exact le_add_right le_rfl
    · exact fun _ => le_add_right le_rfl
    · rintro (_ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) hq <;> first
        | exact absurd rfl (hq _)
        | (simp [Sum.elim, weight, Job.cost, Cli.wLoad, Cli.wStart, Cli.wFinish] <;> omega)
    iterate 4 (intros; simp [Sum.elim, weight, Job.cost, Cli.wLoad, Cli.wStart, Cli.wFinish] <;> omega)
    simp only [weight, Job.cost, tTwo]; exact le_of_eq (by ring)
  · refine ((cost_shKeys u).bind fun made =>
      (Cost.sim (cost_shStep _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ made lim) hZ.start _).map _).mono ?_
    · rintro (_ | _) <;> exact le_rfl
    all_goals (intros; simp [Sum.elim, weight, Job.wStart, Cli.wStart])

end Sylvanite.Final.Uc

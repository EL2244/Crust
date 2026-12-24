import Sylvanite.Proof.Math.Uc.QMixTwoCl
import Sylvanite.Proof.Math.Protocol.Bytes.Popriv1
import Sylvanite.Proof.Math.Final.LawsCost
/-! From the real Blind to Blind with simulated proofs, with everybody on the programmed oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Privacy Suite Bridge Seeding Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Final.Setting C N) {M : Reg Bytes}
  {α : Type}

/-- The key generation of the servers, which these steps do not look at. -/
class KeyProg (T : Final.Setting C N) where
  gen : Bytes → Comp (TQ C N) (TR C N) (ℕ × Option ((typed T.W (attempts T.W) T.Good).SK × Bytes))
noncomputable instance : KeyProg T := ⟨(typed T.W (attempts T.W) T.Good).keyGen⟩
variable [KeyProg T]

noncomputable abbrev tS : Scheme (TQ C N) (TR C N) ℕ :=
  { typed T.W (attempts T.W) T.Good with keyGen := KeyProg.gen }
noncomputable abbrev lS := (tS T).lower T.β.lower
abbrev Side := ∀ q, T.β.SideR q
variable (C N) in
abbrev ZFn := ∀ q, (C.seeding N).R q
variable (C N) in
abbrev Attempts := (C.suite N).ClientKey → (C.suite N).H.Tag → (Fin P.e → P.F) → (C.suite N).Inputs →
  (Fin P.nMain → P.F) → Comp (AP (C.suite N).cl.R) APR
    (ℕ × Option ((C.suite N).Request × (C.suite N).ClientState))
abbrev BlindT := (tS T).CK → Bytes → List Bytes →
  Comp (TQ C N) (TR C N) (ℕ × Option (Bytes × (tS T).St))

/-- A typed Blind that programs nothing. -/
noncomputable def plainStart (b : BlindT T) : Start (lS T) :=
  fun ck t xs => (·, []) <$> (b ck t xs).subst T.β.lower

noncomputable abbrev allLaw (st : Start (lS T)) (c : Shell (lS T) M α) : PMF α :=
  patchedLaw (fun _ => false) (work (lS T) st) c ({}, {})

theorem patchedLaw_eq {Q G σ : Type} {R : Q → Type} {RG : G → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} (b) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R))
    (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s) : patchedLaw b h c s =
      Sylvanite.out (unif R) (den ask (Prod.fst <$> c.sim (patched b h) ([], s))) [] := qrom_run _

theorem eval_work {b st} (g : Job Bytes (tS T).CK (tS T).St) (s)
    (h : ∀ ck t xs, g = .start ck t xs → st ck t xs = plainStart T b ck t xs) (O) :
    (work (lS T) st g s).eval O = ((workT (tS T) b g s).eval (T.ext O)).map (·, []) := by
  rw [work_eq (tS T) (fun _ => rfl) b st g s h, eval_map, T.eval_subst_lower]

theorem ext_toLocal (H : ZFn C N) (U : Side T) (q) : T.ext (T.β.toLocal.Φ H U) (.inr q) = H q := by
  have := (T.eval_lower (T.β.toLocal.Φ H U) (.inr q)).symm.trans (T.β.eval_read_toLocal H U q)
  have h2 : T.ext (T.β.toLocal.Φ H U) (.inr q) ∈ (PMF.pure (H q)).support := by rw [← this]; simp
  simpa using h2

variable {cKey cLoad cBlind cB cEval cFin cVal B n : ℕ} {Cl : (tS T).ClientSim}
  (hc : (tS T).Costs Cl cKey cLoad cBlind cEval cFin cVal) (hB : cBlind ≤ cB)
  {c : Shell (lS T) M α} (h₁ : c.Cost (weight 1 (Job.cost cKey cLoad cB cEval cFin cVal)) B)
  (h₂ : c.Cost (weight 0 Job.wStart) n)

/-! ### Seeds -/

noncomputable def upT (U : Side T) : ∀ q : TQ C N, Comp (TQ C N) (TR C N) (TR C N q)
  | .inl b => fixC (apart T.β) U (ask b)
  | .inr q => ask (R := TR C N) (.inr q)

theorem subst_upT (U : Side T) {γ} {d : Comp (TQ C N) (TR C N) γ} (h : d.Cost wStr 0) : d.subst (upT T U) = d := by
  induction d with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rcases q with q | q
    · cases h1
    · exact congrArg (Comp.query _) (funext fun r => ih r (h2 r))

noncomputable def seenT (U : Side T) : Seen (RB Bytes Block) (TR C N) M where
  D := ((apart T.β).reg M).D
  Φ H := (apart T.β).Φ H U
  qm q := (apart T.β).query q U
  σ_qm _ _ := rfl

theorem tracksT (U : Side T) (b : BlindT T) : (seenT T (M := M) U).Tracks (work (lS T) (plainStart T b))
    fun g s => reads ((workT (tS T) b g s).subst (upT T U)) := fun g s H => by
  refine Seen.tracks_reads _ H ?_
  rw [eval_work T g s fun _ _ _ _ => rfl, eval_subst_of (H := T.ext _)]
  rintro (b | q)
  · exact eval_fixC ..
  · exact congrArg PMF.pure (ext_toLocal T (fun q => H (.inr q)) U q).symm

include hc hB h₁ h₂
theorem hop_seeds (ht : ∀ ck t xs, ((typed T.W (tapedAttempts T.W) T.Good).blind ck t xs).QBound cB) :
    Close (n * (2 * (C.seeding N).qBlindErr B B)) (allLaw T (plainStart T (tS T).blind) c)
      (allLaw T (plainStart T (typed T.W (tapedAttempts T.W) T.Good).blind) c) := by
  simp only [patchedLaw_eq]
  refine close_of_local (apart T.β) (raises_bridge T.β).law fun U => ?_
  have up : ∀ q, (upT T U q).QBound 1 := by
    rintro (b | q); exacts [cost_fixC _ _ (Cost.ask _), Cost.ask _]
  have co : ∀ {b : BlindT T}, (∀ ck t xs, (b ck t xs).QBound cB) → ∀ g s,
      (reads ((workT (tS T) b g s).subst (upT T U))).QBound (g.cost cKey cLoad cB cEval cFin cVal) :=
    fun hb g s => Cost.subst (fun _ => Cost.ask _) (Cost.subst up (workT_cost _ hc hB hb g s))
  refine (seenT T U).close (rel := (C.seeding N).seeded) (tracksT T U _) (tracksT T U _)
    (co fun _ _ _ => (hc.blind ..).mono hB) (co ht) (fun g s => ?_) h₁ h₂ _
    (fun H => eval_fixC ..) fun H => eval_fixC ..
  rcases g with _ | _ | _ | ⟨ck, t, xs⟩ | _ | (_ | _ | _ | _ | _ | _ | _ | _)
  case start =>
    simp only [workT, Job.wStart, Nat.cast_one, one_mul]
    erw [subst_upT T U (((free_typed ..).blind ..).map _), subst_upT T U (((free_typed ..).blind ..).map _)]
    exact QCC.wl (.of_eq (Quantum.hon_map ..)) ((((taped_attempts T.W).qcc T.W T.Good B ck t xs).map _).wr
      (.of_eq (Quantum.hon_map ..).symm))
  all_goals exact (WE.refl _).qcc

omit hc hB h₁ in
theorem hop_coins : Close (n * (P.blindTries * T.ε))
    (allLaw T (plainStart T (typed T.W (tapedAttempts T.W) T.Good).blind) c)
    (allLaw T (plainStart T (typed T.W (Final.ideal T.W) T.Good).blind) c) := by
  refine Quantum.RC.model (((patched_RC _ (fun g s => ?_) h₂ _).bind (δ := 0) fun _ =>
    Seeds.RC.refl _).mono (add_zero _).le)
  rcases g with _ | _ | _ | ⟨ck, t, xs⟩ | _ | _
  case start =>
    simp only [work, plainStart, Job.wStart, Nat.cast_one, one_mul, map_def]
    refine (((Seeds.RC.subst (ε := P.blindTries * T.ε) ?_ _).bind (δ := 0) fun _ => Seeds.RC.refl _).bind (δ := 0) fun _ =>
      Seeds.RC.refl _).mono (by simp)
    refine Seeds.RC.right _ fun _ => ?_
    simp only [tapedAttempts, Final.ideal]
    rcases partialInv T.W.tag t with _ | t
    · exact Seeds.RC.refl _
    rcases partialInv T.W.inputs xs with _ | xs
    · exact Seeds.RC.refl _
    have := ((blindOn_RC T.faithful ck t xs).subst (C.seeding N).base).bind (δ := 0) (f := fun r =>
      Comp.pure (r.1, r.2.map fun o => (T.W.req o.1, o.2))) fun _ => Seeds.RC.refl _
    rw [add_zero] at this
    exact ((this.subst _).bind (δ := 0) fun _ => Seeds.RC.refl _).mono (add_zero _).le
  all_goals exact Seeds.RC.refl _

/-! ### Proofs -/
omit hc hB h₁ h₂

variable (C N) in
def clEmb : Emb (C.suite N).cl.R (C.seeding N).R where
  dec
    | .inl (.inr (.inl q)) => some ⟨q, .refl _⟩
    | _ => none
  inj := by
    rintro ((q | q | q) | q) ((q' | q' | q') | q') _ _ ⟨⟩ ⟨⟩ e; cases e; rfl

noncomputable def upCl (U : Side T) (H₄ : ZFn C N) : ∀ q : TQ C N, Comp (C.suite N).cl.Q (C.suite N).cl.R (TR C N q)
  | .inl b => fixC (clEmb C N).keep H₄ (fixC T.β.toLocal U (ask b))
  | .inr q => fixC (clEmb C N).keep H₄ (ask q)

noncomputable def seenCl (U : Side T) (H₄ : ZFn C N) : Seen (RB Bytes Block) (C.suite N).cl.R M where
  D := ((clEmb C N).keep.reg (T.β.toLocal.reg M)).D
  Φ H := T.β.toLocal.Φ ((clEmb C N).join H H₄) U
  qm q := (clEmb C N).keep.query (T.β.toLocal.query q U) H₄
  σ_qm _ _ := rfl

/-- The tag value and the points that Blind works on. -/
noncomputable def preV (J : ∀ q, (C.seeding N).R q) (ck : (C.suite N).ClientKey) (t : (C.suite N).H.Tag) (xs : (C.suite N).Inputs) :
    Option ((Fin P.e → P.F) × (Fin P.nMain → P.F)) :=
  ((C.suite N).H.toH (J (.inl (.inl (.ht ck.kid t))))).bind fun h =>
    let x := fun i => (C.suite N).H.toX (J (.inl (.inl (.h1 ck.kid t (xs i)))))
    if ∃ i, x i = 0 then none else some (h, x)

/-- Blind on the client proof's oracle, with the attempts run by `a`. -/
noncomputable def startG (J : ∀ q, (C.seeding N).R q)
    (a : Attempts C N) (ck : (tS T).CK) (info : Bytes)
    (inputs : List Bytes) : Comp (AP (C.suite N).cl.R) APR (ℕ × Option (Bytes × (tS T).St)) :=
  match partialInv T.W.tag info, partialInv T.W.inputs inputs with
  | some t, some xs => (preV J ck t xs).elim (pure (0, none)) fun hx =>
      Prod.map id (Option.map (Prod.map T.W.req some)) <$> a ck t hx.1 xs hx.2
  | _, _ => pure (0, none)

noncomputable def jobG (U : Side T) (H₄ : ZFn C N) (a : Attempts C N) : ∀ g : Job Bytes (tS T).CK (tS T).St, (tS T).Servers × (tS T).Clients →
    Comp (AP (C.suite N).cl.R) APR (g.Ans (RB Bytes Block) ℕ × ((tS T).Servers × (tS T).Clients))
  | .start ck t xs, s => (·, s) <$> startG T H₄ a ck t xs
  | g, s => reads ((workT (tS T) (tS T).blind g s).subst (upCl T U H₄))

theorem eval_upCl (U : Side T) (H₄ : ZFn C N) (H q) : (upCl T U H₄ q).eval H =
    PMF.pure (T.ext (T.β.toLocal.Φ ((clEmb C N).join H H₄) U) q) := by
  rcases q with b | q
  · exact (eval_fixC ..).trans (eval_fixC ..)
  · exact (eval_fixC ..).trans (congrArg PMF.pure (ext_toLocal T _ U q).symm)

theorem tracksCl (U : Side T) (H₄ : ZFn C N) {st : Start (lS T)} {a : Attempts C N}
    (h : ∀ ck t xs H, ((st ck t xs).eval ((seenCl T (M := M) U H₄).Φ H)).map
        (fun o => (o.1, o.2.overlay ((seenCl T (M := M) U H₄).Φ H))) =
      ((startG T H₄ a ck t xs).run tabP H).map fun o => (o.1, (seenCl T (M := M) U H₄).Φ o.2)) :
    (seenCl T (M := M) U H₄).Tracks (work (lS T) st) (jobG T U H₄ a) := fun g s H => by
  rcases g with _ | _ | _ | ⟨ck, t, xs⟩ | _ | _
  case start =>
    have := congrArg (PMF.map fun o => ((o.1, s), o.2)) (h ck t xs H)
    simpa only [work, jobG, eval_map, run_map, PMF.map_comp, comp_def] using this
  all_goals
    refine Seen.tracks_reads _ H ?_
    rw [eval_work T (b := (tS T).blind) _ s (by simp), eval_subst_of _ _ _ (eval_upCl T U H₄ H)]
    rfl

theorem eval_blindN (J : ZFn C N) (ck : (C.suite N).ClientKey) (t xs) :
    ((C.seeding N).lift ((C.suite N).blindN ck t xs)).eval J = (preV J ck t xs).elim (PMF.pure (0, none))
      fun hx => (retryN ((C.suite N).blindAttempt ck t xs hx.1 hx.2) P.blindTries).eval
        fun q => J (.inl (.inr (.inl q))) := by
  simp only [Seeding.eval_lift, preV, Suite.blindN]
  rw [eval_bind, show (Suite.hash (S := C.suite N) (.ht ck.kid t)).eval (induced J) =
    PMF.pure (J (.inl (.inl (.ht ck.kid t)))) from rfl, PMF.pure_bind]
  cases (C.suite N).H.toH (J (.inl (.inl (.ht ck.kid t)))) with
  | none => rfl
  | some h =>
    simp only [eval_bind]
    rw [eval_forFin (v := fun i => (C.suite N).H.toX (J (.inl (.inl (.h1 ck.kid t (xs i)))))) fun i => by
      rw [eval_map]; exact PMF.pure_map .., PMF.pure_bind]
    simp only [Option.bind_some]
    split_ifs
    exacts [rfl, eval_liftCl ..]

theorem eval_oneBlind {X : (C.suite N).cl.Sim} (code : X.Code) (J : ZFn C N) (ck : (C.suite N).ClientKey)
    (t xs) : ((C.seeding N).lift (oneBlind code ck t xs)).eval J =
      (preV J ck t xs).elim (PMF.pure ((0, none), [])) fun hx =>
        ((retryN (oneAttempt code ck t hx.1 xs hx.2) P.blindTries).sim patch []).eval
          fun q => J (.inl (.inr (.inl q))) := by
  simp only [Seeding.eval_lift, preV, oneBlind]
  rw [eval_bind, show (Suite.hash (S := C.suite N) (.ht ck.kid t)).eval (induced J) =
    PMF.pure (J (.inl (.inl (.ht ck.kid t)))) from rfl, PMF.pure_bind]
  cases (C.suite N).H.toH (J (.inl (.inl (.ht ck.kid t)))) with
  | none => rfl
  | some h =>
    simp only [eval_bind]
    rw [eval_forFin (v := fun i => (C.suite N).H.toX (J (.inl (.inl (.h1 ck.kid t (xs i)))))) fun i => by
      rw [eval_map]; exact PMF.pure_map .., PMF.pure_bind]
    simp only [Option.bind_some]
    split_ifs
    exacts [rfl, eval_liftCl ..]

theorem eval_liftR' {γ} (d : (C.seeding N).M γ) (J : ZFn C N) (U : Side T) :
    ((liftR d : Comp (TQ C N) (TR C N) γ).subst T.β.lower).eval (T.β.toLocal.Φ J U) = d.eval J := by
  rw [T.eval_subst_lower]
  exact eval_subst_of (H := J) (T.ext _) (fun q => ask (R := TR C N) (.inr q))
    (fun q => congrArg PMF.pure (ext_toLocal T J U q)) d

theorem join_overlay (E : (C.suite N).cl.L) (H) (H₄ : ZFn C N) :
    (clLog E).overlay ((clEmb C N).join H H₄) = (clEmb C N).join (E.overlay H) H₄ := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨q, r⟩ := e
    rw [clLog, List.map_cons, overlay_cons', overlay_cons', ← clLog, ih]
    funext x
    by_cases e : x = .inl (.inr (.inl q))
    · subst e; simp [Emb.join, clEmb]
    · rw [update_of_ne e]
      rcases x with (x | x | x) | x <;> try rfl
      have : x ≠ q := fun h => e (h ▸ rfl)
      simp [Emb.join, clEmb, update_of_ne this]

theorem run_reads_tab {Q γ : Type} {R : Q → Type} [DecidableEq Q] (k : Comp Q R γ) (H) :
    (reads k).run tabP H = (k.eval H).map (·, H) := by
  rw [← eval_eq_run, reads, run_subst]
  induction k with
  | pure a => rfl
  | query q k ih => simp [Quantum.askP, tabP] at ih ⊢; exact ih _
  | sample p k ih => simp only [run_sample, ih]

variable {X : (C.suite N).cl.Sim} {code : X.Code}

theorem tracks_ideal (U : Side T) (H₄ : ZFn C N) : (seenCl T (M := M) U H₄).Tracks
    (work (lS T) (plainStart T (typed T.W (Final.ideal T.W) T.Good).blind))
    (jobG T U H₄ fun ck t h xs x => reads (retryN ((C.suite N).blindAttempt ck t xs h x) P.blindTries)) := by
  refine tracksCl T U H₄ fun ck t xs H => ?_
  have pv : ∀ t xs, preV ((clEmb C N).join H H₄) ck t xs = preV H₄ ck t xs := fun _ _ => rfl
  simp only [plainStart, typed, Final.ideal, startG, seenCl, subst_bind, subst_coin, eval_map, eval_bind,
    eval_coin, PMF.bind_const, subst_map, eval_liftR']
  rcases partialInv T.W.tag t with _ | t
  · simp [PMF.pure_map]
  rcases partialInv T.W.inputs xs with _ | xs
  · simp [PMF.pure_map]
  simp only [eval_map]
  erw [eval_blindN, pv]
  cases preV H₄ ck t xs with
  | none => simp [PMF.pure_map]
  | some hx =>
    simp only [Option.elim_some, run_map, run_reads_tab, PMF.map_comp]
    congr 1; funext o; rcases o with ⟨_, _ | _⟩ <;> rfl

theorem eval_onStrings {γ} (d : (C.suite N).M (γ × (C.suite N).cl.L)) (H) (H₄ : ZFn C N) (U : Side T) :
    ((onStrings T.β T.β.lower d).eval (T.β.toLocal.Φ ((clEmb C N).join H H₄) U)).map
      (fun o => (o.1, o.2.overlay (T.β.toLocal.Φ ((clEmb C N).join H H₄) U))) =
    (((C.seeding N).lift d).eval ((clEmb C N).join H H₄)).map
      fun o => (o.1, T.β.toLocal.Φ ((clEmb C N).join (o.2.overlay H) H₄) U) := by
  simp only [onStrings, eval_bind, eval_map, eval_liftR', PMF.map_bind]
  rw [PMF.map]
  refine bind_congr_support _ fun o _ => ?_
  obtain ⟨E', e₁, e₂⟩ := eval_lowerLog T.β ((clEmb C N).join H H₄) U (clLog o.2)
  simp only [e₁, PMF.pure_map, comp_def, e₂, join_overlay]

theorem tracks_one (U : Side T) (H₄ : ZFn C N) : (seenCl T (M := M) U H₄).Tracks
    (work (lS T) (one T.W T.Good T.β T.β.lower code fun _ _ => false).start)
    (jobG T U H₄ fun ck t h xs x => retryN (oneAttempt code ck t h xs x) P.blindTries) := by
  refine tracksCl T U H₄ fun (ck : (C.suite N).ClientKey) t xs H => ?_
  have pv : ∀ t xs, preV ((clEmb C N).join H H₄) ck t xs = preV H₄ ck t xs := fun _ _ => rfl
  simp only [one, startG, seenCl]
  rcases partialInv T.W.tag t with _ | t
  · (erw [eval_pure, run_pure, PMF.pure_map, PMF.pure_map]; rfl)
  rcases partialInv T.W.inputs xs with _ | xs
  · (erw [eval_pure, run_pure, PMF.pure_map, PMF.pure_map]; rfl)
  have := congrArg (PMF.map (Prod.map (Prod.map id (Option.map (Prod.map T.W.req some))) id))
    (eval_onStrings T (oneBlind code ck t xs) H H₄ U)
  rw [eval_oneBlind, pv, PMF.map_comp, PMF.map_comp] at this
  erw [eval_map, PMF.map_comp]
  refine Eq.trans this ?_
  clear this
  dsimp only
  cases preV H₄ ck t xs with
  | none => (erw [Option.elim_none, Option.elim_none, run_pure, PMF.pure_map, PMF.pure_map]; rfl)
  | some hx =>
    erw [Option.elim_some, Option.elim_some, run_map, ← run_patch, PMF.map_comp, PMF.map_comp]
    rfl

include hc hB h₁ h₂ in
theorem hop_proofs {cs δ ε₂} (hZ : (simOfCode code).QZK code (fun _ _ _ => True) cs δ) (hS : (C.suite N).ShortWhp ε₂)
    (hcs : T.cp ≤ cs) (hcB : P.blindTries * cs ≤ cB) :
    Close (n * (P.blindTries * (δ (2 * B + cB) + ε₂)))
      (allLaw T (plainStart T (typed T.W (Final.ideal T.W) T.Good).blind) c)
      (allLaw T (one T.W T.Good T.β T.β.lower code fun _ _ => false).start c) := by
  simp only [patchedLaw_eq]
  refine close_of_local T.β.toLocal (by convert T.β.toLocal_law) fun U =>
    close_of_local (clEmb C N).keep (clEmb C N).keep_law fun H₄ => ?_
  have up : ∀ q, (upCl T U H₄ q).QBound 1 := by
    rintro (b | q); exacts [cost_fixC _ _ (cost_fixC _ _ (Cost.ask _)), cost_fixC _ _ (Cost.ask _)]
  have co : ∀ {a : Attempts C N}, (∀ ck t h xs x, Comp.QBound (a ck t h xs x) cB) → ∀ g s,
      (jobG T U H₄ a g s).QBound (g.cost cKey cLoad cB cEval cFin cVal) := by
    intro a ha g s
    rcases g with _ | _ | _ | ⟨ck, t, xs⟩ | _ | _
    case start =>
      refine Cost.map ?_ _
      unfold startG
      split
      · rename_i t xs _ _
        cases preV H₄ ck t xs
        exacts [.pure _ _, (ha ..).map _]
      · exact .pure _ _
    all_goals
      exact Cost.subst (fun _ => Cost.ask _)
        (Cost.subst up (workT_cost _ hc hB (fun _ _ _ => (hc.blind ..).mono hB) _ s))
  refine (seenCl T U H₄).close (rel := all) (tracks_ideal T U H₄) (tracks_one T U H₄)
    (co fun _ _ _ _ _ => Cost.subst (fun _ => Cost.ask _)
      ((retryN_qbound (blindAttempt_qbound T.costCl ..) _).mono ((Nat.mul_le_mul_left _ hcs).trans hcB)))
    (co fun _ _ _ _ _ => (retryN_qbound (oneAttempt_cost (code := code) _ _ hZ.cost ..) _).mono hcB)
    (fun g s => ?_) h₁ h₂ _ (fun H => (eval_fixC ..).trans (eval_fixC ..))
    fun H => (eval_fixC ..).trans (eval_fixC ..)
  rcases g with _ | _ | _ | ⟨ck, t, xs⟩ | _ | _
  case start =>
    simp only [jobG, startG, Job.wStart, Nat.cast_one, one_mul]
    split
    · rename_i t xs _ _
      cases e : preV H₄ ck t xs with
      | none => exact (WE.refl _).qcc
      | some hx =>
        have hh : ∀ b, Neg.nsq (P.short (hx.1 b)) ≤ P.Fh2 := by
          obtain ⟨h, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
          dsimp only at e₂
          split_ifs at e₂
          cases e₂
          exact (C.suite N).H.toH_short _ _ e₁
        have := retry_one (M := regOn M (seenCl T (M := M) U H₄).D) (T := 2 * B + cB) ck t hZ hS hh
          T.costCl hcs xs hx.2 P.blindTries (TL := B) (TK := B) (by omega)
        simp only [Option.elim_some, inGame, subst_map]
        exact (this.map _).map _
    · exact (WE.refl _).qcc
  all_goals exact (WE.refl _).qcc

theorem taped_cost (ck t xs) : ((typed T.W (tapedAttempts T.W) T.Good).blind ck t xs).QBound
    (1 + (P.nMain + P.blindTries * T.cp)) := by
  refine (Cost.coin _ 0).bind' (m := 1 + (P.nMain + P.blindTries * T.cp))
    (fun _ => Cost.map (Cost.liftR ?_) _) (by omega)
  simp only [tapedAttempts]
  split
  swap; · exact .pure _ _
  refine (Cost.coin _ 0).bind' (m := 1 + (P.nMain + P.blindTries * T.cp)) (fun ts => Cost.map
    ((Weigh.lift_cost (a := 1) (b := 1) ?_).mono_weight ?_) _) (by omega)
  swap; · intro q; unfold Weigh.wz; split <;> rfl
  refine .bind (Weigh.hc _) fun r => ?_
  split
  swap; · exact .pure _ _
  refine .bind ((cost_forFin (m := 1) fun i => (Weigh.hc _).map _).mono (mul_one _).le) fun r => ?_
  split_ifs
  · exact .pure _ _
  refine (Weigh.cl_cost (a := 1) (n := P.blindTries * T.cp) ((Weigh.firstSome_cost (m := T.cp) (fun t => ?_) _).2.mono
    (by simp))).mono (by simp)
  unfold Seeding.blindAttempt
  dsimp only
  split
  swap; · exact .pure _ _
  split
  swap; · exact .pure _ _
  refine .bind (m := 0) ((T.faithful.cl .. ▸ T.costCl.prove ..).of_sample _) fun π => ?_
  split
  · split_ifs <;> exact .pure _ _
  · exact .pure _ _

/-- The error of the three steps, for `B` typed queries and `n` sessions. -/
noncomputable def errAll (δ : ℕ → ℝ≥0∞) (ε₂ : ℝ≥0∞) (cB B n : ℕ) : ℝ≥0∞ :=
  n * (2 * (C.seeding N).qBlindErr B B) + n * (P.blindTries * T.ε) +
    n * (P.blindTries * (δ (2 * B + cB) + ε₂))

include hc hB h₁ h₂ in
theorem all_close {cs δ ε₂} (hZ : (simOfCode code).QZK code (fun _ _ _ => True) cs δ) (hS : (C.suite N).ShortWhp ε₂)
    (hcs : T.cp ≤ cs) (hcB : 1 + (P.nMain + P.blindTries * cs) ≤ cB) :
    Close (errAll T δ ε₂ cB B n) (allLaw T (plainStart T (tS T).blind) c)
      (allLaw T (one T.W T.Good T.β T.β.lower code fun _ _ => false).start c) :=
  ((hop_seeds T hc hB h₁ h₂ fun _ _ _ => (taped_cost T ..).mono
    (le_trans (by gcongr) hcB)).trans (hop_coins T h₂)).trans
    (hop_proofs T hc hB h₁ h₂ hZ hS hcs (by omega))

end Sylvanite.Final.Uc

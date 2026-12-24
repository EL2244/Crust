import NunatakCores.Plain.Wire.Proof.Check
import NunatakCores.Plain.Proof.Many
import MoulinCores.Proof.Counts
/-! # The whole run and many keys, in the exact form -/
noncomputable section
namespace NunatakCores.Plain.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores.Wire (Rings Tag Bits Tagged Label Shared shared Links Message Notes Gaps Open Cells lift noted again Fresh Given trueValues total
  shown_lift lift_keep leaves_serve posterior)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {wd : Widths} {down : Fq →+ ZMod R.modulus} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
variable {bad : Γ.Party → R.Keys}
open LowerBounds.Exact (law)
open NunatakCores.Wire (pair mean_pair)

/-- The reduction keeps the rules. -/
theorem relay_runs (ok : Γ.Ok) (x : Move p R) (t : Book p Γ × Notes p R) (s V) (i : Inv wd Q g key t.1 s V) :
    Runs wd Q g key (fun o s V => Inv wd Q g key o.2.1 s V) (relay wd down C' g Q bad key.pub x t) s V := by
  obtain ⟨B, M⟩ := t; obtain ⟨x, N⟩ := x
  rcases call_cases x with ⟨n, a, j, ψ, rfl⟩ | h
  · simp only [relay]
    split
    · split_ifs
      rotate_left 2
      · exact i
      all_goals
        refine (Runs.seq_iff ..).2 ((i.step ok _).mono fun o s V i => ?_)
        obtain ⟨_ | z, B'⟩ := o
        · exact i
      exacts [fun _ => i, i]
    · exact i
  · rw [relay_other h]
    exact (Runs.seq_iff ..).2 ((i.step ok _).mono fun o s V i _ => i)

/-- The host that also shows the book. -/
def shown {σ : Type} (book : σ → Book p Γ) (h : (x : Move p R) → σ → PMF (x.Reply × σ)) (x : Move p R) (s : σ) : PMF (x.Shows × σ) :=
  (h x s).map fun o => ((o.1, book o.2), o.2)
variable (wd down C' Q g key bad) in
def outer (x : Move p R) (s : Book p Γ × Notes p R) : Asker p (x.Shows × Book p Γ × Notes p R) :=
  (fun o => ((o.1, o.2.1), o.2)) <$> relay wd down C' g Q bad key.pub x s
variable (R) in
abbrev Dealt := Key × (Γ.Party → R.Keys)
variable (wd down C' Q g) in
abbrev host (d : Dealt R) := shown (p := p) (·.1.1) (moveOn Links.send Links.kept wd down C' Q g d.1 d.2)
theorem lawWith_step {Q' τ : Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) (k) (x : Move p R) (s : State p R) (t : τ) :
    lawWith h (step wd down C' g Q key k x s) t = (host wd down C' Q g (key, k) x s).map (·, t) := by
  rw [step, lawWith_map, lawWith_move, host, shown, PMF.map_comp, PMF.map_comp]; rfl
/-- The win of a run under one key. -/
def wonOn (g : Bytes → Out) (d : Dealt R) (r : (Bytes × Sig) × State p R) : ℝ≥0∞ := accepted g d.1.pub.pk r.1 * ind (r.1.1 ∉ r.2.1.1.signed)
theorem law_move (k) (x : Move p R) (s : State p R) : law (step wd down C' g Q key k x s : Shut _) = host wd down C' Q g (key, k) x s := by
  have := congrArg (PMF.map Prod.fst) (lawWith_step (wd := wd) (down := down) (C' := C') (Q := Q) (g := g) (key := key)
    (fun (y : Empty) (t : Unit) => (y.elim : PMF (Unit × Unit))) k x s ())
  rw [PMF.map_comp] at this
  refine Eq.trans ?_ (this.trans (PMF.map_id _))
  generalize (step wd down C' g Q key k x s : Shut _) = c
  induction c with
  | ret a => exact (Gyre.Online.law_pure _).trans (PMF.pure_map Prod.fst (a, ())).symm
  | draw l f ih => exact (Gyre.Online.law_draw l f).trans ((congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm)
  | ask y => exact y.elim
theorem law_game (expandA : Rho → Mat) (A : Player p R) : law (game wd down C' g expandA Q bad A) True = mean (dealt expandA bad) fun d =>
    mean (lawWith (host wd down C' Q g d) (A d.1.pub) (({}, {}, {}), {})) (wonOn g d) := by
  refine (law_draw (dealt expandA bad) _).trans (congrArg _ (funext fun d => ?_))
  let f (r : (Bytes × Sig) × State p R) : Shut Prop := accepts (LowerBounds.Exact.fixedHash g) 55 d.1.pub.pk r.1.1 r.1.2 >>=
    fun b => pure (b ∧ r.1.1 ∉ r.2.1.1.signed)
  have e := (Gyre.Online.law_bind ((A d.1.pub).serve (step wd down C' g Q d.1 d.2) (({}, {}, {}), {})) f).trans (congrArg (PMF.bind · _) (Late.law_served ..))
  refine (congrFun (congrArg _ e) True).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [law_move, f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul_const, mean_ind_true]
  rfl

theorem key_le (G : Given R C' ε) (hd : Down wd down) (A : Player p R) {m : ℕ} (hm : Law.Calls (fun _ => true) (A key.pub) m) :
    mean (unif (Γ.Party → R.Keys)) (fun k => mean (lawWith (host wd down C' Q g (key, keys bad k)) (A key.pub) (({}, {}, {}), {})) (wonOn g (key, keys bad k))) ≤
      value wd Q (truly wd g key) {} (simulate wd down C' g Q bad A key.pub) (wins g key.pub.pk) + m * .ofReal ε := by
  let φ (a : Bytes × Sig) (l : List Bytes) := accepted g key.pub.pk a * ind (a.1 ∉ l)
  have one (a l) : φ a l ≤ 1 := mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)
  have e1 (k) := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.1.signed) (F' := fun r => φ r.1 r.2.1.1.signed)
    (h := host wd down C' Q g (key, keys bad k)) (h' := shown (·.1.1) (moveOn Gaps.send Gaps.kept wd down C' Q g key (keys bad k)))
    (Rel := fun s t => s.1 = t.1 ∧ Open (crowd s.1.1) s.2 t.2) (fun _ _ d => d.elim) (fun x s t h _ => .map ((pads_step x s t h).mono
      (fun _ _ e => .inr ⟨Prod.ext e.1 (congrArg (·.1) e.2.1), e.2⟩) le_rfl le_rfl)) (fun _ => one ..) (fun _ _ d => d.elim) (fun a s t h => by rw [h.1]) (A key.pub)
    (s := (({}, {}, {}), {})) (t := (({}, {}, {}), {})) ⟨rfl, rfl, rfl, fun _ => ⟨empty_subset _, rfl⟩⟩
  have e2 (k) := congrArg (mean · fun r => φ r.1 r.2.2.1.1.signed) (lawWith_abs (h := shown (·.1.1) (moveOn Gaps.send Gaps.kept wd down C' Q g key (keys bad k)))
    (h' := shown (·.2.1.1) (gapsOn wd down C' Q g key bad)) (k, ·) (fun _ _ => by simp only [shown, gapsOn, PMF.map_comp, comp_def]) (A key.pub) (({}, {}, {}), {}))
  have e3 := posterior (h := shown (·.2.1.1) (gapsOn wd down C' Q g key bad)) (h' := shown (·.1.1) (relayOn wd down C' Q g key bad))
    (join wd down C' key bad) (Good wd Q g key)
    (o := fun _ => true) (ε := .ofReal ε) (by
      rintro ⟨x, N⟩ μ ⟨s, M⟩ good
      obtain ⟨ν, a, b⟩ : ∃ ν : Move.Reply (x, N) × Base p Γ × Notes p R → PMF _,
          (∀ r ∈ (relayOn wd down C' Q g key bad (x, N) (s, M)).support, Good wd Q g key (ν r) r.2) ∧ ∀ F, (∀ r, F r ≤ 1) →
          mean μ (fun ω => mean (gapsOn wd down C' Q g key bad (x, N) (join wd down C' key bad (s, M) ω)) F) ≤
            mean (relayOn wd down C' Q g key bad (x, N) (s, M)) (fun r => mean (ν r) fun ω => F (r.1, join wd down C' key bad r.2 ω)) + .ofReal ε := by
        rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
        · exact step_finish G hd n i j ψ N good
        · obtain ⟨ν, a, b⟩ := step_other G hd h N good
          exact ⟨ν, a, fun F _ => (b F).trans_le le_self_add⟩
      refine ⟨fun r => ν (r.1.1, r.2), fun r hr => ?_, fun F one => ?_⟩
      · obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact a r hr'
      · simp only [shown, mean_map, Bool.toNat_true, Nat.cast_one, one_mul]
        exact b (fun o => F ((o.1, o.2.2.1.1), o.2)) fun _ => one _)
    (φ := fun r => φ r.1 r.2.2.1.1.signed) (φ' := fun r => φ r.1 r.2.1.1.signed) (fun _ => one ..) (fun _ _ _ => le_rfl) (A key.pub) hm
    (μ := pair (.pure 0)) (t := (({}, {}, {}), {})) ⟨_, rfl, fun _ _ h => absurd rfl h, .start, nofun, nofun⟩
  have start (k) : join wd down C' key bad ((({}, {}, {}) : Base p Γ), ({} : Notes p R)) (k, 0) = (k, ({}, {}, {}), {}) := by
    have : keptOf wd key (keys bad k) (({}, {}, {}) : Base p Γ) ({} : Notes p R) 0 = 0 := by funext a v j; simp [keptOf]
    simp only [join, hid, this]
    congr 3; funext l; cases l <;> simp [lift]
  have run := (Runs.serve (ω := wd) (Q := Q) (g := g) (key := key) (fun t : Book p Γ × Notes p R => Inv wd Q g key t.1)
    (outer wd down C' Q g key bad) (fun x t s V i => (Runs.map_iff ..).2 (relay_runs G.ok x t s V i)) (A key.pub) ({}, {}) {} {} .start).same
  simp only [mean_pair, mean_pure, start, mean_map] at e2 e3
  refine le_trans (mean_mono _ fun k _ => (e1 k).trans_eq (e2 k)) (e3.trans (add_le_add (le_of_eq ?_) le_rfl))
  have := mean_lawWith_serve (keeper wd g key) (outer wd down C' Q g key bad) (A key.pub) ({}, {}) ({}, {}) fun r => φ r.1.1 r.1.2.1.signed
  rw [value, simulate, mean_lawWith_map]
  erw [← run.1]
  refine Eq.trans ?_ (this.symm.trans (mean_congr _ fun r hr => by simp only [φ, wins, (run.2 r hr).linked.signed]))
  have := congrArg (mean · fun r => φ r.1 r.2.1.1.signed) (lawWith_abs (h := under (keeper wd g key) (outer wd down C' Q g key bad))
    (h' := shown (·.1.1) (relayOn wd down C' Q g key bad)) (fun u => ((u.1.1, u.2), u.1.2))
    (fun x u => by simp only [under, outer, lawWith_map, shown, relayOn, PMF.map_comp, comp_def]) (A key.pub) (({}, {}), {}, {}))
  rw [mean_map] at this
  exact this.symm

theorem realizes : Realizes := fun p Γ R wd down C' H expandA Q bad A m ε ok rings hd sub card hm => by
  intro W
  have e : 0 ≤ ε := le_trans (by positivity) rings.large
  rw [show Plain.game wd H expandA Q (simulate wd down C' H Q bad A) = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
    play wd H expandA Q (simulate wd down C' H Q bad A) (a, s) (fun _ => trueEntry wd a.2) fun _ => True : Shut Prop) from rfl, pr_matrix,
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg m) e), ← ENNReal.toReal_add (mean_law_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_law_ne_top _ _, ENNReal.ofReal_ne_top⟩) ((law_game expandA A).trans_le ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [law_play wd H expandA Q _ (fun M _ => trueEntry wd M), dealt, newKey, seeds, mean_bind', mean_pure', mean_map]
  rw [← mean_const (unif Rho) (m * .ofReal ε), ← mean_add]
  refine mean_mono _ fun rho _ => ?_
  rw [← mean_const Stock.key (m * .ofReal ε), ← mean_add]
  exact mean_mono _ fun s _ => key_le (key := ((rho, expandA rho), s)) ⟨ok, rings, sub, card⟩ hd A (hm _)

/-! ## Many keys -/
section
variable (wd down C') (H : Bytes → Out) (expandA : Rho → Mat) (Q bad) {K : ℕ}
/-- All keys. -/
def anyHost (key : Fin K → Dealt R) (x : Fin K × Move p R) (st : Fin K → State p R) : PMF (x.2.Shows × (Fin K → State p R)) :=
  (host wd down C' Q H (key x.1) x.2 (st x.1)).map fun r => (r.1, update st x.1 r.2)
/-- All keys but the one at the place `k`. -/
def restHost (k : Fin K) (key : Fin K → Dealt R) (x : Fin K × Move p R) (st : Fin K → State p R) :
    Prog (Move p R) Move.Shows (x.2.Shows × (Fin K → State p R)) :=
  if x.1 = k then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> step wd down C' H Q (key x.1).1 (key x.1).2 x.2 (st x.1)
variable (A : AnyPlayer p R K)
theorem law_many : law (gameMany wd down C' H expandA Q bad A) True = mean (each K fun _ => dealt expandA bad) fun key =>
    mean (lawWith (anyHost wd down C' Q H key) (A fun k => (key k).1.pub) fun _ => (({}, {}, {}), {})) fun r => wonOn H (key r.1.1) (r.1.2, r.2 r.1.1) := by
  refine (law_draw (each K fun _ => dealt expandA bad) _).trans (congrArg _ (funext fun key => ?_))
  let f (r : (Fin K × Bytes × Sig) × (Fin K → State p R)) : Shut Prop :=
    accepts (LowerBounds.Exact.fixedHash H) 55 (key r.1.1).1.pub.pk r.1.2.1 r.1.2.2 >>= fun b => pure (b ∧ r.1.2.1 ∉ (r.2 r.1.1).1.1.signed)
  have e := (Gyre.Online.law_bind ((A fun k => (key k).1.pub).serve (σ := Fin K → State p R)
    (fun x st => (fun r => (r.1, update st x.1 r.2)) <$> step wd down C' H Q (key x.1).1 (key x.1).2 x.2 (st x.1)) fun _ => (({}, {}, {}), {})) f).trans
    (congrArg (PMF.bind · _) (Late.law_served ..))
  refine (congrFun (congrArg _ e) True).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [Gyre.Online.law_map, law_move, f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul_const,
    mean_ind_true]
  rfl
/-- The run of the guessing adversary at the place `g` is the run with many keys. -/
theorem run_place {α : Type} (D : Prog (Fin K × Move p R) (fun x => x.2.Shows) α) (g : Fin K) (k : Fin K → Dealt R) (k₀ : Dealt R)
    (φ : α × (Fin K → State p R) → ℝ≥0∞) :
    mean (lawWith (host wd down C' Q H k₀) (D.serve (restHost wd down C' Q H g k) fun _ => (({}, {}, {}), {})) (({}, {}, {}), {}))
      (fun r => φ (r.1.1, update r.1.2 g r.2)) = mean (lawWith (anyHost wd down C' Q H (update k g k₀)) D fun _ => (({}, {}, {}), {})) φ := by
  have := lawWith_abs (h := under (host wd down C' Q H k₀) (restHost wd down C' Q H g k)) (h' := anyHost wd down C' Q H (update k g k₀))
    (fun u => update u.1 g u.2) (by
      rintro ⟨j, c⟩ ⟨s, t⟩
      simp only [under, restHost, anyHost, PMF.map_comp]
      by_cases e : j = g
      · subst e
        simp only [if_true, lawWith_map, lawWith_call, update_self, PMF.map_comp, comp_def, update_idem]
      · simp only [if_neg e, lawWith_map, lawWith_step, update_of_ne e, PMF.map_comp, comp_def, update_comm e]) D
    (fun _ => (({}, {}, {}), {}), (({}, {}, {}), {}))
  rw [update_eq_self] at this
  rw [mean_lawWith_serve, ← this, mean_map]

variable [NeZero K]
theorem law_places : law (gameMany wd down C' H expandA Q bad A) True ≤ K * law (game wd down C' H expandA Q bad (anyKey wd down C' H expandA Q bad A)) True := by
  have one (k₀ : Dealt R) : mean (lawWith (host wd down C' Q H k₀) (anyKey wd down C' H expandA Q bad A k₀.1.pub) (({}, {}, {}), {})) (wonOn H k₀) =
      mean (unif (Fin K)) fun g => mean (each K fun _ => dealt expandA bad) fun k =>
        mean (lawWith (anyHost wd down C' Q H (update k g k₀)) (A fun j => (update k g k₀ j).1.pub) fun _ => (({}, {}, {}), {})) fun r =>
          wonOn H k₀ (r.1.2, r.2 g) := by
    simp only [anyKey, mean_lawWith_sample_seq, mean_lawWith_map]
    refine congrArg _ (funext fun g => congrArg _ (funext fun k => ?_))
    rw [← run_place, show (fun j => (update k g k₀ j).1.pub) = update (fun j => (k j).1.pub) g k₀.1.pub from
      funext fun j => apply_update (fun _ (x : Dealt R) => x.1.pub) k g k₀ j]
    simp only [update_self]; rfl
  rw [law_many, law_game]
  simp only [one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => wonOn H (k g) (r.1.2, r.2 g)) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

theorem any_calls {m : ℕ} (hm : ∀ pub, Law.Calls (fun _ => true) (A pub) m) (pub) :
    Law.Calls (fun _ => true) (anyKey wd down C' H expandA Q bad A pub) m := by
  refine MoulinCores.costs_iff.1 fun n _ d _ => (MoulinCores.Costs.serve (c := fun _ => 1) (fun x st => ?_) (MoulinCores.costs_iff.2 (hm _)) _).map
  refine .ite (.map (.call le_rfl)) (.map (.map ?_))
  obtain ⟨⟨B, s⟩, W⟩ := st x.1
  have quiet {α σ : Type} (h : (y : Ask p) → σ → PMF (y.Reply × σ)) (c : Asker p α) (u : σ) : MoulinCores.Costs (fun _ : Move p R => true.toNat)
      (c.serve (fun y u => (sample (h y u) : Prog (Move p R) Move.Shows _)) u) 0 :=
    (MoulinCores.Costs.zero _ 0).serve (fun _ _ => .sample _ _) _
  obtain ⟨_, x, N⟩ := x
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [move]; split
    exacts [.ite (.ite (.map (.sample _ _)) trivial) trivial, trivial]
  · cases x with
    | act n y => cases y <;> first | exact (no trivial).elim | exact .bind (b := 0) (quiet ..).map (fun _ => .map (.sample _ _)) (Nat.zero_le _)
    | _ => exact .bind (b := 0) (quiet ..).map (fun _ => .map (.sample _ _)) (Nat.zero_le _)
end

theorem unforgeable (core : Plain.Unforgeable) : Unforgeable := by
  intro p Γ R wd down C' H expandA Q L K _ bad A m ε okp ok rings hd sub card hL hm
  have many := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (PMF.apply_ne_top _ _)) (law_places wd down C' Q bad H expandA A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at many
  exact many.trans (mul_le_mul_of_nonneg_left ((realizes p Γ R wd down C' H expandA Q bad _ m ε ok rings hd sub card
    (any_calls wd down C' Q bad H expandA A hm)).trans (add_le_add (core p wd H expandA Q L _ okp hL) le_rfl)) (Nat.cast_nonneg _))
end NunatakCores.Plain.Wire

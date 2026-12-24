import ExactSeeds.Proof.ReduceFactor
import Common.Tools.Norm
/-! # Whole runs of the parties as readers of the ledger -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {C : Finset (Fin X.Γ.N)} {cap : ℕ} {Q τ κ α β : Type} {R : Q → Type} {val : Values Q R X.Γ.N X.ρ τ}
  {g : (y : Q) → κ → PMF (R y × κ)} {Ag : Ledger X → τ × κ → Prop}

theorem tracks_bind {p : Reader X (α × State X.Γ.N (Ledger X))} {p' : Prog Q R (α × State X.Γ.N τ)} {L t}
    {k : α × State X.Γ.N (Ledger X) → Reader X (β × State X.Γ.N (Ledger X))}
    {k' : α × State X.Γ.N τ → Prog Q R (β × State X.Γ.N τ)} (h : Tracks C val g p p' L t)
    (h' : ∀ r ∈ (lawWith (guard (opOf val g)) p (L, t)).support,
      Tracks C val g (k r.1) (k' (r.1.1, withValues r.1.2 r.2.2.1)) r.2.1 r.2.2) : Tracks C val g (p >>= k) (p' >>= k') L t := by
  constructor
  · rw [lawWith_seq, lawWith_seq, ← h.1, PMF.map_bind, PMF.bind_map]
    exact bind_congr_support _ fun r hr => (h' r hr).1
  · intro r hr
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    exact (h' u hu).2 r hr
/-- A reader leaves a well formed ledger that holds all that it held, and stable values agree with it. -/
theorem guard_keeps (S : Stable val g Ag) (p : Reader X α) {L t} (W : L.Wf) (A : Ag L t) :
    ∀ r ∈ (lawWith (guard (opOf val g)) p (L, t)).support, r.2.1.Wf ∧ Ag r.2.1 r.2.2 ∧ L.Le r.2.1 := by
  refine lawWith_inv (Inv := fun s : Ledger X × τ × κ => s.1.Wf ∧ Ag s.1 s.2 ∧ L.Le s.1) (fun x s i r hr => ?_) p ⟨W, A, .refl L⟩
  rw [guard] at hr
  split_ifs at hr with a
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨(orderly X).2 _ x _ i.1 a, S.keep x _ _ i.1 a i.2.1 u hu, i.2.2.trans (a.le _)⟩
  · rwa [(PMF.mem_support_pure_iff _ _).1 hr]
/-- A whole run gets the same answers from the values and from the ledger. -/
theorem tracks_serve (S : Stable val g Ag) (hv : X.Γ.Valid) (hC : #C ≤ X.Γ.f) (up : (y : Empty) → Prog Q R Unit)
    (B : Prog (Empty ⊕ Ask X.Γ.N X.ρ) (Two (fun _ => Unit) fun _ => Answer X.ρ) α) {st : State X.Γ.N (Ledger X)}
    (re : Reach X.Γ C cap X.E topOf st) (h : Link C st) (W : st.values.Wf) {t : τ × κ} (A : Ag st.values t) :
    Tracks C val g (B.serve (freeHost C cap) st)
      (B.serve (host X.Γ X.ρ C cap up (fun x => pure (X.H x)) X.pk val) (withValues st t.1)) st.values t := by
  induction B generalizing st t with
  | ret a => exact tracks_pure rfl h
  | draw p k ih =>
    constructor
    · simp only [Prog.serve, lawWith, PMF.map_bind]
      exact congrArg _ (funext fun b => (ih b re h W A).1)
    · intro r hr
      obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact (ih b re h W A).2 r hr
  | ask x k ih =>
    have T := tracks_host S hv hC up re h W A x
    refine tracks_bind T fun r hr => ?_
    obtain ⟨e, l⟩ := T.2 r hr
    obtain ⟨W', A', le⟩ := guard_keeps S _ W A r hr
    rw [← e] at W' A' le ⊢
    refine ih _ ?_ l W' A'
    rcases lawWith_leaves (host_next X.Γ C cap _ X.pk (freeValues (placesOf C x st)) (fun _ => rfl) x st) _ r hr with q | q
    · exact q ▸ re
    · refine re.step q fun a n => ?_
      rcases u : st.values.settled a with _ | w
      · exact absurd (by rw [← h.settled, u]; rfl) n
      · rw [topOf, topOf, u, le.settled u]

/-- The steps between the two ends, as one comparison. -/
theorem under_all (t : ToTape) (o : OffTape) (e : ToEager) (s : ToSim) (X : Ctx) (x : Rho → Mat) (ok : X.Ok) :
    Under (opOf X.truth noHost) (Held.empty X.ρ, ()) (opOf (X.sim x) X.online) (Sim.empty X.ρ, ⟨[], []⟩) :=
  (((t X).trans (o X)).trans (e X)).trans (s X x ok)
/-- A win among the parties, on a test `acc` of the output. -/
def Won (acc : Bytes × Sig → Prop) (strong : Bool) {N : ℕ} (r : (Bytes × Sig) × State N τ) : Prop :=
  acc r.1 ∧ if strong then r.1 ∉ r.2.given else r.1.1 ∉ r.2.signed
/-- A win in the online game. -/
def WonOnline (acc : Bytes × Sig → Prop) (strong : Bool) (x : Bytes × Sig) (log : Online.Log) : Prop :=
  acc x ∧ if strong then (x.1, some x.2) ∉ log else x.1 ∉ log.map Prod.fst
theorem won_online {acc strong} {r : (Bytes × Sig) × State X.Γ.N (Ledger X)} {log} (h : Link C r.2)
    (c : r.2.values.Covers log) (w : Won acc strong r) : WonOnline acc strong r.1 log := by
  refine ⟨w.1, ?_⟩
  have := w.2
  split_ifs at this ⊢
  · intro m
    obtain ⟨a, w, z, e1, e2, e3⟩ := c.2 _ _ m
    obtain ⟨m', w', e, l⟩ := h.given a z e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e1.symm.trans e))
    exact this (by rwa [← e3] at l)
  · intro m
    obtain ⟨a, w, e⟩ := c.1 _ m
    exact this (h.signed a _ w e)
/-- The comparison of the two games under one matrix and one key. -/
theorem one_key (ts : TrueStable) (ss : SimStable) (x : Rho → Mat) (ok : X.Ok)
    (u : Under (opOf X.truth noHost) (Held.empty X.ρ, ()) (opOf (X.sim x) X.online) (Sim.empty X.ρ, ⟨[], []⟩))
    (hv : X.Γ.Valid) (hC : #C ≤ X.Γ.f) (up up') (acc : Bytes × Sig → Prop) (strong : Bool)
    (B : Prog (Empty ⊕ Ask X.Γ.N X.ρ) (Two (fun _ => Unit) fun _ => Answer X.ρ) (Bytes × Sig)) :
    mean (lawWith noHost (B.serve (host X.Γ X.ρ C cap up (fun x => pure (X.H x)) X.pk X.truth) (State.start (Held.empty X.ρ))) ())
      (fun r => ind (Won acc strong r.1)) ≤
    mean (lawWith X.online (B.serve (host X.Γ X.ρ C cap up' (fun x => pure (X.H x)) X.pk (X.sim x))
      (State.start (Sim.empty X.ρ))) ⟨[], []⟩) fun r => ind (WonOnline acc strong r.1.1 r.2.log) := by
  obtain ⟨Ag, S, A⟩ := ts X
  obtain ⟨Ag', S', A', cov⟩ := ss X x ok
  have T := tracks_serve (cap := cap) S hv hC up B (.start _) Link.start (orderly X).1 A
  have T' := tracks_serve (cap := cap) S' hv hC up' B (.start _) Link.start (orderly X).1 A'
  refine (congrArg (mean · _) T.1.symm).le.trans (le_trans ?_ (congrArg (mean · _) T'.1).le)
  rw [mean_map, mean_map]
  refine (u _ _ (fun r => ind (Won acc strong r)) fun _ => ind_le_one _).trans (mean_mono _ fun r hr => ind_mono ?_)
  obtain ⟨e, l⟩ := T'.2 r hr
  obtain ⟨W, A, -⟩ := guard_keeps S' _ (orderly X).1 A' r hr
  exact won_online l (e ▸ cov _ _ W A)
/-- The online game as a host with no further state. -/
theorem online_eq (P : Prog (Empty ⊕ Online.Ask) (Two (fun _ => Unit) Online.Ask.Reply) α) (o : Online.State Online.Truth)
    (φ : α × Online.State Online.Truth → ℝ≥0∞) :
    mean (lawWith noHost (P.serve (Online.host X.Γ.setting (fun y => call y)
      (Online.real (LowerBounds.Exact.fixedHash X.H) X.Γ.setting X.a X.s)) o) ()) (fun r => φ r.1) = mean (lawWith X.online P o) φ := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under noHost _) Prod.fst (h' := X.online) (fun y s => ?_) P (o, ()), mean_map]
  rw [under, PMF.map_comp, Ctx.online, LowerBounds.Exact.law, Env.law]
  refine Eq.trans ?_ (PMF.pure_bind _ _).symm
  rw [show Env.closed.answer = noHost from funext fun x => x.elim]
  rfl

theorem mean_seq_le {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f f' : α → Prog Q R β} {s : σ}
    {φ : β × σ → ℝ≥0∞} (e : ∀ r ∈ (lawWith h p s).support, mean (lawWith h (f r.1) r.2) φ ≤ mean (lawWith h (f' r.1) r.2) φ) :
    mean (lawWith h (p >>= f) s) φ ≤ mean (lawWith h (p >>= f') s) φ := by
  rw [mean_lawWith_seq, mean_lawWith_seq]; exact mean_mono _ e
theorem reduces_of (ts : TrueStable) (ss : SimStable) (t : ToTape) (o : OffTape) (e : ToEager) (s : ToSim) : Reduces := by
  intro H x Γ ρ C cap strong B hv hC W
  have cl : W.env.answer = noHost := funext fun x => x.elim
  simp only [World.Pr, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun u _ => ?_)
  rw [cl]
  refine mean_seq_le fun a _ => mean_seq_le fun ⟨k, u'⟩ hk => ?_
  have hk := (mem_lawWith_sample.1 hk).1
  let X : Ctx := ⟨H, Γ, ρ, a.1, k⟩
  have ok : X.Ok := ⟨(Stock.key_short hk).1, (Stock.key_short hk).2, by
    have := hv.online; have := hv.small; show Γ.f ≤ 127; omega⟩
  obtain ⟨acc, ha⟩ : ∃ acc : Bytes × Sig → Prop, ∀ y, accepts W.hash 55 (.of a.1 (image a.1.2 k)) y.1 y.2 = pure (acc y) :=
    ⟨fun y => _, fun _ => rfl⟩
  have key := one_key (X := X) (C := C) (cap := cap) ts ss x ok (under_all t o e s X x ok) hv hC (fun y => call y)
    (fun y => call (R := Two W.R Online.Ask.Reply) (Sum.inl y)) acc strong (B X.pk)
  have ol := online_eq (X := X) (toOnline W Γ ρ C cap B X.pk) ⟨[], []⟩ fun r => ind (WonOnline acc strong r.1 r.2.log)
  refine (mean_lawWith_seq ..).trans_le (le_trans (le_of_eq ?_) (key.trans ((mean_lawWith_map ..).symm.trans
    (ol.symm.trans (Eq.trans ?_ (mean_lawWith_seq ..).symm))).le))
  · refine congrArg _ (funext fun ⟨⟨⟨m, σ⟩, st⟩, _⟩ => ?_)
    dsimp only
    rw [ha (m, σ)]
    exact mean_lawWith_pure ..
  · refine congrArg _ (funext fun ⟨⟨⟨m, σ⟩, st⟩, _⟩ => ?_)
    dsimp only
    rw [ha (m, σ)]
    symm
    exact mean_lawWith_pure ..
end ExactSeeds.Proof.Reduce

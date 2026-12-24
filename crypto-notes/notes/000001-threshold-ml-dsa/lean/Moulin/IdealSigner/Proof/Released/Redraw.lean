import Moulin.IdealSigner.Proof.Released.Lower
/-! # Rejected attempts, with and without values written at their points -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure val val_le_rel comp_on chance_on play lazy_le leaves_bind leaves_true spends_of
  calls_add calls_one calls_via Redraw.Call)
open Moulin.Proof.Chain (eCell)
open Shared.Gauss.Core (leaves_weaken support_fixed)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
variable (C : Caps) (new : Bool) (A : Adversary)

def redrawn : ℝ := (Hop.Redraw.game Out new C.attempts eCell).chance ((lower C).run A)
def bothLaw : (z : Oracle ⊕ Bytes) → PMF (Two Oracle.Answer (fun _ : Bytes => Out) z) := laws Oracle.law fun _ => unif Out
instance (z : Oracle ⊕ Bytes) : Countable (Two Oracle.Answer (fun _ : Bytes => Out) z) := by
  rcases z with (_ | _ | _) | z <;> infer_instance
def midFin (G : Both) (o : Output) (s : Mid) : ℝ≥0∞ := fixed (laid (drop G) s.2.2) (unwritten o s.1) true
def midValue (G : Both) : ℝ≥0∞ :=
  mean (fixed (drop G) (spareStart real)) fun y => val (mid C new G) (midFin G) (A ()) (y.2, 0, fun _ => none)
theorem redrawn_eq : ∃ p, redrawn C new A = (lazy bothLaw p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true = midValue C new A G := by
  rw [redrawn, Shared.Gauss.Core.Anew.game_eq, comp_on, chance_on]
  refine ⟨_, rfl, fun G => ?_⟩
  refine (Proof.OneKey.fixed_play ..).trans ?_
  rw [midValue]
  refine (congrArg (avg · _) (show _ = (fixed (drop G) (spareStart real)).map fun y => (y.1, y.2, 0, fun _ => none) from ?_)).trans
    ((mean_map ..).trans (congrArg _ (funext fun y => ?_)))
  · refine (fixed_map ..).trans ((congrArg _ (down_via C new G (spareStart real) (0, fun _ => none))).trans ?_)
    exact (PMF.map_comp ..).trans (congrArg (fun g => PMF.map _ (fixed g _)) (laid_none _))
  · refine congrArg₂ (val · · _ _) (funext fun x => funext fun s => fixed_map ..) (funext fun o => funext fun s => ?_)
    refine congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (down_via C new G (unwritten o s.1) s.2)).trans ?_))
    exact (PMF.bind_map ..).trans (PMF.bind_pure _)
def turn : Bytes ⊕ Oracle → Oracle ⊕ Bytes | .inl x => .inr x | .inr z => .inl z
def turned : (z : Bytes ⊕ Oracle) → Two Oracle.Answer (fun _ : Bytes => Out) (turn z) → Side z | .inl _, o => o | .inr _, o => o
theorem on_eq {σ : Type} (f : Code (Unit × σ)) (h : (x : Call) → σ → Code (x.Reply × σ)) (l : Output → σ → Code Bool) :
    ∃ p, (Game.on simLaw f h l).chance A = (lazy bothLaw p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true =
      mean (fixed (drop G) f) fun y => val (fun x s => fixed (drop G) (h x s)) (fun a s => fixed (drop G) (l a s) true) (A ()) y.2 := by
  refine ⟨(play f h l A).via fun z => turned z <$> call (turn z), ?_, fun G => ?_⟩
  · rw [chance_on, Hop.tables.1 _ _ _ _ _ simLaw bothLaw turn turned _
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl) fun z => by rcases z with _ | _ <;> exact PMF.map_id _]
  · rw [Proof.OneKey.fixed_via' G (drop G) fun z => by rcases z with _ | _ <;> rfl, Proof.OneKey.fixed_play]; rfl
theorem lazy_bound {p p' : Prog (Oracle ⊕ Bytes) (Two Oracle.Answer fun _ => Out) Bool} {c d : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h : ∀ G, fixed G p true ≤ c * fixed G p' true + d) :
    (lazy bothLaw p (fun _ => none) true).toReal ≤ c.toReal * (lazy bothLaw p' (fun _ => none) true).toReal + d.toReal := by
  have := lazy_le bothLaw p p' (pure false) c d fun G => (h G).trans (add_le_add le_self_add le_rfl)
  rw [lazy_pure, PMF.pure_apply_of_ne false true (by decide), add_zero] at this
  exact toReal_le_mul_add (PMF.apply_ne_top _ _) hc hd this

/-! ## With no values written, this is the second simulator -/
theorem log_stays {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u : Kept) :
    Leaves (fun y => y.2.2.1.1.log = u.2.1.1.log) (spareHost C x u) := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  have old (x hx) : Leaves (fun y : Call.Reply x × (State × Table) × Verdicts => y.2.1.1.log = σ.log)
      ((fun y => (y.1, y.2, D)) <$> IdealSigner.simulate C i.1 i.2 x (σ, T)) := leaves_bind (quiet C i.1 i.2 x hx (σ, T)) fun _ h => h.1
  refine leaves_bind (P := fun y : x.Reply × (State × Table) × Verdicts => y.2.1.1.log = σ.log) ?_ fun _ h => h
  cases x
  case commit => exact (hx _ _ _ _ _ rfl).elim
  case test => simp only [simulate]; change (_ : State).log = _; split <;> rfl
  case release =>
    simp only [simulate]; change (_ : State).log = _; split
    · split_ifs <;> rfl
    · rfl
  all_goals exact old _ hx
theorem unredrawn : redrawn C false A ≤ (spare C real unwritten).chance A := by
  obtain ⟨p, e, hp⟩ := redrawn_eq C false A
  obtain ⟨p', e', hp'⟩ := on_eq A (spareStart real) (spareHost C) unwritten
  rw [e, spare, e']
  refine (lazy_bound ENNReal.one_ne_top ENNReal.zero_ne_top fun G => ?_).trans (by rw [ENNReal.toReal_one, ENNReal.toReal_zero, one_mul, add_zero])
  rw [hp, hp', one_mul, add_zero]
  refine mean_mono _ fun y hy => val_le_rel (fun (s : Mid) u => s = (u, u.2.1.1.log.length, fun _ => none)) ?_ ?_ _ _ _ ?_
  · rintro o _ u rfl; rw [midFin, laid_none]
  · rintro x _ ⟨i, ⟨σ, T⟩, D⟩ F F' rfl H
    by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
    · rw [mid_other C false G hx, laid_none]
      refine (mean_map ..).trans_le (mean_mono _ fun y hy => H _ _ _ ?_)
      rw [support_fixed _ (log_stays C hx _) y hy]
    push Not at hx
    obtain ⟨no, j, m, r, q, rfl⟩ := hx
    rcases h : opening C σ no j with _ | ⟨pk, t, τ⟩
    · simp only [mid_refused C false G h, spareHost, new_commit, h, Option.elim, map_pure, fixed_pure, avg_pure]
      exact H _ _ _ rfl
    refine (mean_mid_commit C false G h (opening_some h).2.2.2 ..).trans_le ?_
    simp only [spareHost, new_commit, h, Option.elim, fixed_map, fixed_bind, fixed_sample, Hop.avg_eq_mean, mean_map, mean_bind, joint,
      laid_none]
    refine mean_mono _ fun v _ => mean_mono _ fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, fixed_bind, fixed_map, fixed_sample, fixed_mu' (read_at _ T), fixed_pick (read_at _ T),
        PMF.pure_bind, PMF.pure_map, mean_bind, mean_pure, mean_const, laid_none]
      exact mean_mono _ fun w _ => H _ _ _ rfl
    · simp only [if_true]
      refine mean_mono _ fun y hy => H _ _ _ ?_
      rw [old_commit, h] at hy
      have := support_fixed _ (leaves_bind (P' := fun y => y.2.1.log.length = σ.log.length + 1) (leaves_true _) fun mu _ =>
        leaves_weaken (after_leaves no j m r q σ T pk t τ mu) fun y e => by rw [e.1]; rfl) y hy
      rw [this]
  · have := support_fixed (E := fun y : Unit × Kept => y.2.2.1.1.log.length = 0) (drop G) (p := spareStart real) (fun _ _ _ => rfl) y hy
    rw [this]

/-- The last step of the distinguisher at a fixed hash. -/
def FreeAt (H : Bytes → Out) (T : Table) (o : Output) (σ : State) : Prop := ∃ k ∈ σ.key,
  (∃ f ∈ o.forgery, (okAt H k.1 f.1 f.2 ∧ weight f.2.h ≤ 55) ∧ T (muAt H k.1 f.1 ++ w1Encode (Shared.Gauss.Core.highOf H k.1 f.2)) = none) ∨
    ∃ x ∈ o.guesses, ValidKey k.1.A k.2 x
theorem fixed_unwritten (g : Fixed) (o : Output) (u : Kept) :
    fixed g (unwritten o u) = .pure (decide (FreeAt (seenH g u.2.1.2) u.2.1.2 o u.2.1.1)) := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  have e (pk m s) : fixed g (recompute T.read pk m s) = .pure (muAt (seenH g T) pk m,
      Shared.Gauss.Core.highOf (seenH g T) pk s, sampleInBall (seenH g T s.ct)) := by
    simp only [recompute, fixed_bind, fixed_mu' (read_at g _), read_at, PMF.pure_bind, fixed_pure]; rfl
  unfold unwritten lastUnwritten FreeAt
  dsimp only
  rcases σ.key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.forgery with _ | ⟨m, s⟩ <;>
      simp [accepts, fixed_bind, fixed_pure, fixed_map, fixed_verify (read_at g T), e, fixed_ok, PMF.pure_map] <;> rfl

/-! ## The step by reprogramming -/
abbrev asks : Redraw.Call Bytes (Vec 6 Fq) ⊕ Oracle → Bool := onBelow (· matches .ask _)
theorem calls_route {α : Type} {p : Code α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls asks (p.via route) n := by
  simpa using calls_via (k := 1) (c' := asks) (r := route) h fun z => by rcases z with _ | _ <;> exact ⟨by simp, fun _ => trivial⟩
theorem calls_pick (T : Table) (A mu w) : Law.Calls (fun _ => true) (pick T.read A mu w) 32 := by
  rw [pick_eq _ .c32]; exact Shared.Gauss.Core.calls_map _ (Proof.Chain.calls_steer (calls_read _ T) ..)
theorem calls_low (x : Call) (u : Kept) : Law.Calls asks (lowHost C x u) 34 := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  have old (x) : Law.Calls asks ((IdealSigner.simulate C i.1 i.2 x (σ, T)).via route) 34 :=
    calls_route (Law.calls_mono (calls_simulate C _ _ _ x _) (by omega))
  cases x
  case commit no j m r p =>
    simp only [lowHost]
    cases opening C σ no j
    · trivial
    refine fun v _ b _ => Law.calls_map.2 ?_
    cases b
    · exact calls_add (n := 2) (m := 32) (calls_route (Proof.Chain.calls_digest (calls_read _ T) ..)) fun mu =>
        ⟨Nat.zero_le _, fun z => Law.calls_map.2 (calls_route (calls_pick ..))⟩
    · exact ⟨Nat.zero_le _, fun _ => old _⟩
  case test => trivial
  case release => trivial
  all_goals exact calls_route (Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_simulate C _ _ _ _ _) (by omega))))
theorem calls_unwritten (c) (o i u) : Law.Calls c (lastUnwritten o i u) 7 := by
  unfold lastUnwritten
  rcases u.1.key with _ | ⟨pk, t⟩
  · trivial
  refine calls_add (n := 7) (m := 0) ?_ fun _ => trivial
  rcases o.forgery with _ | ⟨m, s⟩
  · trivial
  exact calls_add (n := 4) (m := 3) (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..)
    fun _ => calls_add (m := 0) (calls_read ..) fun _ => trivial) fun _ => trivial) fun _ =>
    calls_add (m := 0) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) fun _ => trivial
theorem redrawn_near (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    Near (redrawn C true A) (redrawn C false A) (v.freshX 1 (34 * (M + 2)) C.attempts eCell) (v.freshE 1 (34 * (M + 2)) C.attempts eCell) := by
  have prof : (lower C).Profile Call.isOracle (· matches .ask _) (max · 1) := by
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ h <;> try cases h
    · refine ⟨(T.read y).via route, ?_, fun k => ?_⟩
      · simp only [lower, lowHost, spareHost, simulate, IdealSigner.simulate, Table.read]; cases T y <;> rfl
      · unfold Table.read; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · by_cases c : r = i.1.1
      · exact ⟨pure i.1.2, by simp only [lower, lowHost, spareHost, simulate, IdealSigner.simulate, if_pos c]; rfl, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.expandA r)) .ret, by simp only [lower, lowHost, spareHost, simulate, IdealSigner.simulate, if_neg c]; rfl,
          fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
    · exact ⟨.ask (.inr (.weights s d)) .ret, rfl, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (lower C) Call.isOracle asks A M hM).1 (fun _ => True) 34
    ⟨fun _ => spends_of (fun _ _ _ _ _ _ => trivial) (leaves_true _), fun x u _ _ => spends_of (calls_low C x u) (leaves_true _),
      fun o u _ => calls_route (Law.calls_map.2 (Law.calls_mono (calls_unwritten _ o _ _) (by omega)))⟩
  have pass := (Hop.passes _ _ _ _ _ _ _ _ (lower C) _ _ _ prof).1
    ⟨((default, default), (State.empty, fun _ => none), fun _ => (0, false))⟩ A v _ own hv
  have := Hop.redraws Bytes (Vec 6 Fq) Out ((lower C).run A) _ C.attempts eCell true (by unfold eCell; positivity)
    (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under, redrawn] using this
end Moulin.IdealSigner.Released

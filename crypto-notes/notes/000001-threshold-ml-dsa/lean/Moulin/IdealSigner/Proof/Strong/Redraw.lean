import Moulin.IdealSigner.Proof.Strong.Lower
/-! # All attempts, with and without values written at their points -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure val val_le_rel val_ret val_draw val_ask comp_on chance_on play lazy_le leaves_bind leaves_true
  leaves_map spends_of calls_add calls_one calls_via calls_each Redraw.Call)
open Moulin.Proof.Chain (eCell)
open Shared.Gauss.Core (leaves_weaken support_fixed)
open Released (opening opened joint Both drop laid laid_none Fine bothLaw turn turned lazy_bound opening_some spareStart log_stays calls_pick
  calls_unwritten lastUnwritten)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
variable (C : Caps) (new : Bool) (A : Adversary)

def redrawn : ℝ := (Hop.Redraw.game Out new C.attempts (2 * eCell)).chance ((lower C).run A)
def midFin (G : Both) (o : Output × Sig) (s : Mid) : ℝ≥0∞ := fixed (laid (drop G) s.2.2) (lowLast o s.1) true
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
    refine congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (down_via C new G (lowLast o s.1) s.2)).trans ?_))
    exact (PMF.bind_map ..).trans (PMF.bind_pure _)
theorem on_eq {σ : Type} (f : Code (Unit × σ)) (h : (x : Call) → σ → Code (x.Reply × σ)) (l : Output × Sig → σ → Code Bool) :
    ∃ p, (Game.on simLaw f h l).chance A = (lazy bothLaw p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true =
      mean (fixed (drop G) f) fun y => val (fun x s => fixed (drop G) (h x s)) (fun a s => fixed (drop G) (l a s) true) (A ()) y.2 := by
  refine ⟨(play f h l A).via fun z => turned z <$> call (turn z), ?_, fun G => ?_⟩
  · rw [chance_on, Hop.tables.1 _ _ _ _ _ simLaw bothLaw turn turned _
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl) fun z => by rcases z with _ | _ <;> exact PMF.map_id _]
  · rw [Proof.OneKey.fixed_via' G (drop G) fun z => by rcases z with _ | _ <;> rfl, Proof.OneKey.fixed_play]; rfl

/-! ## With no values written, this is the third simulator -/
theorem val_zero {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (J : σ → Prop)
    (keep : ∀ x s, J s → ∀ r ∈ (h x s).support, J r.2) (lost : ∀ a s, J s → fin a s = 0) (p : Prog Q R α) : ∀ s, J s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s j => (val_ret ..).trans (lost a s j)
  | draw q k ih => exact fun s j => (val_draw ..).trans ((mean_congr _ fun b _ => ih b s j).trans (mean_const ..))
  | ask x k ih => exact fun s j => (val_ask ..).trans ((mean_congr _ fun r hr => ih r.1 r.2 (keep x s j r hr)).trans (mean_const ..))
theorem support_down {α : Type} {P : α → Prop} (G) {p : Lower α} (h : Leaves P p) : ∀ t, ∀ r ∈ (down C new G p t).support, P r.1 := by
  induction p with
  | ret a => intro t r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  | draw q k ih => intro t r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) t r hr
  | ask x k ih =>
    intro t r hr
    rw [show Prog.ask x k = call x >>= k from rfl, down_bind] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (h y.1) y.2 r hr
theorem mid_keeps (G) (x : Call) (s : Mid) : ∀ r ∈ (mid C new G x s).support, r.2.1.1 = s.1.1 := by
  obtain ⟨⟨i, ⟨σ, T⟩, D⟩, t⟩ := s
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine support_down C new G (P := fun y : x.Reply × Kept => y.2.1 = i) ?_ t y hy
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · rw [low_other C hx, Released.spareHost, via_map]; exact leaves_map _ fun _ => rfl
  push Not at hx
  obtain ⟨no, j, m, r, q, rfl⟩ := hx
  simp only [lowHost]
  cases opening C σ no j
  exacts [rfl, leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl]
def Keyed (u : Kept) : Prop := ∀ k ∈ u.2.1.1.key, k = (.of u.1.1.1 u.1.1.2, u.1.1.2)
theorem key_stays {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u : Kept) (k : Keyed u) :
    Leaves (fun y => y.2.1 = u.1 ∧ Keyed y.2) (Released.spareHost C x u) := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  have old (x hx) : Leaves (fun y : Call.Reply x × (State × Table) × Released.Verdicts => Keyed (i, y.2))
      ((fun y => (y.1, y.2, D)) <$> IdealSigner.simulate C i.1 i.2 x (σ, T)) := leaves_bind (quiet C i.1 i.2 x hx (σ, T)) fun _ h z hz =>
    h.2.2.elim (fun e => k z (e ▸ hz)) fun e => (Option.some.inj (e.symm.trans hz)).symm
  refine leaves_bind (P := fun y : x.Reply × (State × Table) × Released.Verdicts => Keyed (i, y.2)) ?_ fun _ h => ⟨rfl, h⟩
  cases x
  case commit => exact (hx _ _ _ _ _ rfl).elim
  case test => simp only [Released.simulate]; change Keyed _; split <;> exact k
  case release =>
    simp only [Released.simulate]; change Keyed _; split
    · split_ifs <;> exact k
    · exact k
  all_goals exact old _ hx
theorem spare_other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u) : spareHost C x u = Released.spareHost C x u := by
  cases x <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim
theorem unredrawn : redrawn C false A ≤ (spare C real free).chance A := by
  obtain ⟨p, e, hp⟩ := redrawn_eq C false A
  obtain ⟨p', e', hp'⟩ := on_eq A (spareStart real) (spareHost C) free
  rw [e, spare, e']
  refine (lazy_bound ENNReal.one_ne_top ENNReal.zero_ne_top fun G => ?_).trans
    (by rw [ENNReal.toReal_one, ENNReal.toReal_zero, one_mul, add_zero])
  rw [hp, hp', one_mul, add_zero]
  refine mean_mono _ fun y hy => ?_
  by_cases fine : Fine y.2.1.1.1.2
  swap
  · refine (val_zero (fun s : Mid => s.1.1 = y.2.1) (fun x s j r hr => (mid_keeps C false G x s r hr).trans j) (fun o s j => ?_) _ _ rfl).trans_le
      zero_le
    rw [midFin, lowLast, j, decide_eq_false fine, fixed_map]
    simp only [Bool.and_false]
    rw [show (fun _ : Bool => false) = const _ false from rfl, PMF.map_const, PMF.pure_apply_of_ne _ _ (by decide)]
  refine val_le_rel (fun (s : Mid) u => s = (u, u.2.1.1.log.length, fun _ => none) ∧ u.1 = y.2.1 ∧ Keyed u) ?_ ?_ _ _ _ ?_
  · rintro o _ u ⟨rfl, j, -⟩
    rw [midFin, laid_none, lowLast, j, decide_eq_true fine]
    simp only [Bool.and_true, id_map']; rfl
  · rintro x _ ⟨i, ⟨σ, T⟩, D⟩ F F' ⟨rfl, (rfl : i = _), k⟩ H
    by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
    · rw [mid_other C false G hx, laid_none, spare_other C hx]
      refine (mean_map ..).trans_le (mean_mono _ fun z hz => H _ _ _ ⟨?_, support_fixed _ (key_stays C hx _ k) z hz⟩)
      rw [support_fixed _ (log_stays C hx _) z hz]
    push Not at hx
    obtain ⟨no, j, m, r, q, rfl⟩ := hx
    rcases h : opening C σ no j with _ | ⟨pk, t, τ⟩
    · rw [spareHost, fixed_map, fixed_commit, h]
      simp only [mid_refused C false G h, Option.elim, PMF.pure_map, avg_pure]
      exact H _ _ _ ⟨rfl, rfl, k⟩
    have f : Fine pk.A := by cases k _ (opening_some h).1; exact fine
    refine (mean_mid_commit C false G h (opening_some h).2.2.2 f ..).trans_le ?_
    rw [spareHost, fixed_map, fixed_commit, h]
    simp only [Option.elim, Hop.avg_eq_mean, mean_map, mean_bind, laid_none, Bool.false_eq_true,
      if_false, mean_const]
    refine mean_mono _ fun z _ => ?_
    split_ifs <;> simp only [mean_bind]
    · exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => H _ _ _ ⟨rfl, rfl, k⟩
    · exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => H _ _ _ ⟨rfl, rfl, k⟩
  · have := support_fixed (E := fun y : Unit × Kept => y.2.2.1.1 = .empty) (drop G) (p := spareStart real) (fun _ _ _ => rfl) y hy
    exact ⟨by rw [this]; rfl, rfl, fun k hk => by rw [this] at hk; cases hk⟩

/-! ## The step by reprogramming -/
abbrev asks : Redraw.Call Bytes (Pair × Vec 6 Fq) ⊕ Oracle → Bool := onBelow (· matches .ask _)
theorem calls_route {α : Type} {p : Code α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls asks (p.via route) n := by
  simpa using calls_via (k := 1) (c' := asks) (r := route) h fun z => by rcases z with _ | _ <;> exact ⟨by simp, fun _ => trivial⟩
theorem calls_balls (c) (T : Table) (o : Values) : Law.Calls c (each 16 fun l => sampleInBall <$> T.read (take 48 (o l))) 16 :=
  calls_each (n := 1) fun _ => Law.calls_map.2 (calls_read c T _)
theorem calls_low (x : Call) (u : Kept) : Law.Calls asks (lowHost C x u) 50 := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  cases x
  case commit no j m r p =>
    simp only [lowHost]
    cases opening C σ no j
    · trivial
    refine calls_add (n := 0) (m := 50) (Hop.calls_sample _) fun y => calls_add (n := 2) (m := 48) (calls_route (Proof.Chain.calls_digest (calls_read _ T) ..)) fun mu => Law.calls_map.2 ?_
    split_ifs
    · exact calls_add (n := 0) (m := 48) (Hop.calls_sample _) fun o => calls_add (n := 16) (m := 32) (calls_route (calls_balls ..)) fun c => ⟨Nat.zero_le _, fun z => calls_route
        (calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => calls_read _ T _) fun _ => calls_add (m := 0) (calls_balls ..) fun _ _ _ => trivial)⟩
    · exact ⟨Nat.zero_le _, fun z => calls_route (Law.calls_map.2 (Law.calls_mono (calls_pick ..) (show 32 ≤ 48 by omega)))⟩
  case test => trivial
  case release => trivial
  all_goals exact calls_route (Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_simulate C _ _ _ _ _) (by omega))))
theorem calls_accepts (c) (T : Table) (k m s) : Law.Calls c (accepts T.read 55 k m s) 4 :=
  calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..)
    fun _ => calls_add (m := 0) (calls_read ..) fun _ => trivial) fun _ => trivial
theorem calls_free (c) (o u) : Law.Calls c (free o u) 28 := by
  refine calls_add (n := 14) (m := 14) (calls_add (n := 7) (m := 7) (calls_add (m := 0) (calls_unwritten ..) fun _ => trivial)
    fun _ => calls_unwritten ..) fun _ => calls_add (m := 0) ?_ fun _ => trivial
  unfold lastTwin
  rcases u.2.1.1.key with _ | k
  · trivial
  rcases o.1.forgery with _ | f
  · trivial
  exact calls_add (n := 4) (m := 10) (calls_accepts ..) fun _ => calls_add (n := 4) (m := 6) (calls_accepts ..) fun _ =>
    calls_add (n := 3) (m := 3) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) fun _ =>
      calls_add (m := 0) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) fun _ => trivial
theorem redrawn_near (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    Near (redrawn C true A) (redrawn C false A) (v.freshX 1 (50 * (M + 2)) C.attempts (2 * eCell))
      (v.freshE 1 (50 * (M + 2)) C.attempts (2 * eCell)) := by
  have prof : (lower C).Profile Call.isOracle (· matches .ask _) (max · 1) := by
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ h <;> try cases h
    · refine ⟨(T.read y).via route, ?_, fun k => ?_⟩
      · simp only [lower, lowHost, spareHost, simulate, Released.simulate, IdealSigner.simulate, Table.read]; cases T y <;> rfl
      · unfold Table.read; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · by_cases c : r = i.1.1
      · exact ⟨pure i.1.2, by simp only [lower, lowHost, spareHost, simulate, Released.simulate, IdealSigner.simulate, if_pos c]; rfl,
          fun _ => trivial⟩
      · exact ⟨.ask (.inr (.expandA r)) .ret, by
          simp only [lower, lowHost, spareHost, simulate, Released.simulate, IdealSigner.simulate, if_neg c]; rfl,
          fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
    · exact ⟨.ask (.inr (.weights s d)) .ret, rfl, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (lower C) Call.isOracle asks A M hM).1 (fun _ => True) 50
    ⟨fun _ => spends_of (fun _ _ _ _ _ _ => trivial) (leaves_true _), fun x u _ _ => spends_of (calls_low C x u) (leaves_true _),
      fun o u _ => calls_route (Law.calls_map.2 (Law.calls_mono (calls_free _ o _) (by omega)))⟩
  have pass := (Hop.passes _ _ _ _ _ _ _ _ (lower C) _ _ _ prof).1
    ⟨((default, default), (State.empty, fun _ => none), fun _ => (0, false))⟩ A v _ own hv
  have := Hop.redraws Bytes (Pair × Vec 6 Fq) Out ((lower C).run A) _ C.attempts (2 * eCell) true (by unfold eCell; positivity)
    (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under, redrawn] using this
end Moulin.IdealSigner.Strong

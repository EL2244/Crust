import Rep3.EndToEnd.Sanity
import Rep3.EndToEnd.Fixed
import Rep3.EndToEnd.Count
import Potluck.Threshold.SingleUse
/-! With mute simulators the computational terms of the bound vanish. -/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open Thr.Once (all_then all_lift)
variable {D : Scenario} {κ : KeyFn D.C} {o : Owner D.C}

theorem w_careful (hF : Fine D.C) (hc : D.corrupt = none) (hq : 1 ≤ D.qp) (hh : D.helper = none)
    (hl : ∀ job pk, D.protocol job pk = leaky) (good : Good o) (strong) :
    W D κ (some o) (careful D (D.told (some o))) {} (fun _ => {}) fun out s _ =>
      D.wins (some o) strong out s = (withHash D.H (D.C.sign' o.k o.pk [] 0)).isSome := by
  refine W.bind ((w_runJob hc (willing_presign (b := ⟨none, 1, false, false, false⟩) o [] (Nat.le_refl 1) hq hh) _ _
    ⟨⟨rfl, rfl⟩, hasKey_dealt hc, .inl rfl⟩ rfl).mono ?_)
  rintro _ s n ⟨⟨hq, hk, -⟩, -, fresh, u, hu, rfl, -⟩
  rw [hl] at hu
  have key := leaked_key hF good hu
  have got (i) : (outputs (shown u) i).isSome = true := by simp only [outputs, shown, (congrFun hu i).trans (leaky_status ..)]; rfl
  refine W.pure ?_
  simp only [key, got, Bool.and_self, ite_true, Scenario.told, Option.map_some, Option.elim_some]
  cases h : withHash D.H (D.C.sign' o.k o.pk [] 0) with
  | none => simp [Scenario.wins]
  | some σ =>
    simp only [Ctx.sign', bind_eq, withHash_bind] at h
    exact wins_fresh hk hq.2 (by simp [hq.1]) (by simp [hq.1]) (hF.verify good.1 h)

theorem careful_bounded : (careful D).Bounded 0 0 := fun start => by
  unfold careful
  generalize sweep ++ sweep = l
  simp only [bind_eq, pure_eq]
  constructor <;> exact AtMost.map (runJob_free _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _) _

theorem move_mute (pk leak m s) : All (fun r => ∀ i, outputs r.1 i = none) (D.simulatedMove (mute D.C) pk leak m s) := by
  unfold Scenario.simulatedMove
  simp only [bind_eq]
  refine all_then fun I => ?_
  have fin (r : Option Result × Nat) (i) : outputs (shown ((D.simulatorOf (mute D.C) m.job I).elim (D.setUpView I)
      fun sim => Scenario.released (sim.view I.history r.1) fun _ => r.1.map fun l => (l.1, []))) i = none := by
    unfold Scenario.simulatorOf
    cases I.stream with
    | none =>
      have := Fixed.setUpView_outputs D I i
      simp only [outputs, shown, Option.map_none, Option.elim_none] at this ⊢
      cases e : (D.setUpView I).status i <;> simp_all
    | some σ => rfl
  split <;> first | exact fin _ | exact all_then fun _ => fin _

theorem forger_mute (pk sh) : All (fun r => r.2 = []) (D.forger (mute D.C) (careful D) pk sh) := by
  unfold Scenario.forger careful runJob
  generalize sweep ++ sweep = l
  simp only [bind_eq, pure_eq, simulate_bind, bind_assoc']
  refine all_then fun _ => all_then fun _ => all_then fun _ => ?_
  rw [simulate_ask]
  exact (move_mute _ _ _ _).bind fun r h => by simp [h]

theorem prob_zero {p : Prog Sig.empty Bool} (h : All (· = false) p) : p.prob = 0 :=
  (expect_congr_on h (g := fun _ => 0) fun _ e => by simp [e]).trans (expect_const _ _)

theorem no_votes {G : Group} (E : Static.Setup G) (k pk lbl share) {α} (X : Prog (Static.Api G) α) (h : X.AtMost Static.Call.isRound1 0)
    (s : Static.State G) (e : s.votes = []) : All (fun r => r.2.votes = []) (X.simulate (Static.oracles E k pk lbl share) s) := by
  induction X generalizing s with
  | pure a => exact e
  | unif n k ih => exact fun i => ih i (h i) s e
  | query q f ih =>
    have hq : Static.Call.isRound1 q = false := by
      cases c : Static.Call.isRound1 q
      · rfl
      · simp [AtMost, c] at h
    simp only [AtMost, hq] at h
    refine All.bind (P := fun r => r.2.votes = []) ?_ fun r hr => ih r.1 (h r.1) r.2 hr
    cases q with
    | round1 => cases hq
    | ro q => exact fun _ => e
    | sign => exact all_then fun _ => e
    | check => simp only [Static.oracles]; split; exact e; exact all_then fun _ => e
    | presign =>
      simp only [Static.oracles]; split; exact e
      split; exact all_then fun _ => e
      exact all_then fun _ => all_then fun _ => all_then fun _ => all_then fun _ => all_then fun _ => e
    | round2 =>
      simp only [Static.oracles]; split; exact e
      split; exact e
      refine all_then fun _ => ?_
      split; exact e
      exact all_then fun _ => e

theorem quiet_simulate {S S' σ α} {c : S'.Q → Bool} {h : Handler S S' σ} (H : ∀ q s, (h q s).AtMost c 0) (p : Prog S α) (s) :
    (p.simulate h s).AtMost c 0 := by
  induction p generalizing s with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i s
  | query q k ih => exact AtMost.bind (n := 0) (m := 0) (H q s) fun r => ih r.1 r.2

theorem empty_streams {α} (p : Prog Streams α) (h : p.AtMost (fun n : Nat => n != 0) 0) (g g' : (n : Nat) → Prog Sig.empty (BitVec n)) (f) :
    (p.lift (S := Streams) g).expect f = (p.lift (S := Streams) g').expect f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (fun x => sumFin _ x / _) (funext fun i => ih i (h i))
  | query q k ih =>
    obtain rfl : q = (0 : Nat) := by
      refine Decidable.by_contra fun c => ?_
      simp only [AtMost] at h
      rw [ite_eq_left (by simpa using c)] at h
      exact absurd h.1 (by decide)
    have one (g : Prog Sig.empty (BitVec 0)) (F : BitVec 0 → Rat) : g.expect F = F 0 :=
      (expect_congr_on (all_of_forall (P := (· = 0)) (fun _ => BitVec.of_length_zero) g) (g := fun _ => F 0) fun _ e => congrArg F e).trans (expect_const _ _)
    show ((g 0).bind _).expect f = ((g' 0).bind _).expect f
    rw [expect_bind, expect_bind, one, one]
    exact ih _ (h _)

/-- The bound for an adversary that makes no request, and outputs nothing against mute simulators. -/
theorem bound_mute (hD : D.Standard) {A : Adversary D.C} (hA : A.Bounded 0 0)
    (hF : ∀ pk sh, All (fun r => r.2 = []) (D.forger (mute D.C) A pk sh)) (strong) {η} (hη : 0 ≤ η) :
    D.bound (mute D.C) strong A 0 η = (1 + η) * (((173 * (D.qp + 1) : Nat) : Rat) / 2 ^ 128) := by
  have ctr : advCtr D.counter η (D.distinguisher (mute D.C) strong A) = 0 := by
    have q : (D.distinguisher (mute D.C) strong A).AtMost (fun n : Nat => n != 0) 0 := by
      refine AtMost.map (quiet_simulate (fun m s => AtMost.map ?_ _) _ _) _
      unfold Scenario.record
      dsimp only
      split
      · split
        · trivial
        refine fun _ _ => ?_
        simp only [bind_eq, pure_eq, pure_bind']
        split
        · exact fun _ => trivial
        · trivial
      · trivial
    have nn : 0 ≤ ((D.distinguisher (mute D.C) strong A).lift (S := Streams) bits).prob := expect_nonneg _ fun _ => by split <;> decide
    have := Rat.mul_nonneg hη nn
    rw [advCtr, Prog.prob, empty_streams _ q _ bits, ← Prog.prob, Rat.max_def]
    split <;> grind
  have pre : probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger (mute D.C) A))) = 0 := by
    refine prob_zero (all_lift _ ?_)
    unfold Ctx.preGame Static.reduction
    refine all_then fun kp => All.bind (All.simulate (P := fun x : Bits × Bits => x.2 = []) ?_ _ _) ?_
    · refine all_then fun share => All.bind ((((hF _ _).simulate _ _).simulate _ _).simulate _ _) ?_
      rintro ⟨r, l⟩ h
      simp only [pure_eq, all_pure, show r.1.1.2 = [] from h]; rfl
    · rintro ⟨⟨msg, σ⟩, s⟩ (rfl : σ = [])
      have : Signature.parse D.C.P [] = none := by
        obtain ⟨s, T, b, e, -⟩ := hD
        rw [e]; cases s <;> rfl
      simp [Ctx.verifyBits', this]
  have exp : All (· = false) (Static.experiment D.setup strong (D.forger (mute D.C) A)) := by
    unfold Static.experiment Static.play
    refine All.bind (P := fun x : PK D.C.P × (Bits × List Bits) × (trio D.C).State => x.2.1.2 = []) (all_then fun _ => all_then fun _ => all_then fun _ => ((hF _ _).simulate _ _).bind fun _ h => h) ?_
    rintro ⟨pk, ⟨msg, σs⟩, s⟩ (rfl : σs = [])
    exact all_then fun _ => by simp
  have prf : Static.advPrf (G := trio D.C) D.H D.prf (Static.experiment D.setup strong (D.forger (mute D.C) A)) = 0 := by
    have a : All (· = false) (Static.withPrf D.prf (Static.experiment D.setup strong (D.forger (mute D.C) A))) := (exp.simulate _ _).bind fun _ h => h
    have b : All (· = false) (Static.withRandom (Static.experiment D.setup strong (D.forger (mute D.C) A))) := (exp.simulate _ _).bind fun _ h => h
    rw [Static.advPrf, probWith, probWith, prob_zero (all_lift _ a), prob_zero (all_lift _ b)]; grind
  have col : probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup (D.forger (mute D.C) A))) = 0 := by
    refine prob_zero (all_lift _ ?_)
    unfold Ctx.collisionGame Static.collisionFinder Static.withRandom Static.play
    refine All.bind (P := fun x : Bits × Bits => x.1 = x.2) ?_ ?_
    · let V (x : PK D.C.P × (Bits × List Bits) × (trio D.C).State) : Prop := x.2.2.votes = []
      refine All.bind (P := V) (All.bind (All.simulate (P := V) ?_ _ _) fun _ h => h) ?_
      · exact all_then fun _ => all_then fun _ => all_then fun _ =>
          (no_votes _ _ _ _ _ _ (forger_bounded D _ hA _ _).2.2.2.2.1 _ rfl).bind fun _ h => h
      · rintro ⟨pk, ⟨msg, σs⟩, s⟩ (h : s.votes = [])
        exact all_then fun _ => by simp [h]
    · rintro ⟨x, y⟩ (rfl : x = y)
      exact all_then fun _ => all_then fun _ => by simp
  rw [Scenario.bound, ctr, pre, prf, col]; grind

theorem leakBeatsBound : LeakBeatsBound := fun D hD => by
  refine ⟨careful_bounded, fun strong => ⟨fun _ => bound_mute hD careful_bounded forger_mute strong, fun hT hc hd hq hh hl => ?_⟩⟩
  rw [(leakyProtocolLoses D hD hT hc hd hq hh hl).2, playIsTheGame]
  simp only [prob_eq, play, Scenario.drawOwner, hd, ite_true, Group.deal, bind_eq, pure_eq, expect_bind, expect_pure]
  have const {α} {x : Prog Sig.empty α} {f : α → Rat} {c : Rat} (h : All (fun a => f a = c) x) : x.expect f = c :=
    (expect_congr_on h (f := f) (g := fun _ => c) fun _ e => e).trans (expect_const _ _)
  refine expect_congr_on Ctx.keyGen_valid fun key h => const (all_of_forall (fun ξ => const (all_of_forall (fun r => const ?_) _)) _)
  exact (W.all fun κ => w_careful (o := ⟨key.1, key.2, _⟩) (fine hD hT) hc hq hh hl ⟨h, ξ, r, rfl⟩ strong).mono fun r e => by rw [← e]

end Faest.Rep3.E2E.Sanity

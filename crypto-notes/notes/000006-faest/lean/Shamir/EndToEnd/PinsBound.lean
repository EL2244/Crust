import Shamir.EndToEnd.Pins
import Shamir.EndToEnd.Sanity
/-! With mute simulators the computational terms of the bound vanish. -/
namespace Faest.Shamir.E2E.Pins
open Rep3 (Output withHash)
open Rep3.E2E (slice advCtr)
open Rep3.E2E.Parse (At)
open Rep3.E2E.Sanity (prob_zero no_votes quiet_simulate empty_streams)
open Prog hiding pure bind
open List (range finRange)
open Thr.Once (all_then all_lift)
open Sanity
variable {D : Scenario} {κ : KeyFn D.G} {o : Owner D.G}

theorem w_thief' (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = []) (hq : 1 ≤ D.qp) (hl : ∀ job pk, D.protocol job pk = leaky)
    (valid : D.C.validKey o.pk o.k = true) {ξ r} (e : o.share = D.G.shareOf #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r) (strong) :
    W D κ (some o) (thief D (D.told (some o))) {} (fun _ => {}) fun out s n =>
      (∀ s' : Memory D.G, s'.votes = s.votes → s'.signed = s.signed → s'.started = s.started →
        D.wins (some o) strong out s' = (withHash D.H (D.C.sign' o.k o.pk [] 0)).isSome) ∧
      ∀ i, ∃ r, ((n (.presign (everyone D) [])).trace i).status = .output r := by
  have ⟨ok, lam⟩ := fine hD hT
  refine W.bind ((w_joins hD hc hq hl (finRange _) [] (List.nodup_finRange _) ⟨rfl, rfl, .inl rfl⟩ ⟨rfl, fun _ => by simp⟩).mono fun _ s n ⟨hs, hn⟩ => ?_)
  refine W.bind ((w_delivers _ _ hs).mono fun _ s n' ⟨hs, hn'⟩ => W.bind (W.ask rfl (all_pure.2 ?_)))
  have status (i) := leaky_status _ _ D.ids hn.1 (fun i => (ite_eq_left (List.mem_finRange i) ▸ hn.2 i :)) i
  rw [← hn'] at status
  have key : Checks.total (everyone D).first.toList (fun i => D.G.weight (everyone D).first.toList i * (⟨slice ((outputs (shown
      ((n' (.presign (everyone D) [])).view D.corrupted)) i).getD []) (D.C.P.lam * (everyone D).blockAt i) _⟩ : D.C.K)) = ⟨o.k⟩ := by
    have p := proper hD
    simp only [Batch.proper, decide_eq_true_eq] at p
    refine (Checks.total_congr fun i hi => congrArg _ ?_).trans
      (Checks.interp ok (sizes hD).1 (lam ▸ hD.2.2.1) #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r _ p.2.1 (by simp) 0 (by decide))
    have m : i ∈ (everyone D).signers := List.mem_finRange i
    simp only [outputs, shown, Net.view, status i, Option.getD_some, Scenario.honestInput, signerInput, ne_eq, not_true_eq_false, m,
      or_self, ite_false, ite_eq_left hi, ← e]
    rw [← Nat.zero_add (_ * _)]
    refine ((At.refl _).sliceK _ (by simp; omega)).trans ?_
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]; simp
  refine W.pure ⟨fun s' a b c => ?_, fun i => ⟨_, by simp only [update_same, Net.act, corrupted hc, Bool.false_eq_true, ite_false]; exact status i⟩⟩
  have hs : Sanity.Calm s' := ⟨a.trans hs.1, b.trans hs.2.1, by rw [c]; exact hs.2.2⟩
  simp only [Net.act, corrupted hc, Bool.false_eq_true, ite_false] at key ⊢
  simp only [key, Scenario.told, Option.map_some, Option.elim_some]
  cases h : withHash D.H (D.C.sign' o.k o.pk [] 0) with
  | none => simp [Scenario.wins]
  | some σ =>
    simp only [Ctx.sign', bind_eq, Rep3.E2E.Sanity.withHash_bind] at h
    have std : Rep3.E2E.Parse.Fits D.C := by
      obtain ⟨⟨s, T, b, e, lam⟩, -⟩ := hD
      exact (Rep3.E2E.Parse.standard (D := ⟨D.C, D.H, ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩, fun _ => [],
        fun _ => [], D.counter, true, 0, none, fun _ _ _ _ _ _ _ => .stop, none, 0⟩) ⟨s, T, b, e, lam⟩).2
    exact wins_fresh hc hs (Rep3.E2E.Sanity.Fine.verify ⟨ok, by rw [lam]; decide, std⟩ valid h)

theorem careful_bounded : (careful D).Bounded 0 0 := fun start => by
  have run (c : Call D.G → Bool) (h1 : ∀ a b d, c (.join a b d) = false) (h2 : ∀ a b d, c (.deliver a b d) = false)
      (h3 : ∀ a b d e, c (.send a b d e) = false) : (careful D start).AtMost c 0 := by
    have z {q} (h : c q = false) : (ask (S := Api D.G) q).AtMost c 0 := (atMost_ask (S := Api D.G) (p := c) q).mono (by simp [h])
    exact AtMost.bind (n := 0) (m := 0) (AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h1 ..)) fun _ =>
      AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h2 ..)) fun _ => AtMost.map (z (h3 ..)) _) fun _ => AtMost.map (z (h3 ..)) _
  constructor <;> exact run _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl

theorem move_mute (pk leak m s) : All (fun r => ∀ i, outputs r.1 i = none) (D.simulatedMove (mute D.G) pk leak m s) := by
  unfold Scenario.simulatedMove
  simp only [bind_eq]
  refine all_then fun I => ?_
  have fin (r : Option Output × Nat) (i) : outputs (shown ((D.simulatorOf (mute D.G) m.job I).elim (D.setUpView m.job I)
      fun sim => Scenario.released (sim.view I.history r.1) fun _ => r.1.map fun l => ⟨l.opened, fun _ => []⟩)) i = none := by
    unfold Scenario.simulatorOf
    cases I.streams with
    | none =>
      have := Fixed.setUpView_outputs D m.job I i
      simp only [outputs, shown, Option.map_none, Option.elim_none] at this ⊢
      cases e : (D.setUpView m.job I).status i <;> simp_all
    | some σ => rfl
  split <;> first | exact fin _ | exact all_then fun _ => fin _

theorem forger_mute (pk sh) : All (fun r => r.2 = []) (D.forger (mute D.G) (careful D) pk sh) := by
  unfold Scenario.forger careful
  simp only [bind_eq, pure_eq, simulate_bind, bind_assoc']
  refine all_then fun _ => all_then fun _ => ?_
  rw [simulate_ask]
  refine (move_mute _ _ _ _).bind fun r h => ?_
  simp only [simulate_pure, pure_bind', all_pure]
  rw [ite_eq_right fun a => by simpa [h] using List.all_eq_true.1 a D.someone (List.mem_finRange _)]

/-- The bound for an adversary that makes no request, and outputs nothing against mute simulators. -/
theorem bound_mute (hD : D.Standard) (len : ∀ job, D.length job = 0) {A : Adversary D.G} (hA : A.Bounded 0 0)
    (hF : ∀ pk sh, All (fun r => r.2 = []) (D.forger (mute D.G) A pk sh)) (strong) {η} (hη : 0 ≤ η) :
    D.bound (mute D.G) strong A 0 η = (1 + η) * (((203 * (D.qp + 1) : Nat) : Rat) / 2 ^ 128) := by
  have ctr : advCtr D.counter η (D.distinguisher strong A) = 0 := by
    have q : (D.distinguisher strong A).AtMost (fun n : Nat => n != 0) 0 := by
      refine AtMost.map (quiet_simulate (fun m s => AtMost.map ?_ _) _ _) _
      unfold Scenario.record
      dsimp only
      split
      · split
        · trivial
        refine AtMost.bind (n := 0) (m := 0) (AtMost.map (atMost_mapList (n := 0) fun _ _ => by exact fun _ _ => trivial) _) fun _ => ?_
        split
        · refine AtMost.map (AtMost.map (atMost_mapList (n := 0) fun _ _ => ?_) _) _
          exact (atMost_ask (S := Rep3.E2E.Streams) (p := fun n : Nat => n != 0) _).mono (by simp [len])
        · trivial
      · trivial
    have nn : 0 ≤ ((D.distinguisher strong A).lift (S := Rep3.E2E.Streams) bits).prob := expect_nonneg _ fun _ => by split <;> decide
    have := Rat.mul_nonneg hη nn
    rw [advCtr, Prog.prob, empty_streams _ q _ bits, ← Prog.prob, Rat.max_def]
    split <;> grind
  have pre : probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger (mute D.G) A))) = 0 := by
    refine prob_zero (all_lift _ ?_)
    unfold Ctx.preGame Static.reduction
    refine all_then fun kp => All.bind (All.simulate (P := fun x : Bits × Bits => x.2 = []) ?_ _ _) ?_
    · refine all_then fun share => All.bind ((((hF _ _).simulate _ _).simulate _ _).simulate _ _) ?_
      rintro ⟨r, l⟩ h
      simp only [pure_eq, all_pure, show r.1.1.2 = [] from h]; rfl
    · rintro ⟨⟨msg, σ⟩, s⟩ (rfl : σ = [])
      have : Signature.parse D.C.P [] = none := by
        obtain ⟨⟨s, T, b, e, -⟩, -⟩ := hD
        unfold Scenario.C; rw [e]; cases s <;> rfl
      simp [Ctx.verifyBits', this]
  have exp : All (· = false) (Static.experiment D.setup strong (D.forger (mute D.G) A)) := by
    unfold Static.experiment Static.play
    refine All.bind (P := fun x : PK D.C.P × (Bits × List Bits) × D.G.State => x.2.1.2 = []) (all_then fun _ => all_then fun _ => all_then fun _ => ((hF _ _).simulate _ _).bind fun _ h => h) ?_
    rintro ⟨pk, ⟨msg, σs⟩, s⟩ (rfl : σs = [])
    exact all_then fun _ => by simp
  have prf : Static.advPrf (G := D.G) D.H D.prf (Static.experiment D.setup strong (D.forger (mute D.G) A)) = 0 := by
    have a : All (· = false) (Static.withPrf D.prf (Static.experiment D.setup strong (D.forger (mute D.G) A))) := (exp.simulate _ _).bind fun _ h => h
    have b : All (· = false) (Static.withRandom (Static.experiment D.setup strong (D.forger (mute D.G) A))) := (exp.simulate _ _).bind fun _ h => h
    rw [Static.advPrf, probWith, probWith, prob_zero (all_lift _ a), prob_zero (all_lift _ b)]; grind
  have col : probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup (D.forger (mute D.G) A))) = 0 := by
    refine prob_zero (all_lift _ ?_)
    unfold Ctx.collisionGame Static.collisionFinder Static.withRandom Static.play
    refine All.bind (P := fun x : Bits × Bits => x.1 = x.2) ?_ ?_
    · let V (x : PK D.C.P × (Bits × List Bits) × D.G.State) : Prop := x.2.2.votes = []
      refine All.bind (P := V) (All.bind (All.simulate (P := V) ?_ _ _) fun _ h => h) ?_
      · exact all_then fun _ => all_then fun _ => all_then fun _ =>
          (no_votes _ _ _ _ _ _ (forger_bounded D _ hD hA _ _).2.2.2.2.1 _ rfl).bind fun _ h => h
      · rintro ⟨pk, ⟨msg, σs⟩, s⟩ (h : s.votes = [])
        exact all_then fun _ => by simp [h]
    · rintro ⟨x, y⟩ (rfl : x = y)
      exact all_then fun _ => all_then fun _ => by simp
  rw [Scenario.bound, ctr, pre, prf, col, (findersNeedSimulators D _ (fun _ _ _ _ _ _ _ => by simp [mute, Frame.collides]) strong).1]; grind

theorem leakBeatsBound : LeakBeatsBound := fun D hD len => by
  refine ⟨careful_bounded, fun strong => ⟨fun _ => bound_mute hD len careful_bounded forger_mute strong, fun hT hc hd hq hl => ?_⟩⟩
  rw [(leakyProtocolLoses D hD hT hc hd hq hl).2]
  simp only [Scenario.advantage, Scenario.experiment, bind_eq, pure_eq, simulate_bind, simulate_owner, simulate_pure, bind_assoc', pure_bind']
  simp only [prob_eq, Scenario.drawOwner, hd, ite_true, Group.deal, bind_eq, pure_eq, expect_bind, expect_pure]
  have const {α} {x : Prog Sig.empty α} {f : α → Rat} {c : Rat} (h : All (fun a => f a = c) x) : x.expect f = c :=
    (expect_congr_on h (f := f) (g := fun _ => c) fun _ e => e).trans (expect_const _ _)
  refine expect_congr_on Ctx.keyGen_valid fun key h => const (all_of_forall (fun ξ => const (all_of_forall (fun r => const ?_) _)) _)
  refine (W.all (Q := fun out s => D.wins (some ⟨key.1, key.2, D.G.shareOf #v[⟨key.1⟩, ξ, ξ ^ 3 + ξ * ⟨key.1⟩] r⟩) strong out s =
    (withHash D.H (D.C.sign' key.1 key.2 [] 0)).isSome) fun κ => ?_).mono fun r e => by rw [← e]
  refine W.bind ((w_thief' (o := ⟨key.1, key.2, _⟩) hD hT hc hq hl h rfl strong).mono fun out s n ⟨a, b⟩ => W.bind (W.ask rfl (all_pure.2 (W.pure ?_))))
  rw [ite_eq_left (List.all_eq_true.2 fun i _ => ?_)]
  · exact a _ rfl rfl rfl
  obtain ⟨r, e⟩ := b i
  simp only [outputs, shown, Net.view, Net.act, corrupted hc, Bool.false_eq_true, ite_false, e]; rfl

end Faest.Shamir.E2E.Pins

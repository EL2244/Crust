import Rep3.Spec.Example
import Rep3.EndToEnd.StreamBudget
import Rep3.EndToEnd.StreamLengths
import Potluck.LevelsIdle
/-! The theorems of `Rep3/Spec/Example.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open Levels

theorem example_of (D : Scenario) (M A qs strong) (hD : D.Standard) (hA : Adversary.Bounded A (2 ^ 64) qs) (hq : qs + D.qp ≤ 2 ^ 32)
    {n} (hn : M.ReadsAtMost n) (hb : n * (D.qp + 1) ≤ 2 ^ 54) {c x : Rat} (hc : (c, x) ∈ [(28, 30.03), (35, 37.03)])
    (h : D.Assumed M strong A c) : D.bound M strong A (2 ^ 64) (1 / 2 ^ 11) ≤ x / 2 ^ 48 := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
  obtain ⟨r1, r2⟩ := resources D M hD A _ _ hA
  obtain ⟨h1, h2, h3, h4⟩ := h
  have pr : D.Priced M blocks n n := ⟨by have := hn.1; unfold blocks; omega, fun b nonce _ _ => by
    have := hn.2 b nonce
    rw [Nat.mul_assoc] at this; unfold blocks; omega⟩
  have sp := (distinguisher_spends pr strong A).mono (m := 2 ^ 54) (by rw [Nat.mul_succ] at hb; omega)
  have w : D.C.W ≤ 2 ^ 21 := by
    obtain ⟨s, T, b, e, -⟩ := hD
    rw [e]
    show (faest s (T0 _) false).W ≤ _
    clear e T; cases s <;> decide +kernel
  have t {n} (hn : n ≤ 2 ^ 32) : (D.C.total (2 ^ 64) (2 ^ 80) n : Rat) ≤ (2 ^ 80 + 2 ^ 65 : Nat) := by
    have := Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.add_le_add_left w (2 ^ 10))
    exact Levels.cast (by unfold Ctx.total; omega)
  have t0 := t (Nat.le_refl _)
  have a1 := Rat.le_trans (h1 ((r1 strong).mono (by omega)) sp) (div (two _) (add (Levels.mul (by decide +kernel) t0) Rat.le_refl))
  have a2 := Rat.le_trans (h2 qs D.qp fun pk => ⟨(r2 pk).1.mono (by split <;> omega), (r2 pk).2⟩) (div (two _) (Levels.mul (by rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide +kernel) (t hq)))
  have a3 := Rat.le_trans h3 (div (two _) (pow_le_pow_of_le nn t0 2))
  have a4 := Rat.le_trans h4 (div (two _) (Rat.mul_le_mul_of_nonneg_right (add t0 Rat.le_refl) (by decide +kernel)))
  have a5 := div (two 128) (Levels.cast (show 173 * (D.qp + 1) + 2 ^ 64 ≤ 173 * (2 ^ 32 + 1) + 2 ^ 64 by omega))
  exact Rat.le_trans (add a1 (Levels.mul (by decide +kernel) (add (add (add a2 a3) a4) a5)))
    (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel)

theorem e2eExample : Example := fun D L hD v A qs hA strong _ hq _ hn hb =>
  have u := unforgeable D L hD v A _ qs hA strong (1 / 2 ^ 11) (by decide +kernel)
  ⟨fun h => Rat.le_trans u (example_of (D.running L) _ A qs strong hD hA hq hn hb (.head _) h),
    fun h => Rat.le_trans u (example_of (D.running L) _ A qs strong hD hA hq hn hb (.tail _ (.head _)) h)⟩

theorem with_zero {m} (H) {p : Prog (RO m) Bool} (h : All (· = false) p) : probWith H p ≤ 0 := prob_zero (all_lift h _)

theorem votes_stay {G : Group} (E : Static.Setup G) (k pk lbl share) {α} (X : Prog (Static.Api G) α) (h : X.AtMost Static.Call.isRound1 0)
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
    | sign => exact all_any _ fun _ => e
    | check => simp only [Static.oracles]; split; exact e; exact all_any _ fun _ => e
    | presign =>
      simp only [Static.oracles]; split; exact e
      split; exact all_any _ fun _ => e
      exact all_any _ fun _ => all_any _ fun _ => all_any _ fun _ => all_any _ fun _ => all_any _ fun _ => e
    | round2 =>
      simp only [Static.oracles]; split; exact e
      split; exact e
      refine all_any _ fun _ => ?_
      split; exact e
      exact all_any _ fun _ => e

theorem assumed_silent (D : Scenario) (hD : D.Standard) (M strong) {A : Adversary D.C} {qs} (hA : A.Bounded 0 qs)
    (out : ∀ start, All (· = ([], [])) (A start)) : D.Assumed M strong A := by
  have F (pk sh) : All (· = ([], [])) (D.forger M A pk sh) := all_any _ fun _ => ((out _).simulate _ _).bind fun _ h => h
  have len : ([] : Bits).length ≠ D.C.P.sigLen := by
    obtain ⟨s, T, b, e, -⟩ := hD
    rw [e]; show 0 ≠ s.params.sigLen
    clear e T; cases s <;> decide
  have p (n) := Rat.le_of_lt (two n)
  refine ⟨fun _ _ => gap (prob_zero (all_lift (all_run ?_ _ _) _)) (prob_nn _) (by decide +kernel) (Ctx.rat_div_nn ?_ (p _)),
    fun _ _ _ => Rat.le_trans (with_zero _ ?_) (Ctx.rat_div_nn (Rat.mul_nonneg (by decide) nn) (p _)),
    Rat.le_trans (with_zero _ ?_) (Ctx.rat_div_nn (Rat.pow_nonneg nn) (p _)), ?_⟩
  · exact all_any _ fun o => (((out _).simulate _ _).simulate _ _).bind fun r hr => by simp [Scenario.wins, hr]
  · exact Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) nn) (by decide)
  · refine all_any _ fun kp => (All.simulate (P := (· = ([], []))) ?_ _ _).bind fun r hr => ?_
    · refine all_any _ fun sh => ((((F _ _).simulate _ _).simulate _ _).simulate _ _).bind fun r hr => ?_
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := r
      subst hr; rfl
    · simp [hr, Ctx.verifyBits', Signature.parse_eq_none.2 len]
  · refine All.bind (P := fun r => r.1 = r.2) ?_ fun r hr => all_any _ fun _ => all_any _ fun _ => by simp [hr]
    refine All.bind (P := fun r => r.2.2.votes = []) ((All.simulate ?_ _ _).bind fun _ h => h) fun r hr => all_any _ fun _ => by simp [hr]
    exact all_any _ fun _ => all_any _ fun _ => all_any _ fun _ =>
      (votes_stay _ _ _ _ _ _ (forger_bounded D M hA _ _).2.2.2.2.1 _ rfl).bind fun _ h => h
  · have e : All (· = false) (Static.experiment D.setup strong (D.forger M A)) := by
      refine All.bind (P := fun r => r.2.1 = ([], [])) ?_ fun r hr => all_any _ fun _ => by simp [hr, Group.wins]
      exact all_any _ fun _ => all_any _ fun _ => all_any _ fun _ => ((F _ _).simulate _ _).bind fun r hr => hr
    have a := with_zero D.H (all_run e (Static.realPrf D.prf) [])
    have b : 0 ≤ probWith D.H (Static.withRandom (Static.experiment D.setup strong (D.forger M A))) := prob_nn _
    refine Rat.le_trans (show _ - _ ≤ 0 from ?_) (Ctx.rat_div_nn (Rat.mul_nonneg (Rat.add_nonneg nn (by decide +kernel)) (by decide +kernel)) (p _))
    exact (by grind : ∀ x y : Rat, x ≤ 0 → 0 ≤ y → x - y ≤ 0) _ _ a b

theorem exampleHypotheses : ExampleHypotheses := fun D L hD _ _ _ hA strong =>
  assumed_silent (D.running L) hD _ strong hA fun _ => all_any _ fun _ => rfl

open Classical in
/-- Some valid key, if there is one. -/
noncomputable def someKey (C : Ctx) (pk : PK C.P) : C.Key := if h : ∃ k, C.validKey pk k = true then h.choose else 0

noncomputable def searcher (D : Scenario) : Adversary D.C := fun start =>
  let pk := start.elim ⟨0, 0⟩ (·.1)
  .pure ([], ((withHash D.H (D.C.sign' (someKey D.C pk) pk [] 0)).map Signature.toBits).toList)

theorem searcher_wins (D : Scenario) (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = none) (hd : D.dealt = true)
    (found : ∀ k pk, (withHash D.H (D.C.sign' k pk [] 0)).isSome = true) (strong) : All (· = true) (D.experiment strong (searcher D)) := by
  simp only [Scenario.experiment, Scenario.drawOwner, hd, ite_true, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine Ctx.keyGen_valid.bind fun key h => all_any _ fun share => ?_
  have ex : ∃ k, D.C.validKey key.2 k = true := ⟨_, h⟩
  have v : D.C.validKey key.2 (someKey D.C key.2) = true := by rw [someKey, dite_eq_left ex]; exact ex.choose_spec
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 (found (someKey D.C key.2) key.2)
  simp only [searcher, Scenario.told, Option.map_some, Option.elim_some, e, simulate_pure, pure_bind', all_pure, Option.toList_some]
  simp only [Ctx.sign', bind_eq, Sanity.withHash_bind] at e
  exact Sanity.wins_fresh (o := ⟨key.1, key.2, share⟩) (Sanity.hasKey_dealt hc) rfl nofun nofun ((Sanity.fine hD hT).verify v e)

theorem prob_one {p : Prog Sig.empty Bool} (h : All (· = true) p) : p.prob = 1 :=
  (expect_congr_on h (g := fun _ => 1) fun _ e => by simp [e]).trans (expect_const _ _)

def usesKey {G : Group} : Static.PrfQ G → Bool | .ro _ => false | _ => true

theorem no_key {G : Group} (F : Static.Prf G) {α} (p : Prog (Static.PrfSig G) α) (h : p.AtMost usesKey 0) :
    Static.withPrf F p = Static.withRandom p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i (h i))
  | query q k ih =>
    cases q with
    | ro q => exact congrArg (Prog.query (S := G.C.O) q) (funext fun r => ih r (h r))
    | coins => exact absurd h.1 (by decide)
    | mask => exact absurd h.1 (by decide)

theorem hashing0 {G : Group} {α} (p : Prog G.C.O α) : (Static.hashing p).AtMost usesKey 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact ih

theorem silent0 {S S' σ α} {p : Prog S α} (h : p.AtMost (fun _ => true) 0) (g : Handler S S' σ) (s c) : (p.simulate g s).AtMost c 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact absurd h.1 (by decide)

theorem searcher_assumed (D : Scenario) (M strong) (win : All (· = true) (D.experiment strong (searcher D))) :
    D.Assumed M strong (searcher D) (2 ^ 48) := by
  have hA : (searcher D).Bounded 0 0 := fun _ => ⟨trivial, trivial⟩
  have p (n) := Rat.le_of_lt (two n)
  have d : All (· = true) (D.distinguisher M strong (searcher D)) := (win.simulate _ _).bind fun _ h => h
  refine ⟨fun _ _ => ?_, fun qs qp _ => Rat.le_trans (b := 1) (expect_le _ fun _ => by split <;> decide) ?_, Rat.le_trans (with_zero _ ?_) (Ctx.rat_div_nn (Rat.pow_nonneg nn) (p _)), ?_⟩
  · rw [advCtr, prob_one (all_lift d _), prob_one (all_lift d _), show max 0 (1 - (1 + 1 / 2 ^ 11) * 1 : Rat) = 0 by decide +kernel]
    exact Ctx.rat_div_nn (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) nn) (by decide)) (p _)
  · exact Rat.le_trans (by decide +kernel) (div (two 128) (Levels.mul (by decide +kernel)
      (Levels.cast (show 2 ^ 80 ≤ D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) by unfold Ctx.total; omega))))
  · refine All.bind (P := fun r => r.1 = r.2) ?_ fun r hr => all_any _ fun _ => all_any _ fun _ => by simp [hr]
    refine All.bind (P := fun r => r.2.2.votes = []) ((All.simulate ?_ _ _).bind fun _ h => h) fun r hr => all_any _ fun _ => by simp [hr]
    exact all_any _ fun _ => all_any _ fun _ => all_any _ fun _ =>
      (votes_stay _ _ _ _ _ _ (forger_bounded D M hA _ _).2.2.2.2.1 _ rfl).bind fun _ h => h
  · have k : (Static.experiment D.setup strong (D.forger M (searcher D))).AtMost usesKey 0 :=
      Thr.Count.bind0 (Thr.Count.bind0 (Thr.Count.keyGen0 _) fun _ => Thr.Count.bind0 (hashing0 _) fun _ => Thr.Count.bind0 (Thr.Count.deal0 _ _) fun _ =>
        (silent0 ((Count.generated0 D ..).map _) _ _ _).map _) fun _ => (hashing0 _).map _
    rw [Static.advPrf, no_key _ _ k, Rat.sub_self]
    exact Ctx.rat_div_nn (Rat.mul_nonneg (Rat.add_nonneg nn (by decide +kernel)) (by decide +kernel)) (p _)

theorem exampleNeedsAssumed : ExampleNeedsAssumed := by
  obtain ⟨T, ok, -, -, menu⟩ := (tuningsExist .em128f rfl).2 true
  let C := faest .em128f T true
  let D : Scenario :=
    { C, retries := 63, H := fun q => if q.tag = .H5 then shakeHash _ q else 0, seedLabel := fun _ => [], pairLabel := fun _ => []
      counter := .ofNat 128, dealt := true, prf := ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩
      helper := none, protocol := fun _ _ _ _ _ _ _ => .stop, corrupt := none, qp := 2 ^ 32 }
  have shake : IsShake D.H := fun _ => by simp only [D, ite_true]
  obtain ⟨hD, -⟩ := menu D rfl shake
  obtain ⟨L, v, short⟩ : ∃ L, D.ValidMenu L ∧ (D.simulation L).ReadsAtMost (2 ^ 21) :=
    ⟨_, (streamsAreShort D .em128f T true rfl rfl shake (show 63 < 64 by decide) (fun _ => false) (plain .em128f) (fun _ _ _ => plain_fits _) (2 ^ 30 < Three.packedSize ·)
        fun _ => by simp only [decide_eq_true_eq]; omega).1,
      show 2 ^ 26 ≤ _ by decide, fun b _ => Nat.mul_le_mul_right b.size (show 2 ^ 27 * 1 ≤ _ by decide)⟩
  refine ⟨D, L, hD, v, rfl, rfl, short, binary_injective (by decide), searcher (D.running L), fun _ => ⟨trivial, trivial⟩, fun strong => ?_⟩
  suffices found : ∀ k pk, _ from have w := searcher_wins (D.running L) hD ok rfl rfl found strong
    ⟨searcher_assumed _ _ _ w, prob_one (p := (((D.running L).experiment strong _).simulate _ _).bind (.pure ·.1)) ((w.simulate _ _).bind fun _ h => h)⟩
  intro k pk
  have zero : C.admissible 0 = true := show (faest .em128f (T0 _) false).admissible 0 = true by decide +kernel
  have g (ch2 a mu) : (withHash D.H (C.challenge ch2 a mu)).isSome = true := by
    rw [Ctx.challenge, show 2 ^ 32 = (2 ^ 32 - 1) + 1 from rfl]
    generalize 2 ^ 32 - 1 = n
    rw [Ctx.grind', Sanity.withHash_bind, show withHash D.H (C.hash .H23 _ C.P.lam) = (0 : C.Key) from by simp [Ctx.hash, ask, withHash, D],
      ite_eq_left zero]
    rfl
  show (withHash D.H (C.sign' k pk [] 0)).isSome = true
  simp only [Ctx.sign', Ctx.finish, bind_eq, Sanity.withHash_bind, pure_eq, withHash, Option.isSome_map, g]

end Faest.Rep3.E2E

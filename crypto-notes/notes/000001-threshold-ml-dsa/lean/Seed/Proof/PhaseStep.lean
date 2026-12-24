import Seed.Proof.PhaseMono
/-! # One move keeps what a member's state says, and its post says what it should -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

variable {j : F} {m n : Member F w.τ} {x : Step → F → Option (Got F w.τ)} {s : Step}
  {b : Body F w.τ} {ps : F → Option (Part F w.τ)} {sl : F → Option (Slice F w.τ)}
/-- Each post of the delivery counts for m. -/
def Heard (σ : w.State) (m : Member F w.τ) (x : Step → F → Option (Got F w.τ)) : Prop :=
  ∀ s i a, x s i = some a → a.1.step = s ∧ Sig σ i (context w.plan m s) a.1

theorem Heard.quorum (hx : Heard σ m x) {g} (h : w.plan.T ≤ votes w.plan m x g) : Quorum σ (nameOf w.plan m) g :=
  ⟨_, filter_subset _ _, h, fun _ hi => let ⟨_, e⟩ := (mem_filter.1 hi).2; (hx _ _ _ e).2⟩
theorem decoded_of {M : Type} [AddCommGroup M] [Module F M] {dec : (F → Option M) → Option (F → M)} (hd : Sound f dec)
    {u W} (h : dec u = some W) {nm : w.τ.Name} {Q : F → Prop}
    (hQ : ∀ i, u i = some (W i) → i ∈ w.act nm ∧ (i ∈ σ.exposed ∨ Q i)) : Decoded σ nm W Q :=
  let ⟨h1, J, h2, h3⟩ := hd u W h
  ⟨h1, J, fun i hi => (hQ i (h3 i hi)).1, h2, fun i hi => (hQ i (h3 i hi)).2⟩
theorem Heard.squares (hw : w.Ok N B η) (hx : Heard σ m x) {W} (h : w.plan.decCol none (resultsIn w.plan m x) = some
    W) :
    SquaresOk σ (countedOf w.plan m, trim w.plan W) :=
  ⟨W, rfl, decoded_of (hw.sound.2 none) h fun _ hi => let ⟨h1, rd, _, e⟩ := resultsIn_eq hi
    ⟨h1, (hx _ _ _ e).2.imp id fun a => ⟨rd, a⟩⟩⟩
theorem Heard.digits (hw : w.Ok N B η) (hx : Heard σ m x) {W} (h : w.plan.decDigits (digitsIn w.plan m x) = some W) :
    DigitsOk σ (countedOf w.plan m, m.squares.getD 0) (W 0) :=
  ⟨W, rfl, decoded_of hw.sound.1 h fun _ hi => let ⟨h1, _, e⟩ := digitsIn_eq hi; ⟨h1, (hx _ _ _ e).2⟩⟩
theorem Good.shares_eq (hg : Good z σ j m) {i : F} (h : (m.shares i).isSome) :
    m.shares i = sharesC z (countedOf w.plan m) j i := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨d, h1, h2⟩ := hg.shares i u hu
  rw [hu, ← h2]
  change _ = ((m.held i).map _).bind _
  rw [h1]
  rfl
theorem Heard.allGood (hx : Heard σ m x) (hg : Good z σ j m) (hl : m.last = some .state) (h : AllSaid w.plan m x) :
    AllGood σ (countedOf w.plan m) := by
  refine ⟨(hg.joins (hg.dealt (by simp [Member.rank, hl, Step.rank]) (by simp [Member.rank, hl, Step.rank]))).1,
    fun i hi => ?_, fun i hi => ?_⟩
  · change (m.held i).map _ = none
    cases e : m.held i with
    | none => rfl
    | some d => exact absurd (hg.held i d e).1 hi
  · obtain ⟨-, d, hd, h⟩ := h i hi
    refine ⟨d, by change (m.held i).map _ = _; rw [hd]; rfl, fun k hk => ?_⟩
    obtain ⟨u, a, e1, e2⟩ := h k hk
    exact (hx _ _ _ e1).2.imp id fun l => ⟨u, l, e2⟩
theorem acc_receive {i : F} {r} (h : receive w.plan (raw z) (env0 z j) m x i = some r) (h2 : r.2.2 = true) :
    acc z (runOf w.plan m) i j r.1 = r.2.1 := by
  obtain ⟨-, u, v, -, ⟨e, h⟩ | ⟨e, h1, h⟩ | ⟨-, -, h⟩⟩ := receive_eq h
  · obtain rfl : i = j := e
    rw [h, acc, if_pos rfl]; rfl
  · rw [h, acc, if_neg (show i ≠ j from e), ← show u = r.1.1 j from h1]; rfl
  · rw [h] at h2; cases h2

theorem came_eq {u : w.τ.SliceD} {a c} (h : Came w.plan u a c) : c = u := h.elim id fun h => h.1.trans h.2.2.symm
theorem SeenIn.keep {t c} (h : SeenIn w m t c) (h1 : n.batch = m.batch) (h2 : n.out = m.out)
    (h3 : m.joins.isSome → n.joins = m.joins) : SeenIn w n t c := by
  have e1 : nameOf w.plan n = nameOf w.plan m := by unfold nameOf; rw [h1, h2]
  have e2 : m.joins.isSome → runOf w.plan n = runOf w.plan m := fun a => by
    simp only [runOf, frameOf, Frame.run, e1, h3 a]
  cases t <;> simp only [SeenIn] at h ⊢
  all_goals first | exact e1 ▸ h | exact ⟨h3 h.1 ▸ h.1, e2 h.1 ▸ h.2⟩
theorem Good.ranks (hg : Good z σ j m) : Ranks m :=
  ⟨hg.1, hg.2, hg.3, hg.4, hg.5, hg.6, hg.7, fun h => let ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    (hg.squares u hu).1, fun h => let ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    (hg.digits u hu).1⟩
theorem good_move (hw : w.Ok N B η) (hg : Good z σ j m) (hx : Heard σ m x)
    (hown : ∀ d a, x .deal j = some (.deal d, a) → d = tdeal z (runOf w.plan m) j (w.seed (nameOf w.plan m) j))
    (hm : Move w.plan (raw z) (env0 z j) m x n s b ps sl) (hnew : (j, context w.plan n s, b) ∈ σ.log) :
    Good z σ j { n with last := some s } := by
  have hb := hm.basic
  have ha : active w.plan n = active w.plan m := by unfold active; rw [hb.2.1]
  have seen : ∀ t i c u, n.seen t i = some (c, u) → u.step = t ∧ t.rank ≤ s.rank ∧ i ∈ active w.plan n ∧
      Sig σ i c u ∧ SeenIn w n t c := fun t i c u h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hg.seen t i c u (hm.seen.1 ▸ h)
    refine ⟨h1, h2.trans hb.2.2.2.1.le, ha ▸ h3, h4, h5.keep hb.1 hb.2.1 fun e => hm.keeps.1 e ?_⟩
    by_contra c
    rw [hg.fresh (by omega)] at e
    cases e
  have mine : j ∈ active w.plan n := by
    rw [ha]
    cases hl : m.last with
    | some t => exact hg.mine (by rw [Member.rank, hl]; cases t <;> decide)
    | none => cases hm <;> first | assumption | simp_all
  have dug : n.digits.isSome → n.went := fun a => by
    cases hm with
    | deal n _ _ _ e => subst e; exact hg.dug a
    | digits => rfl
    | spreadKeys W _ _ hl => exact hg.went.2 (by rw [Member.rank, hl]; decide)
    | _ => exact hg.dug a
  have r0 := hg.ranks
  have r := hm.ranks r0
  suffices h : (n.joins.isSome → RunOk σ (runOf w.plan n) ∧ j ∈ active w.plan n) ∧
      (∀ i d, n.held i = some d → i ∈ active w.plan n ∧ Sig σ i (.run (runOf w.plan n)) (.deal d) ∧
        (i = j → d = tdeal z (runOf w.plan n) j (w.seed (nameOf w.plan n) j))) ∧
      (∀ i y, n.shares i = some y → ∃ d, n.held i = some d ∧ acc z (runOf w.plan n) i j d = some y) ∧
      (∀ a ∈ n.values, a = valuesC z (countedOf w.plan n) j ∧ AllGood σ (countedOf w.plan n) ∧
        ∀ i ∈ active w.plan n, (n.shares i).isSome) ∧
      (∀ y ∈ n.squares, SquaresOk σ (countedOf w.plan n, y)) ∧
      (n.went → ∃ y ∈ n.squares, Quorum σ (nameOf w.plan n) (some (countedOf w.plan n, y))) ∧
      (∀ ω ∈ n.digits, DigitsOk σ (countedOf w.plan n, n.squares.getD 0) ω) ∧
      (s = .reveal → Quorum σ (nameOf w.plan n) none ∧ (j, .name (nameOf w.plan n), .reveal (w.seed (nameOf w.plan n)
          j)) ∈ σ.log) ∧
      (n.joins.isSome → s.rank ≤ 10 → (j, Ctx.run (runOf w.plan n),
        Body.deal (tdeal z (runOf w.plan n) j (w.seed (nameOf w.plan n) j))) ∈ σ.log) by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, h1, h2, h3, h4, fun u hu => ⟨r.8 (Option.isSome_of_mem hu),
      h5 u hu⟩, h6, fun u hu => ⟨r.9 (Option.isSome_of_mem hu), h7 u hu⟩, seen,
      fun e => (h8 (Option.some.inj e)).1, fun c hc => hg.left c (hb.1 ▸ hc), fun e _ e' => h9 e e',
      fun e => (h8 (Option.some.inj e)).2, fun _ => mine, dug⟩
  have g1 := hg.joins; have g2 := hg.held; have g3 := hg.shares; have g4 := hg.values
  have g5 := fun u h => (hg.squares u h).2
  have g6 := hg.gone
  have g7 := fun u h => (hg.digits u h).2
  have g8 : m.joins.isSome → s.rank ≤ 10 → (j, Ctx.run (runOf w.plan m),
      Body.deal (tdeal z (runOf w.plan m) j (w.seed (nameOf w.plan m) j))) ∈ σ.log := fun e e' =>
    hg.logged e (by by_contra c; rw [hg.fresh (by omega)] at e; cases e) (by have := hb.2.2.2.1; omega)
  have low : ∀ t, m.last = some t → (t.rank < 4 → m.values = none) ∧ (t.rank < 4 → m.squares = none) ∧
      (t.rank < 7 → ¬ m.went) ∧ (t.rank < 8 → m.digits = none) := fun t hl => by
    have e : m.rank = t.rank := by rw [Member.rank, hl]; rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h a => ?_, fun h => ?_⟩
    · exact Option.not_isSome_iff_eq_none.1 fun a => by have := (r0.spread a).1; omega
    · exact Option.not_isSome_iff_eq_none.1 fun a => by have := (r0.spread (r0.squares a)).1; omega
    · have := (r0.went.1 a).1; omega
    · exact Option.not_isSome_iff_eq_none.1 fun a => by have := r0.digits a; omega
  cases hm with
  | join => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | voidJoin => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | deal n hl h1 h2 hn =>
    subst hn
    obtain ⟨l1, l2, l3, l4⟩ := low _ hl
    obtain ⟨e1, e2⟩ := r.fresh' (.inr le_rfl)
    refine ⟨fun _ => ⟨⟨(r.act (show 1 ≤ 2 by decide)).1, (r.act (show 1 ≤ 2 by decide)).2, fun i hi => if_neg hi,
        fun i hi => ?_⟩,
      (joinsIn_eq h2).1⟩, fun i d h => absurd ((congrFun e1 i).symm.trans h) nofun,
      fun i d h => absurd ((congrFun e2 i).symm.trans h) nofun, fun u h => absurd ((l1 (by decide)).symm.trans h) nofun,
      fun u h => absurd ((l2 (by decide)).symm.trans h) nofun, fun h => absurd h (l3 (by decide)),
      fun u h => absurd ((l4 (by decide)).symm.trans h) nofun, nofun, fun _ _ => hnew⟩
    obtain ⟨ek, hk⟩ := Option.ne_none_iff_exists'.1 (h1 i hi)
    obtain ⟨-, a, e⟩ := joinsIn_eq hk
    exact ⟨ek, hk, (hx _ _ _ e).2⟩
  | state hl =>
    obtain ⟨l1, l2, l3, l4⟩ := low _ hl
    refine ⟨g1, fun i d h => ?_, fun i d h => ?_, fun u h => absurd ((l1 (by decide)).symm.trans h) nofun,
      fun u h => absurd ((l2 (by decide)).symm.trans h) nofun, fun h => absurd h (l3 (by decide)),
      fun u h => absurd ((l4 (by decide)).symm.trans h) nofun, nofun, g8⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hi, u, v, e, -⟩ := receive_eq hr
      exact ⟨hi, (hx _ _ _ e).2, fun ij => hown _ _ (ij ▸ e)⟩
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
      refine ⟨r.1, Option.map_eq_some_iff.2 ⟨r, hr, rfl⟩, (acc_receive (m := m) hr ?_).trans h⟩
      obtain ⟨-, u, v, -, ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩⟩ := receive_eq hr <;> rw [e] at h ⊢
      cases h
  | spread hl h1 =>
    refine ⟨g1, g2, g3, fun u h => ⟨?_, hx.allGood hg hl h1, fun i hi => (h1 i hi).1⟩, g5, g6, g7, nofun, g8⟩
    cases h
    exact valuesOf_congr fun i hi => hg.shares_eq (h1 i hi).1
  | voidState => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | gather => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | go W hl hW =>
    obtain ⟨-, -, l3, l4⟩ := low _ hl
    refine ⟨g1, g2, g3, g4, fun u h => ?_, fun h => absurd h (l3 (by decide)),
      fun u h => absurd ((l4 (by decide)).symm.trans h) nofun, nofun, g8⟩
    cases h
    exact hx.squares hw hW
  | voidGather => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | reveal t hl _ _ hv => exact ⟨g1, g2, g3, g4, g5, g6, g7, fun _ => ⟨hx.quorum hv, hnew⟩, g8⟩
  | digits t a u hl ht _ ha hu hv =>
    have := noted_rank ht
    refine ⟨g1, g2, g3, g4, fun u' h => ?_, fun _ => ⟨u, rfl, hx.quorum hv⟩,
      fun u h => absurd (((low _ hl).2.2.2 (by omega)).symm.trans h) nofun, nofun, g8⟩
    cases h
    rcases hu with hu | ⟨-, W, hW, rfl⟩
    · exact g5 _ hu
    · exact hx.squares hw hW
  | spreadKeys W a u hl hW ha hu =>
    refine ⟨g1, g2, g3, g4, g5, g6, fun u h => ?_, nofun, g8⟩
    cases h
    exact hx.digits hw hW
  | gatherKeys => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩
  | «show» => exact ⟨g1, g2, g3, g4, g5, g6, g7, nofun, g8⟩

/-- The new post says what it should. A root also names the state that holds it. -/
theorem said_move (hw : w.Ok N B η) (hg : Good z σ j m) (hx : Heard σ m x)
    (hown : ∀ d a, x .deal j = some (.deal d, a) → d = tdeal z (runOf w.plan m) j (w.seed (nameOf w.plan m) j))
    (hm : Move w.plan (raw z) (env0 z j) m x n s b ps sl) (hn : Good z σ j { n with last := some s })
    (hj : σ.mem j = { n with last := some s }) : Said z σ j (context w.plan n s) b := by
  have rk : ∀ t, m.last = some t → m.rank = t.rank := fun t hl => by rw [Member.rank, hl]; rfl
  have run : ∀ t, m.last = some t → 2 ≤ t.rank → t.rank ≤ 5 → RunOk σ (runOf w.plan m) ∧ j ∈ active w.plan m :=
    fun t hl a b => hg.joins (hg.dealt (rk t hl ▸ a) (rk t hl ▸ b))
  have gone : ∀ t, m.last = some t → 7 ≤ t.rank → t.rank ≤ 10 →
      Quorum σ (nameOf w.plan m) (some (countedOf w.plan m, m.squares.getD 0)) := fun t hl a b => by
    obtain ⟨u, hu, h⟩ := hg.gone (hg.went.2 ⟨rk t hl ▸ a, rk t hl ▸ b⟩)
    rw [Option.mem_def.1 hu]
    exact h
  cases hm with
  | join => rfl
  | voidJoin => exact nofun
  | deal n hl h1 h2 e => subst e; exact ⟨(hn.joins rfl).1, (hn.joins rfl).2, rfl⟩
  | state hl =>
    obtain ⟨h1, h2⟩ := run _ hl (by decide) (by decide)
    refine ⟨h1, h2, fun i c id h => ?_⟩
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h3, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    obtain ⟨hi, u, v, e, -⟩ := receive_eq hr
    exact ⟨r.1, rfl, hi, congrArg Option.isSome (acc_receive hr h3).symm, (hx _ _ _ e).2, fun ij => hown _ _ (ij ▸ e)⟩
  | spread hl h1 =>
    refine ⟨hx.allGood hg hl h1, (run _ hl (by decide) (by decide)).2, fun i hi => ?_, ?_⟩
    · exact hg.shares_eq (h1 i hi).1 ▸ (h1 i hi).1
    · exact congrArg (slices (active w.plan m)) (maskedOf_congr fun i hi => hg.shares_eq (h1 i hi).1)
  | voidState => exact nofun
  | gather hl =>
    intro u hu
    obtain ⟨h1, hu⟩ := Option.ite_none_right_eq_some.1 hu
    cases hu
    refine ⟨rfl, result_congr fun i hi => ?_, (run _ hl (by decide) (by decide)).2, fun i hi => if_neg hi,
      fun i hi => ?_⟩ <;> obtain ⟨v, a, c, e1, e2⟩ := h1 i hi <;>
      have e3 : headsIn w.plan m x i = some v := by unfold headsIn; rw [if_pos (show i ∈ active w.plan m from hi), e1]
    · change _ = (headsIn w.plan m x i).bind _
      rw [e1, e3]
      exact came_eq e2
    · exact ⟨v, e3, (hx _ _ _ e1).2⟩
  | go W hl hW =>
    intro u hu
    cases hu
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hg.spread' (rk _ hl ▸ by decide) (rk _ hl ▸ by decide))
    exact ⟨rfl, (hg.values a ha).2.1, hx.squares hw hW⟩
  | voidGather => exact nofun
  | reveal t hl _ _ hv => exact ⟨rfl, hx.quorum hv⟩
  | digits t a u hl _ _ ha hu hv => exact ⟨hx.quorum hv, by rw [(hg.values a ha).1]; rfl⟩
  | spreadKeys W a u hl hW ha hu =>
    refine ⟨gone _ hl (by decide) (by decide), fun v hv => ⟨W 0, hx.digits hw hW, ?_⟩⟩
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
    have e : t = tail0 z j := by
      unfold env0 at ht
      dsimp only at ht
      split_ifs at ht
      exact (Option.some.inj ht).symm
    unfold keyList keysC
    rw [ht, e, (hg.values a ha).1]
    change _ = slices _ (w.base.lin (m.squares.getD 0) _ _ + w.base.const (m.squares.getD 0) _)
    rw [hu]
    rfl
  | gatherKeys hl =>
    refine ⟨gone _ hl (by decide) (by decide), fun v hv => ?_⟩
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hv
    refine ⟨W, rfl, decoded_of (hw.sound.2 _) hW fun i hi => ?_⟩
    obtain ⟨h1, u, a, c, e1, e2⟩ := keySlicesIn_eq hi
    exact ⟨h1, (hx _ _ _ e1).2.imp id fun l => ⟨u, l, e2.symm⟩⟩
  | «show» W u v hl hW hu hv =>
    refine ⟨(countedOf w.plan m, m.squares.getD 0), v, W, gone _ hl (by decide) (by decide), (hg.digits v hv).2,
      by rw [hu]; rfl, decoded_of (hw.sound.2 _) hW fun i hi => ?_, ?_⟩
    · obtain ⟨h1, a, e⟩ := keyResultsIn_eq hi
      exact ⟨h1, (hx _ _ _ e).2⟩
    · rw [hj]
      exact ⟨hn.went.2 (show 7 ≤ 10 ∧ 10 ≤ 10 by decide), rfl⟩

/-! ## Notes, waits and late posts -/
variable {X : Inbox F w.τ}
/-- Each post of the delivery counts under its context. -/
def Signs (σ : w.State) (X : Inbox F w.τ) : Prop :=
  (∀ c s i a, (under X c).1 s i = some a → a.1.step = s ∧ Sig σ i c a.1) ∧
    ∀ c s i a, (under X c).2 s i = some a → a.step = s ∧ Sig σ i c a
theorem signs_filtered (X : Inbox F w.τ) : Signs σ (filtered σ X) :=
  ⟨fun _ _ _ _ => under_sig, fun _ _ _ _ => under_sig₂⟩
theorem Signs.mono (hle : σ.Le σ') (h : Signs σ X) : Signs σ' X :=
  ⟨fun c s i a e => (h.1 c s i a e).imp_right (·.mono hle), fun c s i a e => (h.2 c s i a e).imp_right (·.mono hle)⟩
theorem Signs.heard (h : Signs σ X) (m : Member F w.τ) : Heard σ m (view w.plan m X).1 := fun s i a => h.1 _ s i a
theorem Heard.amend (h : Heard σ m x) (a : Amends m n) : Heard σ n x := by rw [a]; exact h
theorem Good.amend (hg : Good z σ j m) (a : Amends m n) (hs : ∀ s i c b, n.seen s i = some (c, b) →
    b.step = s ∧ s.rank ≤ m.rank ∧ i ∈ active w.plan m ∧ Sig σ i c b ∧ SeenIn w m s c) : Good z σ j n := by
  rw [a]
  exact { hg with seen := hs }
theorem Good.note (hg : Good z σ j m) (hX : Signs σ X) {c s} (h1 : s.rank ≤ m.rank) (h2 : SeenIn w m s c) :
    Good z σ j (note w.plan m X c s) := hg.amend (note_amends X c s) fun t i c' b h => by
  rcases note_seen h with h | ⟨rfl, -, hi, a, e, h⟩
  · exact hg.seen t i c' b h
  · cases h
    exact ⟨(hX.1 _ _ _ _ e).1, h1, hi, (hX.1 _ _ _ _ e).2, h2⟩
theorem Good.late (hg : Good z σ j m) (hX : Signs σ X) {c s} (h1 : s.rank ≤ m.rank) (h2 : SeenIn w m s c) :
    Good z σ j (late w.plan m X c s) := by
  unfold Phase.late
  split_ifs
  exacts [hg.note hX h1 h2, hg]
theorem Good.seenIn (hg : Good z σ j m) (hl : m.last = some s) (hs : s.noted) : SeenIn w m s (context w.plan m s) := by
  have r : m.rank = s.rank := by rw [Member.rank, hl]; rfl
  cases s <;> (try cases hs) <;> first
    | rfl
    | exact ⟨hg.dealt (by rw [r]; decide) (by rw [r]; decide), rfl⟩
    | exact ⟨hg.dealt (by rw [r]; decide) (by rw [r]; decide), _, rfl, rfl⟩
theorem Good.noted (hg : Good z σ j m) (hX : Signs σ X) : Good z σ j (noted w.plan m X) := by
  unfold Phase.noted
  split
  · rename_i s hl
    split_ifs with hs
    · exact hg.note hX (by rw [Member.rank, hl]; exact le_rfl) (hg.seenIn hl hs)
    · exact hg
  · exact hg
/-- The member with its late frame. -/
def framed (w : Game F A K G Col I V Dg Tl Root k f) (m : Member F w.τ) (X : Inbox F w.τ) : Member F w.τ :=
  { m with joins := m.joins <|> some (joinsIn w.plan m (under X (.name (nameOf w.plan m))).1) }
theorem Good.framed (hg : Good z σ j m) (hX : Signs σ X) (hl : m.last = some .reveal) (h : m.joins = none →
    ∀ i ∈ active w.plan m, joinsIn w.plan m (under X (.name (nameOf w.plan m))).1 i ≠ none) :
    Good z σ j (framed w m X) := by
  cases e : m.joins with
  | some J =>
    have : Game.framed w m X = m := by
      cases m
      cases e
      rfl
    rwa [this]
  | none =>
    have r : m.rank = 11 := by rw [Member.rank, hl]; rfl
    have r' : (Game.framed w m X).rank = 11 := r
    obtain ⟨e1, e2⟩ := hg.fresh' (.inl e)
    have v : m.values = none := Option.not_isSome_iff_eq_none.1 fun a => by
      have := (hg.spread a).2; rw [e] at this; cases this
    have sq : m.squares = none := Option.not_isSome_iff_eq_none.1 fun a => by
      have := hg.ranks.squares a; rw [v] at this; cases this
    have no : ¬ m.went := fun a => by have := (hg.went.1 a).2; omega
    refine ⟨fun a => by omega, fun _ => ⟨e1, e2⟩, fun _ a => by omega, fun a => absurd (v ▸ a) nofun,
      fun _ a => by omega, hg.went, hg.act, fun _ => ⟨⟨(hg.act (by omega)).1, (hg.act (by omega)).2, fun i hi => ?_,
        fun i hi => ?_⟩, hg.mine (by omega)⟩, fun i d a => absurd ((congrFun e1 i).symm.trans a) nofun,
      fun i d a => absurd ((congrFun e2 i).symm.trans a) nofun, fun u a => absurd (v.symm.trans a) nofun,
      fun u a => absurd (sq.symm.trans a) nofun, fun a => absurd a no, fun u a => ⟨(hg.digits u a).1, ?_⟩,
      fun s i c b a => ?_, hg.revealed, hg.left, fun _ _ a => by omega, hg.posted, hg.mine, hg.dug⟩
    · change ((m.joins <|> _).getD _) i = none
      rw [e]
      exact if_neg hi
    · obtain ⟨ek, hk⟩ := Option.ne_none_iff_exists'.1 (h e i hi)
      obtain ⟨-, a, e'⟩ := joinsIn_eq hk
      refine ⟨ek, ?_, (hX.1 _ _ _ _ e').2⟩
      change ((m.joins <|> _).getD _) i = _
      rw [e]
      exact hk
    · exact absurd (hg.dug (Option.isSome_of_mem a)) no
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.seen s i c b a
      exact ⟨h1, h2, h3, h4, h5.keep rfl rfl fun a => by rw [e] at a; cases a⟩
theorem late₂ (m : Member F w.τ) (X : Inbox F w.τ) (c s c' s') : Amends m (late w.plan (late w.plan m X c s) X c' s') :=
  (late_amends X c s).trans (late_amends X c' s')
theorem late₁ (m : Member F w.τ) (X : Inbox F w.τ) (c s c' s') : Amends m (note w.plan (late w.plan m X c s) X c' s') :=
  (late_amends X c s).trans (note_amends X c' s')
theorem _root_.Seed.Phase.Amends.joins {m n : Member F w.τ} (h : Amends m n) : n.joins = m.joins := by rw [h]
/-- The two forms of a catch-up. -/
theorem catchUp_cases (m : Member F w.τ) (X : Inbox F w.τ) :
    let m₁ := note w.plan (late w.plan m X (.name (nameOf w.plan m)) .join) X (.name (nameOf w.plan m)) .decide
    (m.joins = none ∧ catchUp w.plan m X = m₁) ∨ ((m.joins = none → ¬ w.plan.timely ∧
      ∀ i ∈ active w.plan m₁, joinsIn w.plan m₁ (under X (.name (nameOf w.plan m₁))).1 i ≠ none) ∧
      let m₂ := framed w m₁ X
      let m₃ := late w.plan (late w.plan m₂ X (.run (runOf w.plan m₂)) .deal) X (.run (runOf w.plan m₂)) .state
      catchUp w.plan m X = note w.plan (late w.plan m₃ X (.counted (recorded w.plan m₃)) .spread) X
        (.counted (recorded w.plan m₃)) .gather) := by
  intro m₁
  have e : m₁.joins = m.joins := (late₁ m X _ _ _ _).joins
  by_cases c : m₁.joins = none ∧ (w.plan.timely ∨ ∃ i ∈ active w.plan m₁,
      joinsIn w.plan m₁ (under X (.name (nameOf w.plan m₁))).1 i = none)
  · exact .inl ⟨e ▸ c.1, if_pos c⟩
  · exact .inr ⟨fun a => ⟨fun b => c ⟨e ▸ a, .inl b⟩, fun i hi b => c ⟨e ▸ a, .inr ⟨i, hi, b⟩⟩⟩, if_neg c⟩
theorem catchUp_keeps (m : Member F w.τ) (X : Inbox F w.τ) : ∃ J, (m.joins.isSome → J = m.joins) ∧
    Amends { m with joins := J } (catchUp w.plan m X) := by
  have a := late₁ m X (.name (nameOf w.plan m)) .join (.name (nameOf w.plan m)) .decide
  rcases catchUp_cases m X with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ⟨m.joins, fun _ => rfl, a⟩
  generalize note w.plan (late w.plan m X (.name (nameOf w.plan m)) .join) X (.name (nameOf w.plan m)) .decide = m₁
    at a ⊢
  refine ⟨(framed w m₁ X).joins, fun h => ?_,
    Amends.trans (n := framed w m₁ X) ?_ ((late₂ _ X _ _ _ _).trans (late₁ _ X _ _ _ _))⟩
  · obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 h
    simp only [framed, a.joins, hJ]
    rfl
  · rw [Amends, framed]
    conv_lhs => rw [a]
    conv_rhs => rw [a]
theorem Good.catchUp_ind (hg : Good z σ j m) (hX : Signs σ X) (hl : m.last = some .reveal) (P : Member F w.τ → Prop)
    (hp : P m) (h1 : ∀ n c s, Good z σ j n → SeenIn w n s c → P n → P (Phase.note w.plan n X c s))
    (h2 : ∀ n, P n → P (Game.framed w n X)) : Good z σ j (catchUp w.plan m X) ∧ P (catchUp w.plan m X) := by
  let Q (n : Member F w.τ) := (Good z σ j n ∧ P n) ∧ n.last = some .reveal
  have nt : ∀ {n c s}, Q n → SeenIn w n s c → Q (Phase.note w.plan n X c s) := fun {n c s} h hs =>
    ⟨⟨h.1.1.note hX (by rw [Member.rank, h.2]; cases s <;> decide) hs, h1 n c s h.1.1 hs h.1.2⟩, h.2⟩
  have one : ∀ {n c s}, Q n → SeenIn w n s c → Q (Phase.late w.plan n X c s) := fun {n c s} h hs => by
    unfold Phase.late
    split_ifs
    exacts [nt h hs, h]
  have two : ∀ {n c s s'}, Q n → SeenIn w n s c → SeenIn w n s' c →
      Q (Phase.late w.plan (Phase.late w.plan n X c s) X c s') := fun {n c s s'} h a b =>
    one (one h a) (by rw [late_amends X c s]; exact b)
  have g1 := nt (c := .name (nameOf w.plan m)) (s := .decide)
    (one (c := .name (nameOf w.plan m)) (s := .join) ⟨⟨hg, hp⟩, hl⟩ rfl) (by rw [late_amends X _ _]; rfl)
  rcases catchUp_cases m X with ⟨-, e⟩ | ⟨c, e⟩ <;> rw [e]
  · exact g1.1
  have g2 : Q (Game.framed w _ X) := ⟨⟨g1.1.1.framed hX g1.2 fun a => (c ((late₁ m X _ _ _ _).joins.symm.trans a)).2,
    h2 _ g1.1.2⟩, g1.2⟩
  generalize Phase.note w.plan (Phase.late w.plan m X (.name (nameOf w.plan m)) .join) X (.name (nameOf w.plan m))
    .decide = m₁ at g2 ⊢
  have j2 : (Game.framed w m₁ X).joins.isSome := by unfold Game.framed; cases m₁.joins <;> rfl
  generalize Game.framed w m₁ X = m₂ at g2 j2 ⊢
  have g3 := two (c := .run (runOf w.plan m₂)) (s := .deal) (s' := .state) g2 ⟨j2, rfl⟩ ⟨j2, rfl⟩
  have j3 : (Phase.late w.plan (Phase.late w.plan m₂ X (.run (runOf w.plan m₂)) .deal) X (.run (runOf w.plan m₂))
      .state).joins.isSome := by rw [(late₂ m₂ X _ _ _ _).joins]; exact j2
  generalize Phase.late w.plan (Phase.late w.plan m₂ X (.run (runOf w.plan m₂)) .deal) X (.run (runOf w.plan m₂))
    .state = m₃ at g3 j3 ⊢
  exact (nt (s := .gather) (one (s := .spread) g3 ⟨j3, _, rfl, rfl⟩)
    (by rw [late_amends X _ _]; exact ⟨j3, _, rfl, rfl⟩)).1
theorem Good.catchUp (hg : Good z σ j m) (hX : Signs σ X) (hl : m.last = some .reveal) :
    Good z σ j (catchUp w.plan m X) := (hg.catchUp_ind hX hl (fun _ => True) trivial (fun _ _ _ _ _ => id) fun _ => id).1
theorem Good.squared (hw : w.Ok N B η) (hg : Good z σ j m) (hx : Heard σ m x) {u} (hv : m.values.isSome)
    (hu : Squared w.plan m x u) (hl : m.rank ≤ 6) : Good z σ j { m with squares := some u } :=
  { hg with
    squares := fun y a => by
      cases a
      exact ⟨hv, hu.elim (fun a => (hg.squares _ a).2) fun ⟨_, W, hW, e⟩ => e ▸ hx.squares hw hW⟩
    gone := fun a => by have := (hg.went.1 a).1; omega
    digits := fun ω a => by have := (hg.digits ω a).1; omega }
/-- A wait keeps all but the notes, late squares before the decision is followed, and a late frame. -/
theorem Waits.keeps {m' : Member F w.τ} (h : Waits w.plan m X m') : ∃ J u, (m.joins.isSome → J = m.joins) ∧
    (m.last ≠ some .reveal → J = m.joins) ∧ (6 < m.rank → u = m.squares) ∧
      Amends { m with joins := J, squares := u } m' := by
  rcases h with ⟨hl, -, rfl⟩ | ⟨t, hl, ht, rfl | ⟨u, -, -, rfl⟩⟩
  · obtain ⟨J, h1, h2⟩ := catchUp_keeps m X
    exact ⟨J, _, h1, fun a => absurd hl a, fun _ => rfl, h2⟩
  · exact ⟨_, _, fun _ => rfl, fun _ => rfl, fun _ => rfl, noted_amends X⟩
  · refine ⟨_, some u, fun _ => rfl, fun _ => rfl, fun a => ?_, by rw [noted_amends (q := w.plan) (m := m) X]; rfl⟩
    have := noted_rank ht
    rw [Member.rank, hl] at a
    exact absurd (a.trans_le this) (lt_irrefl _)
theorem good_waits (hw : w.Ok N B η) (hg : Good z σ j m) (hX : Signs σ X) {m' : Member F w.τ}
    (h : Waits w.plan m X m') : Good z σ j m' := by
  rcases h with ⟨hl, -, rfl⟩ | ⟨t, hl, ht, rfl | ⟨u, hv, hu, rfl⟩⟩
  · exact hg.catchUp hX hl
  · exact hg.noted hX
  · have a := noted_amends (q := w.plan) (m := m) X
    refine (hg.noted hX).squared hw ((hX.heard m).amend a) (by rw [a]; exact hv) (by rw [a]; exact hu) ?_
    rw [a]
    change m.rank ≤ 6
    rw [Member.rank, hl]
    exact noted_rank ht
end Seed.Phase.Game

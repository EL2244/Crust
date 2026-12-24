import Potluck.Static.Checks
import Potluck.LevelsIdle
import Potluck.Quantum.LiftStatic
import Rep3.Spec.Example
/-! The budgets of the quoted figures leave room for what the pages say that the forger does. -/
namespace Faest.Witnesses.Budgets
open Prog hiding pure bind
open Static Static.Sanity

variable {G : Group}

/-- The coordinator of `SameDistribution`, on one session after another. -/
def coordinates (plans : List (Checks.Plan G × Bits)) : Forger G := fun pk _ =>
  (mapList (fun x => coordinator pk x.1 x.2) plans).bind fun _ => .pure ([], [])

/-- One session makes one query to `H₂⁰`, one key check, one presignature and the calls of the two rounds. -/
theorem one (h k s r₁ r₂ : Nat) (pk) (p : Checks.Plan G) (msg) {c : Call G → Bool}
    (hh : ∀ q, c (.ro q) → q.tag = .H20 → 1 ≤ h)
    (hk : ∀ a b, c (.check a b) → 1 ≤ k) (hs : ∀ a b d, c (.presign a b d) → 1 ≤ s)
    (h1 : ∀ a b d e f, c (.round1 a b d e f) → 1 ≤ r₁) (h2 : ∀ a b d e f, c (.round2 a b d e f) → 1 ≤ r₂) :
    (coordinator pk p msg).AtMost c (k + (s + (h + ((G.members p.Q).length * r₁ + p.R.length * r₂)))) := by
  have ask1 (q : Call G) {n} (hq : c q → 1 ≤ n) : (ask (S := Api G) q).AtMost c n :=
    (atMost_ask (S := Api G) q).mono (by split; exact hq ‹_›; omega)
  have query1 {α} (q : Call G) {n m} {f : (Api G).R q → Prog (Api G) α} (hq : c q → 1 ≤ n) (hf : ∀ r, (f r).AtMost c m) :
      (Prog.query (S := Api G) q f).AtMost c (n + m) := (ask1 q hq).bind hf
  refine query1 _ (hk _ _) fun _ => query1 _ (hs _ _ _) fun o => ?_
  cases o with
  | ok b _ =>
    refine AtMost.bind (a := locally _) ?_ fun _ => AtMost.bind (a := mapList _ _) (atMost_mapList fun _ _ => ?_) fun _ =>
      AtMost.map (a := mapList _ _) (atMost_mapList fun _ _ => ?_) _
    rotate_left
    · exact ask1 _ (h1 _ _ _ _ _)
    · exact ask1 _ (h2 _ _ _ _ _)
    exact ((ask1 (.ro ⟨.H20, G.C.z0 pk msg⟩) fun e => hh _ e rfl).map _ :)
  | _ => trivial

/-- With `r` answers in each round, `m` sessions take `m` digests and no other hash query. -/
theorem coordinates_bounded (plans : List (Checks.Plan G × Bits)) {r} (hr : ∀ x ∈ plans, (G.members x.1.Q).length ≤ r ∧ x.1.R.length ≤ r) :
    let m := plans.length
    Bounded (coordinates plans)
      { hash t := if t = .H20 then m else 0, sign := 0, check := m, presign := m, round1 := m * r, round2 := m * r } := by
  intro m pk sh
  have go {c : Call G → Bool} {n N} (h : ∀ x ∈ plans, (coordinator pk x.1 x.2).AtMost c n) (e : m * n ≤ N) (sh) :
      (coordinates plans pk sh).AtMost c N := ((atMost_mapList (S := Api G) (p := c) h).map _).mono e
  refine ⟨fun t => go (n := if t = .H20 then 1 else 0) (fun x hx => ?_) (by dsimp only; split <;> omega) sh, go (n := 0) (fun x hx => ?_) (Nat.le_refl _) sh,
    go (n := 1) (fun x hx => ?_) (by simp) sh, go (n := 1) (fun x hx => ?_) (by simp) sh,
    go (n := r) (fun x hx => ?_) (Nat.le_refl _) sh, go (n := r) (fun x hx => ?_) (Nat.le_refl _) sh⟩
  all_goals have := hr x hx
  · refine (one (if t = .H20 then 1 else 0) 0 0 0 0 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp +contextual [Call.isRO]
  · refine (one 0 0 0 0 0 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp [Call.isSign]
  · refine (one 0 1 0 0 0 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp [Call.isCheck]
  · refine (one 0 0 1 0 0 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp [Call.isPresign]
  · refine (one 0 0 0 1 0 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp [Call.isRound1]
  · refine (one 0 0 0 0 1 pk _ _ ?_ ?_ ?_ ?_ ?_).mono (by omega) <;> simp [Call.isRound2]

/-- In the first row of `Tight.ThresholdNumbers`, the calls for `2^49` sessions with two signers take half of the queries
to `H₂⁰` and none to the other hashes. -/
theorem threshold_row (plans : List (Checks.Plan G × Bits)) (hm : plans.length ≤ 2 ^ 49)
    (hr : ∀ x ∈ plans, (G.members x.1.Q).length ≤ 2 ∧ x.1.R.length ≤ 2) :
    QuantumBounded ⟨1, fun pk shares => .ofProg (coordinates plans pk shares)⟩
      { hash t := if t = .H20 then 2 ^ 49 else 0, sign := 0, check := 2 ^ 50, presign := 2 ^ 50, round1 := 2 ^ 50, round2 := 2 ^ 50 } := by
  refine (qSameOnClassical G ⟨[], fun _ => [], fun _ => [], fun _ => .table G⟩ _).2.2.2 _ fun pk sh => ?_
  obtain ⟨a, b, c, d, e, f⟩ := coordinates_bounded plans hr pk sh
  dsimp only at *
  exact ⟨fun t => (a t).mono (by split <;> omega), b, c.mono (by omega), d.mono (by omega), e.mono (by omega), f.mono (by omega)⟩

/-- The last part of `ThresholdLinear` needs its hypothesis: a forger that finds the key keeps to the budgets and breaks both figures. -/
theorem linear_needs (strong) : Checks.AllGroups fun G =>
    ∃ A, G.Bounded A ⟨fun _ => 2 ^ 80, 0, 0, 0, 0, 0⟩ ∧ ¬ probROM (G.game strong A) ≤ 40.01 / 2 ^ 48 := by
  intro s T b hT n t f r ht hn
  obtain ⟨A, hA, e⟩ := (Checks.gamesWinnable strong).2 s T b hT n t f r ht hn
  exact ⟨A, fun pk => ⟨fun t => ((hA pk).1 t).mono (show 2 ^ 32 ≤ 2 ^ 80 by omega), (hA pk).2⟩,
    fun h => absurd (Rat.le_trans e h) (by decide +kernel)⟩

/-- With both budgets at `2^80`, the hypothesis holds for some forger, and the figure for calls divided in any way applies. -/
theorem linear_applies (s : ParamSet) (T : Tables s.params) (b n t f r strong) (hf : f < t) (hn : n < 2 ^ s.params.lam)
    (hT : (faest s T b).TablesOK) (em : s.params.em = true) (l : s.params.lam = 128) : let G : Group := ⟨faest s T b, n, t, f, r⟩
    ∃ A, G.Bounded A ⟨fun _ => 2 ^ 80, 2 ^ 80, 0, 2 ^ 32, 2 ^ 63, 2 ^ 63⟩ ∧
      G.C.PreGeneric G.C.generic .tree strong (G.reduction A) (2 ^ 80) (2 ^ 32) ∧ probROM (G.game strong A) ≤ 40.01 / 2 ^ 48 := by
  intro G
  obtain ⟨A, hA, g⟩ := (preHypotheses s T b _ (.tail _ (.head _))).2 n t f r
  have B : G.Bounded A ⟨fun _ => 2 ^ 80, 2 ^ 80, 0, 2 ^ 32, 2 ^ 63, 2 ^ 63⟩ := fun pk =>
    have ⟨a, b, c, d, e, f⟩ := hA pk
    ⟨fun t => (a t).mono (Nat.zero_le _), b.mono (Nat.zero_le _), c, d.mono (Nat.zero_le _), e.mono (Nat.zero_le _), f.mono (Nat.zero_le _)⟩
  exact ⟨A, B, g .., ((thresholdLinear s T b n t f r hf hn A _ B strong (2 ^ 80) (2 ^ 80) hT (by decide) (fun _ => Nat.le_refl _)
    (Nat.le_refl _) (g ..)).2.2 em l (by decide) (by decide)).2 (Nat.le_refl _) (Nat.le_refl _)⟩

/-- The value 35 for the single signer asks less than 28, so the witnesses of `ExampleHypotheses` meet it. -/
theorem example_weaker (D : Rep3.E2E.Scenario) (M strong A) (h : D.Assumed M strong A) : D.Assumed M strong A 35 := by
  refine ⟨h.1, fun qs qp b => Rat.le_trans (h.2.1 qs qp b) ?_, h.2.2⟩
  have : (0 : Rat) ≤ D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) := Rat.natCast_nonneg
  show 28 * (D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) : Rat) / 2 ^ 128 ≤ 35 * (D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) : Rat) / 2 ^ 128
  generalize (D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) : Rat) = t at this ⊢
  grind

end Faest.Witnesses.Budgets

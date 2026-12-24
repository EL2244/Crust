import ExactSeeds.Robust.Witness.ProgressJoined
import ExactSeeds.Shares.Witness.FurtherRelease
/-! # The robust form on points: with no faulty holder an attempt signs often

The claims `Progress` and `Refusals` give a signature with chance at least `1 - p`, less twice their terms. A lower bound on the chance of a stock
pass and the bound on overflows give a size of `p`. No run is played here by hand. The figures follow from the claims, on the law of the game
on points in which the written coordinator runs. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
open LowerBounds.Exact (fixedHash)
open Further (chance calm Regular)
open ExactSeeds.Proof (muOf digest_fixedHash)
open ExactSeeds.Proof.Loop (capped cappedPass_eq law_sample_seq law_pure)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- Attempt `i` signs the message of its job and nobody is blamed. The stock verifier accepts the signature, an honest party has entered
Release for it, and it is the output of the stock pass on the nonce of the attempt. -/
def SignsAt (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (next : List G.Report → G.Job ρ) (i : ℕ) (y : Ends ρ (List G.Report)) : Prop :=
  ∃ x ∈ y.1[i]?, ∃ σ, x.fate = .signed σ ∧ x.req.msg = (next (y.1.take i)).msg ∧ x.blame.named ∪ x.blame.late = ∅ ∧
    accepts (fixedHash H) 55 (.of a (image a.2 s)) x.req.msg σ = pure True ∧ (x.req.msg, σ) ∈ y.2.2.1 ∧
    (digest (fixedHash H) (.of a (image a.2 s)) x.req.msg >>= fun mu => pass (fixedHash H) a.2 s mu (y.2.2.2.nonce (x.req.name 0))) = pure (some σ)

/-- With no faulty holder, attempt `i` signs with chance at least `1 - p` less twice the terms, if a stock pass that also fails at an overflow
fails with chance at most `p` on each message of a job. -/
theorem signs_calm : Beside fun H Γ G _ a s next runs law ε => ∀ (p : ℝ) (i : ℕ), G.corrupt = ∅ → i < runs →
    (∀ l, (LowerBounds.Exact.law (digest (fixedHash H) (.of a (image a.2 s)) (next l).msg >>=
      ExactSeeds.Completes.cappedPass (fixedHash H) Γ.σ a.2 s) none).toReal ≤ p) →
    1 - p - 2 * ε ≤ (law.toOuterMeasure {y | SignsAt H a s next i y}).toReal :=
  fun H E Γ G ρ cap a s known key next runs A n h k able cnt p i nobody lt hp => by
  have x := progress H E Γ G ρ cap a s known key next runs A n h k able cnt
  have z := refusals H E Γ G ρ cap a s known key next runs A n h k able cnt p i hp
  dsimp only at x z ⊢
  generalize (World.plain H E).env.law _ = law at x z ⊢
  generalize G.slack _ _ = ε at x z ⊢
  set S : Set (Ends ρ (List G.Report)) := {y | ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
    y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)}
  set T : Set (Ends ρ (List G.Report)) := {y | ∃ x ∈ y.1[i]?, x.fate matches .refused}
  have sub : {y : Ends ρ (List G.Report) | SignsAt H a s next i y}ᶜ ⊆ S ∪ T := fun y hy => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    obtain ⟨len, all⟩ := not_not.1 n1
    have q : i < y.1.length := len ▸ lt
    obtain ⟨-, msg, clean, fair⟩ := all i q
    have at' := List.getElem?_eq_getElem q
    generalize y.1[i] = r at msg clean fair at'
    obtain ⟨r, fate, b⟩ := r
    have e : b.named ∪ b.late = ∅ := subset_empty.1 (nobody ▸ clean)
    have calm : Disjoint (b.named ∪ b.late) r.O := e ▸ disjoint_empty_left _
    cases fate with
    | signed σ =>
      obtain ⟨ok, σ', st, given, -, same⟩ := fair
      obtain rfl := same (nobody ▸ disjoint_empty_right _)
      exact hy ⟨_, at', σ, rfl, msg, e, ok, given, st⟩
    | mended σ => exact fair.2 calm
    | refused => exact n2 ⟨_, at', rfl⟩
    | lost => exact fair calm
    | failed => exact fair
  have le : law.toOuterMeasure {y | SignsAt H a s next i y}ᶜ ≤ law.toOuterMeasure S + law.toOuterMeasure T :=
    (law.toOuterMeasure.mono sub).trans (MeasureTheory.measure_union_le (μ := law.toOuterMeasure) S T)
  have u := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top law S, event_ne_top law T⟩) le
  rw [ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _), toReal_event_compl] at u
  have z' : (law.toOuterMeasure T).toReal ≤ p + ε := z
  linarith

/-- At the design's slots and a matrix with small terms, a stock pass that also fails at an overflow fails with chance at most
`1 - 0.177 κ + 2⁻⁷⁰`, where `κ` is the share of calm challenges. -/
theorem capped_fails (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (msg : Bytes) {B : ℕ} (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (r : Regular B a.2) :
    (LowerBounds.Exact.law (digest (fixedHash H) (.of a (image a.2 s)) msg >>=
      ExactSeeds.Completes.cappedPass (fixedHash H) design a.2 s) none).toReal ≤
      1 - 0.177 * calm H (image a.2 s) (muOf H (.of a (image a.2 s)) msg) + 1 / 2 ^ 70 := by
  rw [digest_fixedHash, pure_bind]
  generalize muOf H _ msg = mu
  have c := Shares.Witness.capped_often H design B a.2 mu short.1 short.2
  have p := (ExactSeeds.often H a.2 s mu short.1 short.2).2
  have d := ExactSeeds.design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg a.2
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg a.2
  have e : (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 : ℝ) ≤ 1 / 2 ^ 70 := by norm_num
  have m := toReal_event_compl (LowerBounds.Exact.law (ExactSeeds.Completes.cappedPass (fixedHash H) design a.2 s mu)) {none}
  have m' : (mean (nonce 5) fun y => ind (capped H design a.2 s mu y ≠ none)) =
      (LowerBounds.Exact.law (ExactSeeds.Completes.cappedPass (fixedHash H) design a.2 s mu)).toOuterMeasure {none}ᶜ := by
    rw [show ({none}ᶜ : Set (Option Sig)) = {o | o ≠ none} from rfl, ← mean_ind, cappedPass_eq, law_sample_seq, mean_bind]
    simp only [law_pure, mean_pure]
  rw [PMF.toOuterMeasure_apply_singleton, ← m'] at m
  rw [Regular] at r
  linarith

/-- **A rate.** With no faulty holder, at the design's slots and a matrix with small terms, attempt `i` signs with chance at least `0.177 κ`, less
`2⁻⁷⁰` and twice the terms, if `κ` is at most the share of calm challenges on each message of a job. -/
theorem signs_often : Beside fun H Γ G _ a s next runs law ε => ∀ (κ : ℝ) (i B : ℕ), G.corrupt = ∅ → i < runs → Γ.σ = design → Regular B a.2 →
    (∀ l, κ ≤ calm H (image a.2 s) (muOf H (.of a (image a.2 s)) (next l).msg)) →
    0.177 * κ - 1 / 2 ^ 70 - 2 * ε ≤ (law.toOuterMeasure {y | SignsAt H a s next i y}).toReal :=
  fun H E Γ G ρ cap a s known key next runs A n h k able cnt κ i B nobody lt slots r share => by
  refine le_trans (le_of_eq (by ring)) (signs_calm H E Γ G ρ cap a s known key next runs A n h k able cnt (1 - 0.177 * κ + 1 / 2 ^ 70) i
    nobody lt fun l => ?_)
  rw [slots]
  linarith [capped_fails H a (next l).msg able.short r, share l]

/-- Witness: take a valid profile at the design's slots with `f ≤ 12`. An engine at the design's sizes with no faulty holder fits it, and some
matrix has small terms. For every fixed hash, each such matrix, each key with `s₁ = 0` and `s₂` in `[-4, 4]`, and all jobs that meet the premises,
each of up to `2^64` attempts of the written coordinator signs with chance at least 0.176. The program `A` speaks for nobody. It still hears all
and may call the oracle `2^56` times in each act. The bound is on each attempt alone, and it is not shown for a key that the standard draws. -/
theorem rate_at_design (Γ : Profile) (V : Γ.Valid) (d : Γ.σ = design) (f : Γ.f ≤ 12) :
    ∃ G : Engine Γ, G.Sized ∧ G.Fits ∧ G.corrupt = ∅ ∧ (∃ M, Regular ((Γ.f + 1) * 1023) M) ∧
      ∀ (H E) (ρ : Rule) (a : Rho × Mat) (s₂ : Vec 6 ℤ) known key (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) (c i : ℕ),
        Regular ((Γ.f + 1) * 1023) a.2 → size s₂ ≤ 4 → runs ≤ 2 ^ 64 → i < runs → c ≤ 2 ^ 56 → (∀ q x, (A.act q x).Calls (fun _ => true) c) →
        (∀ l, 2 * Γ.f + 1 ≤ #(next l).O ∧ Γ.admits (next l).msg ∧ ∀ g p, 0 ≤ (next l).named g p ∧ (next l).named g p ≤ Γ.f * 1023) →
        0.176 ≤ (((World.plain H E).env.law (G.onPoints ρ _ runs a (0, s₂)
          (beside H E A (chair H E (a, image a.2 (0, s₂)) known key next runs)))).toOuterMeasure {y | SignsAt H a (0, s₂) next i y}).toReal := by
  obtain ⟨G₀, sz, most, -, ⟨-, -, -, seven⟩, cuts, lv, all⟩ := caps_met Γ 1 V d f (by decide) (by decide)
  have dp : G₀.depth ≤ 64 := by omega
  obtain ⟨plus, fits, serves⟩ := all ∅ (by simp)
  let G : Engine Γ := { G₀ with corrupt := ∅, plus := plus }
  have sz' : G.Sized := ⟨sz.two, sz.short, sz.long, sz.dg, sz.salt, sz.most⟩
  refine ⟨G, sz', fits, rfl, ?_, fun H E ρ a s₂ known key next runs A c i r short hr lt hc calls jobs => ?_⟩
  · by_contra no
    have := ExactSeeds.usual Γ.f f
    rw [expect_congr rfl fun M _ => if_neg fun k => no ⟨M, k⟩, expect_const univ_nonempty] at this
    norm_num at this
  have cnt := chair_counts H E Γ G ρ (a, image a.2 (0, s₂)) known key next runs A c V lv cuts calls
  have x := signs_often H E Γ G ρ runs a (0, s₂) known key next runs A _ _ _
    ⟨fits, by show 0 < G₀.most; omega, serves, ⟨by simp [size], short⟩, le_rfl, jobs⟩ cnt 1 i _ rfl lt d r
    fun _ => (ExactSeeds.Witness.calm_no_first H a.2 _ short).ge
  have N : Γ.N ≤ 37 := by have := V.holders; omega
  have dp' : G.depth ≤ 64 := dp
  obtain ⟨hk, hh, hq⟩ := chair_sizes Γ.N G.depth runs c N dp' hr hc
  generalize (1 + runs * (4 * Γ.N + 48)) * c + runs * (2 * Γ.N * G.depth + 38 * Γ.N + 66) = h at x hh hq
  generalize 1 + runs * (Γ.N * (4 * Γ.N + 42) + 6) = k at x hk hq
  have z := slack_size Γ G ⟨h, h, h, h, k, k, k, k, k, k⟩ (h + k * (Γ.N + G.depth + 4)) V sz'
    ⟨hh, hh, hh, hh, hk, hk.trans (by norm_num), hk, hk, hk, hk⟩ (by positivity) (by exact_mod_cast hq)
  have e : (0.176 : ℝ) ≤ 0.177 * 1 - 1 / 2 ^ 70 - 2 * (1 / 2 ^ 119) := by norm_num
  exact le_trans (by linarith) x
end ExactSeeds.Robust.Witness

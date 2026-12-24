import LowerBounds.Aggregate.Seeded.Proof.Transfer
import LowerBounds.Aggregate.Proof.Lensed
import LowerBounds.Aggregate.Uncapped.Proof
/-! # The two games with keys from seeds, and the size bound for ML-DSA-65 -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Seeded
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} (A : Seeded K Y W C S M D Kp Z Rn B N L)

/-- The verifier's verdict and the named signers, when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def verdict (ω : (Fin N → Kp) × A.Ω) (T : (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)) (H H' : D × W → C) (r : A.R)
    (σ : Fin N → Option S) : Bool × Finset (Fin N) :=
  ((A.ver ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T)).eval H T,
    A.named ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T))

theorem verdict_congr {ω : (Fin N → Kp) × A.Ω} {T T' : (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)}
    {H H' : D × W → C} {r : A.R} {σ : Fin N → Option S} (h : Alg3.Agree (A.allReads ω T H H' r σ) T T') :
    A.verdict ω T' H H' r σ = A.verdict ω T H H' r σ := by
  unfold verdict
  rw [(A.setup ω).eval_congr H ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩,
    (A.agg _ r σ).eval_congr H' ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩,
    (A.ver _ _).eval_congr H ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩]

variable [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn] [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z]
  [Nonempty B] (G : Signer K P Y W C S) (pick : F → M)

/-- Tables that agree on the places read give the same calls, aggregate and verdict. -/
theorem succeeds_congr {n Q QV len : ℕ} (z : A.Game F) (T)
    (h : Alg3.Agree (A.allReads z.ω.1 z.ω.2 z.H z.H z.r (A.scheme.sigs G z)) z.ω.2 T)
    (hs : A.scheme.Succeeds G n Q QV len (A.withT z T z.ys)) : A.scheme.Succeeds G n Q QV len z := by
  have a1 : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have a2 : Alg3.Agree ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r (A.scheme.sigs G z)).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have a3 : Alg3.Agree ((A.ver ((A.setup z.ω.1).eval z.H z.ω.2) ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r
      (A.scheme.sigs G z)).eval z.H z.ω.2)).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have e : A.scheme.sigs G (A.withT z T z.ys) = A.scheme.sigs G z := rfl
  unfold Scheme.Succeeds Scheme.Accepts Scheme.trace Scheme.vq Scheme.out Scheme.st at hs ⊢
  rw [e] at hs
  generalize A.scheme.sigs G z = σ at *
  simp only [scheme, withT, Alg3.run_fix, id] at hs ⊢
  rwa [Alg3.eval_congr _ _ a1, Alg3.eval_congr _ _ a2, Alg3.eval_congr _ _ a3, Alg3.asked_congr _ id id _ a2,
    Alg3.asked_congr _ id id _ a3, Alg3.asked_congr _ (·, z.ω.2) _ _ a1] at hs

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F]

/-- The honest run, beside an event `X` that reads no table. -/
theorem complete_to (X : A.Game F → Prop) (hX : ∀ z T, X z → X (A.withT z T z.ys)) {R : ℕ} (hR : A.Reads R)
    (T Q QV len : ℕ) : (Pr fun z : A.Game F => X z ∧ ¬ A.scheme.Succeeds G T Q QV len z) ≤
      (Pr fun p : A.Game F × (Fin N → Z) => X (A.honest p) ∧ ¬ A.scheme.Succeeds G T Q QV len (A.honest p)) +
        N * (N + R) * (1 / Fintype.card Z + 1 / Fintype.card B) :=
  A.transfer (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => X z ∧ ¬ A.scheme.Succeeds G T Q QV len z)
    (fun z => A.allReads z.ω.1 z.ω.2 z.H z.H z.r (A.scheme.sigs G z)) (fun _ => hR ..)
    fun z T hT hz => ⟨hX z T hz.1, fun hz' => hz.2 (A.succeeds_congr G z T hT hz')⟩

/-- The framing game, beside an event `X` that reads no table. -/
theorem framed_to (X : A.Game F → Prop) (hX : ∀ z T, X z → X (A.withT z T z.ys)) {R : ℕ} (hR : A.Reads R) (j : Fin N) :
    (Pr fun z : A.Game F => A.scheme.Framed G pick j z ∧ X z) ≤
      (Pr fun p : A.Game F × (Fin N → Z) => A.scheme.Framed G pick j (A.framing pick j p) ∧ X (A.framing pick j p)) +
        N * (N + R) * (1 / Fintype.card Z + 1 / Fintype.card B) := by
  let Hs := fun (z : A.Game F) (s : S) =>
    update z.H (A.scheme.mu z.ω j, G.point (G.pub (A.key z.ω.1 j)) s) (G.hash s)
  have fr : ∀ z : A.Game F, A.scheme.Framed G pick j z ↔
      ∃ s, A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) = some s ∧ pick z.f ≠ A.msg z.ω.1 j ∧
        (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
          (A.verdict z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s))) := fun z => by
    simp only [Scheme.Framed, verdict, scheme, Alg3.run_fix, id, Hs]
  exact A.transfer (fun z => update (A.scheme.mu z.ω) j (A.scheme.digest z.ω j (pick z.f))) (fun _ _ _ => rfl)
    (fun z => A.scheme.Framed G pick j z ∧ X z)
    (fun z => (A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f))).elim [] fun s =>
      A.allReads z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s)))
    (Q := R) (fun z => by
      cases A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) with
      | none => simp
      | some s => exact hR ..)
    fun z T hT hz => by
      obtain ⟨s, h1, h2, h3⟩ := (fr z).1 hz.1
      simp only [h1, Option.elim] at hT
      exact ⟨(fr _).2 ⟨s, h1, h2, (congrArg (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
        (A.verdict_congr hT)).mpr h3⟩, hX z T hz.2⟩
end Seeded

theorem seeding_holds : Seeding := by
  intro K P Y W C S M D F Kp Z Rn B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N L G A pick R T Q QV len δ ε hR hS ζ
  refine ⟨?_, fun j => ?_⟩
  · have h := A.complete_to G (F := F) (fun _ => True) (fun _ _ h => h) hR T Q QV len
    simp only [true_and] at h
    rw [Pr_not, Pr_not] at h
    have := hS.complete
    simp only [ζ]; linarith
  · have h := A.framed_to G pick (fun _ => True) (fun _ _ h => h) hR j
    simp only [and_true] at h
    have := hS.unframed j
    simp only [ζ]; linarith

namespace MLDSA
open Common
set_option exponentiation.threshold 7000
variable {M Ω₀ : Type} {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀)

/-- The world inside the coins of a scheme with keys from seeds. -/
def seededWorld : Lens A.scheme.Ω (World N M) where
  get ω := World.of ω.1.1 (e ω.1.2).1
  set ω v := ((fun j => (v.rho j, v.s1 j, v.s2 j), e.symm ((v.expandA, v.ball, v.tr, v.mu), (e ω.1.2).2)), ω.2)
  get_set ω v := by simp [World.of]
  set_get ω := by simp [World.of]; rfl
  set_set ω v v' := by simp only [Equiv.apply_symm_apply]; rfl

theorem StockSeeded.holds (h : StockSeeded A e) : Holds A.scheme (seededWorld A e) :=
  ⟨fun ω => h.key ω.1, fun ω => h.digest ω.1, fun ω ω' => h.msg ω.1 ω'.1⟩

theorem size65_seeded_holds : Size65Seeded := by
  intro M Ω₀ _ N L A e pick T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have hH := seeding_holds signer A pick R T Q QV len δ ε hR hSound
  simp only [card_Rho, card_Dig] at hH
  refine finish (N := N) (δ := δ) (ε := ε) (Q := Q) (R := R) hT hL rfl hp0 fun p' e' hp' => ?_
  subst e'
  exact size_of_returns signer A.scheme pick L T Q QV len _ _ _ _ _ _ _ _ hT (by positivity) (by positivity) hH
    ((hS.holds A e).digests hp) (hS.holds A e).spread (hS.holds A e).returns hp'

/-- With keys and nonces from seeds and 13,107 attempts, all signers sign except with probability `N 2^-53`. -/
theorem all_sign_seeded (A : SeededDesign M N 13107) (e : A.Ω ≃ Tables M × Ω₀) (h : StockSeeded A e) (hN : N ≤ 2 ^ 40) :
    (Pr fun p : A.Game Rho × (Fin N → Rho) => ¬ A.scheme.AllSign signer (A.honest p)) ≤ N / 2 ^ 53 := by
  have all : (Pr fun z : A.Game Rho => ¬ A.scheme.AllSign signer z) ≤ N * (3 / 2 ^ 55) :=
    (Pr_mono fun z hz => not_forall.1 hz).trans ((Pr_exists_fin _).trans
      ((sum_le_sum fun j _ => (h.holds A e).fails (fun ω _ => A.scheme.mu ω j) j).trans (by simp)))
  have t := A.transfer (F := Rho) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (A.scheme.AllSign signer) (fun _ => [])
    (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
  rw [card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
  rw [Pr_not] at all ⊢
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have a2 : (N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 55 :=
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)
  have b2 := mul_le_mul_of_nonneg_left a2 n0
  have t' : Pr (A.scheme.AllSign signer) ≤ (Pr fun p : A.Game Rho × (Fin N → Rho) => A.scheme.AllSign signer (A.honest p)) +
    N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) := t
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = y at *
  linarith

theorem size65_seeded_uncapped_holds : Size65SeededUncapped := by
  intro M Ω₀ _ N L A e pick more T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have c1 := hSound.complete
  rw [sub_le_comm, ← Pr_not] at c1
  have c2 := A.complete_to signer (F := Rho) (A.scheme.AllSign signer) (fun _ _ h => h) hR T Q QV len
  have f2 := fun j => A.framed_to signer pick (A.scheme.AllBut signer j) (fun _ _ h => h) hR j
  simp only [card_Rho, card_Dig] at c2 f2
  exact (hS.holds A e).past_cap hp hT hL
    (c2.trans (add_le_add_left ((Pr_mono fun q hq h => hq.2 (A.scheme.succeeds_of_or signer _ _ hq.1 h)).trans c1) _))
    (fun j => (f2 j).trans (add_le_add_left ((Pr_mono fun q hq => A.scheme.framedOn_or signer pick _ j _
      (fun i _ h => Option.or_of_isSome h) hq.1 hq.2).trans (hSound.unframed j)) _)) rfl hp0
end MLDSA
end LowerBounds.Aggregate
